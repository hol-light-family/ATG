(* ========================================================================= *)
(* Primes in short intervals and the n-th prime, from the Riemann            *)
(* hypothesis.                                                               *)
(*                                                                           *)
(*   PRIMES_SHORT_INTERVAL_COUNT                                             *)
(*     |- !e. &0 < e                                                         *)
(*            ==> ?C. !x h. &2 <= x /\ x rpow (&1 / &2 + e) <= h /\ h <= x   *)
(*                          ==> abs(&(CARD {p | prime p /\ x < &p /\         *)
(*                                             &p <= x + h}) -               *)
(*                                  h / log x)                               *)
(*                              <= C * h / log x pow 2                       *)
(*   NTH_PRIME_VON_KOCH                                                      *)
(*     |- ?C. !n p y. prime p /\ CARD {q | prime q /\ q <= p} = n /\         *)
(*                    &2 <= y /\                                             *)
(*                    real_integral (real_interval[&2,y])                    *)
(*                                  (\u. inv(log u)) = &n                    *)
(*                    ==> abs(&p - y) <= C * sqrt(&p) * log(&p) pow 2        *)
(*                                                                           *)
(* In the usual notation, with pi(x) the number of the primes up to x and    *)
(* Li(x) the integral of 1 / log u from 2 to x: for every e > 0 there is a   *)
(* constant C such that                                                      *)
(*   abs(pi(x + h) - pi(x) - h / log(x)) <= C h / log(x)^2                   *)
(* for all real x >= 2 and h with x^(1/2 + e) <= h <= x, so that the number  *)
(* of the primes in (x, x + h] is (h / log x) (1 + O(1 / log x)): the prime  *)
(* number theorem in short intervals. And if p is the n-th prime and y >= 2  *)
(* is the real number with Li(y) = n, then                                   *)
(*   abs(p - y) <= C sqrt(p) log(p)^2:                                       *)
(* the n-th prime is the inverse function of Li at n, up to that error.      *)
(*                                                                           *)
(* Both are consequences of the Riemann hypothesis: they follow from von     *)
(* Koch's theorem pi(x) = Li(x) + O(sqrt(x) log(x)) (H. von Koch, 1901),     *)
(* which is VON_KOCH_PI of Extras/von_koch.ml. The Riemann hypothesis is a   *)
(* theorem of this repository (RH_MAIN_RIEMANN_HYPOTHESIS,                   *)
(* RH/riemann_hypothesis.ml), so the two statements have no hypothesis. The  *)
(* constants are only said to exist. For von Koch's theorem and for          *)
(* Cramer's theorem on the gaps between primes see H. L. Montgomery and      *)
(* R. C. Vaughan, Multiplicative number theory I, chapter 13; the gaps are   *)
(* in Extras/prime_gaps.ml, which has a prime in every interval              *)
(* (x, x + C sqrt(x) log(x)] and does not count the primes. In much shorter  *)
(* intervals the asymptotic formula holds for almost all x (A. Selberg,      *)
(* 1943): that is in Extras/primes_almost_all_intervals.ml. In the           *)
(* statements:                                                               *)
(*                                                                           *)
(* - x, h, y are real numbers, & embeds the natural numbers in the reals,    *)
(*   log is the natural logarithm and rpow the power with a real exponent.   *)
(*   The set is that of the primes p with x < p <= x + h, and CARD is the    *)
(*   number of its elements. The hypothesis x^(1/2 + e) <= h <= x is empty   *)
(*   for e > 1/2. For h > x the main term is not h / log x any more; the     *)
(*   lemma PRIMES_SHORT_COUNT_LI has the count for every interval (x,y]      *)
(*   with x <= y <= 2 x, against Li(y) - Li(x) and with the error term       *)
(*   B sqrt(x) log(x), so that the count is asymptotic to h / log x as soon  *)
(*   as h / (sqrt(x) log(x)^2) is large.                                     *)
(* - HOL Light has no constant for the n-th prime: p is the n-th prime if p  *)
(*   is prime and n is the number of the primes q <= p. There is no          *)
(*   constant for Li either: it is written out with the integral of          *)
(*   Multivariate/realanalysis.ml, as in VON_KOCH_PI. Li is continuous and   *)
(*   increasing on [2,oo), from Li(2) = 0, and it is not bounded: for every  *)
(*   n there is one y >= 2 with Li(y) = n. The theorem does not need this;   *)
(*   it speaks of any y >= 2 with Li(y) = n. (The condition y >= 2 says      *)
(*   where Li is meant: for y < 2 the integral over [2,y] is 0, and n >= 1.) *)
(*   As p is about n log(n), the error is of the size of                     *)
(*   sqrt(n) log(n)^(5/2); that form is not written out here.                *)
(*                                                                           *)
(* The proofs, in the order of the file.                                     *)
(*                                                                           *)
(* The logarithmic integral. For 2 <= a <= b the function 1 / log is         *)
(* continuous on [a,b], with values between 1 / log b and 1 / log a, so      *)
(*   (b - a) / log b <= Li(b) - Li(a) <= (b - a) / log a                     *)
(* (PRIMES_SHORT_LI_INCREMENT). If also b <= 2 a, then                       *)
(* log b <= log a + log 2 <= log a + 1, and with l = log a > 0               *)
(*   1 / (l + 1) = 1 / l - 1 / l^2 + 1 / (l^2 (l + 1)) >= 1 / l - 1 / l^2,   *)
(* so that Li(b) - Li(a) differs from (b - a) / log a by at most             *)
(* (b - a) / log(a)^2 (PRIMES_SHORT_LI_MAIN_TERM).                           *)
(*                                                                           *)
(* The count. The primes up to y are those up to x and those in (x,y], so    *)
(* the number of the primes in (x,y] is pi(y) - pi(x)                        *)
(* (PRIMES_SHORT_COUNT_DIFFERENCE). Let B be a constant of VON_KOCH_PI. For  *)
(* 2 <= x <= y <= 2 x, sqrt(y) <= (3/2) sqrt(x) and log y <= 2 log x         *)
(* (PG_SQRT_LOG_DOUBLE of Extras/prime_gaps.ml), so von Koch's theorem at x  *)
(* and at y gives                                                            *)
(*   abs(pi(y) - pi(x) - (Li(y) - Li(x))) <= 4 abs(B) sqrt(x) log(x)         *)
(* (PRIMES_SHORT_COUNT_LI). With y = x + h and the main term of              *)
(* Li(y) - Li(x), the count differs from h / log x by at most                *)
(*   4 abs(B) sqrt(x) log(x) + h / log(x)^2.                                 *)
(* Now log(x)^3 <= (3 / e)^3 x^e for x >= 1 (LOG_POW_LE_RPOW of              *)
(* Extras/log_power_bound.ml at k = 3), and sqrt(x) x^e = x^(1/2 + e) <= h,  *)
(* so that                                                                   *)
(*   sqrt(x) log(x) <= (3 / e)^3 h / log(x)^2,                               *)
(* and the constant 4 abs(B) (3 / e)^3 + 1 serves.                           *)
(*                                                                           *)
(* The n-th prime. Let a >= 2, y >= 2 and abs(Li(y) - Li(a)) <= d. Then      *)
(*   abs(y - a) <= d (log a + 4 d / sqrt a)                                  *)
(* (PRIMES_SHORT_LI_INVERSE). For y <= a this is                             *)
(* (a - y) / log a <= Li(a) - Li(y) <= d. For a <= y,                        *)
(* (y - a) / log y <= Li(y) - Li(a) <= d, and log y is bounded in terms of   *)
(* a and d: as log y = 2 log(sqrt y) < 2 sqrt(y),                            *)
(*   (sqrt(y) - sqrt(a)) sqrt(y) <= y - a <= d log y <= 2 d sqrt(y),         *)
(* so sqrt(y) <= sqrt(a) + 2 d (PRIMES_SHORT_SQRT_STEP), and                 *)
(*   log y = 2 log(sqrt y) <= 2 log(sqrt(a) (1 + 2 d / sqrt a))              *)
(*         <= log a + 4 d / sqrt a,                                          *)
(* as log(1 + t) <= t. For the n-th prime p, von Koch's theorem at p         *)
(* (VK_PI_NUM of Extras/von_koch.ml) and Li(y) = n = pi(p) give              *)
(* abs(Li(y) - Li(p)) <= d with d = abs(B) sqrt(p) log(p), and then          *)
(*   d (log p + 4 d / sqrt p) = abs(B) (1 + 4 abs(B)) sqrt(p) log(p)^2.      *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   PRIMES_SHORT_LI_INCREMENT      Li(b) - Li(a) lies between               *)
(*                                  (b - a) / log b and (b - a) / log a      *)
(*   PRIMES_SHORT_LI_MAIN_TERM      Li(y) - Li(x) is (y - x) / log x up to   *)
(*                                  (y - x) / log(x)^2, for x <= y <= 2 x    *)
(*   PRIMES_SHORT_COUNT_DIFFERENCE  the number of the primes in (x,y] is     *)
(*                                  pi(y) - pi(x)                            *)
(*   PRIMES_SHORT_COUNT_LI          that number is Li(y) - Li(x) up to       *)
(*                                  B sqrt(x) log(x), for x <= y <= 2 x      *)
(*   PRIMES_SHORT_SQRT_STEP         sqrt(b) - sqrt(a) <= 2 d if              *)
(*                                  (b - a) / log b <= d                     *)
(*   PRIMES_SHORT_LI_INVERSE        abs(y - a) <= d (log a + 4 d / sqrt a)   *)
(*                                  if abs(Li(y) - Li(a)) <= d               *)
(*                                                                           *)
(* Needs: Extras/von_koch.ml (VON_KOCH_PI, VK_PI_NUM),                       *)
(* Extras/prime_gaps.ml (PG_SQRT_LOG_DOUBLE, PG_SQRT_LOG_LOWER), which reads *)
(* the former, and Extras/log_power_bound.ml (LOG_POW_LE_RPOW). Of HOL       *)
(* Light, all in the load of the first two: Sieve/primes.ml                  *)
(* (FINITE_PRIMES_LE_REAL), Examples/mangoldt.ml (LOG_2_BOUNDS),             *)
(* Library/prime.ml (PRIME_GE_2), Multivariate/realanalysis.ml (the integral *)
(* of real functions: REAL_INTEGRABLE_CONTINUOUS, REAL_INTEGRAL_COMBINE,     *)
(* REAL_INTEGRAL_LBOUND, REAL_INTEGRAL_UBOUND) and                           *)
(* Multivariate/transcendentals.ml (log and rpow: LOG_MONO_LE_IMP, LOG_MUL,  *)
(* LOG_SQRT, LOG_LE, LOG_LT_X, RPOW_ADD, RPOW_SQRT).                         *)
(* Extras/log_power_bound.ml, which reads no proof of a hypothesis, is       *)
(* needed last.                                                              *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/von_koch.ml";;
type_invention_error := false;;
needs "Extras/prime_gaps.ml";;
type_invention_error := false;;
needs "Library/prime.ml";;
type_invention_error := false;;
needs "Examples/mangoldt.ml";;
type_invention_error := false;;
needs "Multivariate/transcendentals.ml";;
type_invention_error := false;;
needs "Multivariate/realanalysis.ml";;
type_invention_error := false;;
needs "Sieve/primes.ml";;
type_invention_error := false;;
needs "Extras/log_power_bound.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The logarithmic integral Li(x), the integral of 1 / log u over [2,x].     *)
(*                                                                           *)
(* PRIMES_SHORT_LI_INCREMENT: for 2 <= a <= b the function 1 / log is        *)
(* continuous on [2,b], so it is integrable there and on [a,b], and          *)
(* Li(b) - Li(a) is its integral over [a,b] (REAL_INTEGRAL_COMBINE). On      *)
(* [a,b] its values lie between 1 / log b and 1 / log a                      *)
(* (REAL_INTEGRAL_LBOUND, REAL_INTEGRAL_UBOUND). (ARTIN_LI_PIECE of          *)
(* Extras/hooley_sieve.ml has the upper bound, for the integral over [a,b].  *)
(* That file needs Sieve/brun_titchmarsh.ml and other files of HOL Light     *)
(* that the files read here do not load, and it is not needed here.)         *)
(* PRIMES_SHORT_LI_MAIN_TERM: for x <= y <= 2 x, with l = log x > 0 and      *)
(* d = y - x >= 0: log y <= l + log 2 <= l + 1, so that                      *)
(*   d / log y >= d / (l + 1) = d / l - d / l^2 + d / (l^2 (l + 1))          *)
(*             >= d / l - d / l^2,                                           *)
(* and Li(y) - Li(x) lies between d / l - d / l^2 and d / l.                 *)
(* ------------------------------------------------------------------------- *)

let PRIMES_SHORT_LI_INCREMENT = prove
 (`!a b. &2 <= a /\ a <= b
         ==> (b - a) / log b
             <= real_integral (real_interval[&2,b]) (\u. inv(log u)) -
                real_integral (real_interval[&2,a]) (\u. inv(log u)) /\
             real_integral (real_interval[&2,b]) (\u. inv(log u)) -
             real_integral (real_interval[&2,a]) (\u. inv(log u))
             <= (b - a) / log a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!c. &2 <= c ==> (\u. inv(log u)) real_integrable_on real_interval[c,b]`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_INV THEN REWRITE_TAC[ETA_AX] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_CONTINUOUS_ON_LOG; ALL_TAC] THEN
    REWRITE_TAC[IN_REAL_INTERVAL] THEN X_GEN_TAC `v:real` THEN STRIP_TAC THEN
    MP_TAC(SPEC `v:real` LOG_POS_LT) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\u. inv(log u)`; `&2`; `b:real`; `a:real`]
    REAL_INTEGRAL_COMBINE) THEN
  ASM_SIMP_TAC[REAL_LE_REFL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[REAL_ADD_SUB; real_div] THEN ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_LBOUND; MATCH_MP_TAC REAL_INTEGRAL_UBOUND] THEN
  ASM_SIMP_TAC[IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_INV2 THEN
  (CONJ_TAC THENL [MATCH_MP_TAC LOG_POS_LT; MATCH_MP_TAC LOG_MONO_LE_IMP]) THEN
  ASM_REAL_ARITH_TAC);;

let PRIMES_SHORT_LI_MAIN_TERM = prove
 (`!x y. &2 <= x /\ x <= y /\ y <= &2 * x
         ==> abs(real_integral (real_interval[&2,y]) (\u. inv(log u)) -
                 real_integral (real_interval[&2,x]) (\u. inv(log u)) -
                 (y - x) / log x)
             <= (y - x) / log x pow 2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`x:real`; `y:real`] PRIMES_SHORT_LI_INCREMENT) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH
   `m - q <= l ==> l <= d /\ d <= m ==> abs(d - m) <= q`) THEN
  SUBGOAL_THEN
   `&0 <= y - x /\ &0 < log x /\ log x <= log y /\ log y <= log x + &1`
  MP_TAC THENL
   [MP_TAC(SPECL [`x:real`; `y:real`] LOG_MONO_LE_IMP) THEN
    MP_TAC(SPECL [`y:real`; `&2 * x`] LOG_MONO_LE_IMP) THEN
    MP_TAC(SPEC `x:real` LOG_POS_LT) THEN
    MP_TAC(SPECL [`&2`; `x:real`] LOG_MUL) THEN
    MP_TAC LOG_2_BOUNDS THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY (fun (t,v) -> SPEC_TAC(t,v))
   [`log y`,`m:real`; `log x`,`l:real`; `y - x`,`d:real`] THEN
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `d / (l + &1)` THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `d / l - d / l pow 2 = d / (l + &1) - d / (l pow 2 * (l + &1))`
    SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < l` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= z ==> c - z <= c`) THEN
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    ASM_REAL_ARITH_TAC;
    REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The number of the primes in (x,y], for x <= y <= 2 x.                     *)
(*                                                                           *)
(* PRIMES_SHORT_COUNT_DIFFERENCE: the set of the primes p <= y is the union  *)
(* of the set of the primes p <= x and of the set of the primes in (x,y];    *)
(* the two have no common element, and the union is finite                   *)
(* (FINITE_PRIMES_LE_REAL, CARD_UNION_EQ).                                   *)
(* PRIMES_SHORT_COUNT_LI: let B be a constant of VON_KOCH_PI. At x the       *)
(* error is at most abs(B) sqrt(x) log(x), and at y, where                   *)
(* sqrt(y) <= (3/2) sqrt(x) and log y <= 2 log x (PG_SQRT_LOG_DOUBLE), it is *)
(* at most 3 abs(B) sqrt(x) log(x). The constant 4 abs(B) serves.            *)
(* ------------------------------------------------------------------------- *)

let PRIMES_SHORT_COUNT_DIFFERENCE = prove
 (`!x y. x <= y
         ==> &(CARD {p | prime p /\ x < &p /\ &p <= y}) =
             &(CARD {p | prime p /\ &p <= y}) -
             &(CARD {p | prime p /\ &p <= x})`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[REAL_EQ_SUB_LADD; REAL_OF_NUM_ADD; REAL_OF_NUM_EQ] THEN
  MATCH_MP_TAC CARD_UNION_EQ THEN
  REWRITE_TAC[FINITE_PRIMES_LE_REAL; EXTENSION; IN_INTER; IN_UNION;
              IN_ELIM_THM; NOT_IN_EMPTY] THEN
  CONJ_TAC THEN X_GEN_TAC `p:num` THEN ASM_CASES_TAC `prime p` THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let PRIMES_SHORT_COUNT_LI = prove
 (`?B. &0 <= B /\
       !x y. &2 <= x /\ x <= y /\ y <= &2 * x
             ==> abs(&(CARD {p | prime p /\ x < &p /\ &p <= y}) -
                     (real_integral (real_interval[&2,y]) (\u. inv(log u)) -
                      real_integral (real_interval[&2,x]) (\u. inv(log u))))
                 <= B * sqrt x * log x`,
  X_CHOOSE_TAC `B:real` VON_KOCH_PI THEN EXISTS_TAC `&4 * abs B` THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[PRIMES_SHORT_COUNT_DIFFERENCE] THEN
  SUBGOAL_THEN `&2 <= y /\ &1 <= y /\ &0 <= y` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`x:real`; `y:real`] PG_SQRT_LOG_DOUBLE) THEN
  MP_TAC(SPEC `x:real` PG_SQRT_LOG_LOWER) THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPEC `y:real` th) THEN MP_TAC(SPEC `x:real` th)) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH
   `b1 <= a * w /\ b2 <= &3 * a * w
    ==> abs(p1 - l1) <= b1
        ==> abs(p2 - l2) <= b2
            ==> abs(p2 - p1 - (l2 - l1)) <= (&4 * a) * w`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_LE] THEN
    ASM_REAL_ARITH_TAC;
    TRANS_TAC REAL_LE_TRANS `abs B * sqrt y * log y` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_LE] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[SQRT_POS_LE; LOG_POS];
      REWRITE_TAC[REAL_ARITH
       `&3 * a * s * l = a * (&3 / &2 * s) * (&2 * l)`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[SQRT_POS_LE; LOG_POS]]]);;

(* ------------------------------------------------------------------------- *)
(* The primes in (x, x + h] for x^(1/2 + e) <= h <= x.                       *)
(*                                                                           *)
(* PRIMES_SHORT_INTERVAL_COUNT: with y = x + h <= 2 x the count differs from *)
(* Li(y) - Li(x) by at most B sqrt(x) log(x) (PRIMES_SHORT_COUNT_LI), and    *)
(* that from h / log x by at most h / log(x)^2 (PRIMES_SHORT_LI_MAIN_TERM).  *)
(* With K = (3 / e)^3, log(x)^3 <= K x^e (LOG_POW_LE_RPOW at k = 3), so      *)
(*   sqrt(x) log(x) log(x)^2 <= sqrt(x) K x^e = K x^(1/2 + e) <= K h,        *)
(* that is, B sqrt(x) log(x) <= B K h / log(x)^2, and the constant is        *)
(* B K + 1.                                                                  *)
(* ------------------------------------------------------------------------- *)

let PRIMES_SHORT_INTERVAL_COUNT = prove
 (`!e. &0 < e
       ==> ?C. !x h. &2 <= x /\ x rpow (&1 / &2 + e) <= h /\ h <= x
                     ==> abs(&(CARD {p | prime p /\ x < &p /\ &p <= x + h}) -
                             h / log x)
                         <= C * h / log x pow 2`,
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC PRIMES_SHORT_COUNT_LI THEN
  EXISTS_TAC `B * (&3 / e) pow 3 + &1` THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `h:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 < x /\ &0 <= x /\ &1 <= x /\ &1 < x /\ x <= x + h /\
    x + h <= &2 * x`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`x:real`; `&1 / &2 + e`] RPOW_POS_LT) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:real`; `x + h`]) THEN
  MP_TAC(SPECL [`x:real`; `x + h`] PRIMES_SHORT_LI_MAIN_TERM) THEN
  ASM_REWRITE_TAC[REAL_ADD_SUB] THEN
  MATCH_MP_TAC(REAL_ARITH
   `w <= k * q
    ==> abs(d - m) <= q
        ==> abs(n - d) <= w
            ==> abs(n - m) <= (k + &1) * q`) THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_REWRITE_TAC[REAL_ARITH `a * b / c = (a * b) / c`] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_POW_LT; LOG_POS_LT] THEN
  MP_TAC(SPECL [`3`; `e:real`; `x:real`] LOG_POW_LE_RPOW) THEN
  UNDISCH_TAC `x rpow (&1 / &2 + e) <= h` THEN
  ASM_SIMP_TAC[RPOW_ADD; RPOW_SQRT] THEN REPEAT DISCH_TAC THEN
  TRANS_TAC REAL_LE_TRANS `sqrt x * (&3 / e) pow 3 * x rpow e` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[REAL_ARITH `(s * l) * l pow 2 = s * l pow 3`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[SQRT_POS_LE];
    REWRITE_TAC[REAL_ARITH `s * k * r = k * s * r`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_POW_LE THEN MATCH_MP_TAC REAL_LE_DIV THEN
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* From an increment of Li to an increment of its argument.                  *)
(*                                                                           *)
(* PRIMES_SHORT_SQRT_STEP: let 2 <= a <= b and (b - a) / log b <= d. Then    *)
(* d >= 0, b - a <= d log b, and log b = 2 log(sqrt b) < 2 sqrt(b)           *)
(* (LOG_SQRT, LOG_LT_X), so that                                             *)
(*   (sqrt(b) - sqrt(a)) sqrt(b) <= b - a <= 2 d sqrt(b),                    *)
(* the first as sqrt(a) <= sqrt(b); divide by sqrt(b).                       *)
(* PRIMES_SHORT_LI_INVERSE: let q = d / sqrt(a), so that sqrt(a) q = d. If   *)
(* y <= a, then (a - y) / log a <= Li(a) - Li(y) <= d                        *)
(* (PRIMES_SHORT_LI_INCREMENT). If a <= y, then                              *)
(* (y - a) / log y <= Li(y) - Li(a) <= d, so                                 *)
(* sqrt(y) <= sqrt(a) + 2 d = sqrt(a) (1 + 2 q) and                          *)
(*   log y = 2 log(sqrt y) <= 2 (log(sqrt a) + log(1 + 2 q)) <= log a + 4 q  *)
(* (LOG_MUL; LOG_LE: log(1 + t) <= t), and y - a <= d log y.                 *)
(* ------------------------------------------------------------------------- *)

let PRIMES_SHORT_SQRT_STEP = prove
 (`!a b d. &2 <= a /\ a <= b /\ (b - a) / log b <= d
           ==> sqrt b - sqrt a <= &2 * d`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 < sqrt a /\ sqrt a <= sqrt b /\ sqrt a pow 2 = a /\
    sqrt b pow 2 = b /\ &0 < log b /\ log b < &2 * sqrt b`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT; SQRT_MONO_LE; SQRT_POW_2; LOG_POS_LT;
                 REAL_ARITH `&2 <= a ==> &0 < a /\ &0 <= a`;
                 REAL_ARITH `&2 <= a /\ a <= b
                             ==> &0 < b /\ &0 <= b /\ &1 < b`] THEN
    MP_TAC(SPEC `sqrt b` LOG_LT_X) THEN
    ASM_SIMP_TAC[LOG_SQRT; SQRT_POS_LT;
                 REAL_ARITH `&2 <= a /\ a <= b ==> &0 < b`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= d /\ b - a <= d * log b` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM REAL_LE_LDIV_EQ] THEN
    TRANS_TAC REAL_LE_TRANS `(b - a) / log b` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_RCANCEL_IMP THEN EXISTS_TAC `sqrt b` THEN
  MP_TAC(SPECL [`sqrt a`; `sqrt a`; `sqrt b`] REAL_LE_LMUL) THEN
  MP_TAC(SPECL [`d:real`; `log b`; `&2 * sqrt b`] REAL_LE_LMUL) THEN
  ASM_REAL_ARITH_TAC);;

let PRIMES_SHORT_LI_INVERSE = prove
 (`!a y d. &2 <= a /\ &2 <= y /\
           abs(real_integral (real_interval[&2,y]) (\u. inv(log u)) -
               real_integral (real_interval[&2,a]) (\u. inv(log u))) <= d
           ==> abs(y - a) <= d * (log a + &4 * d / sqrt a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < log a /\ &0 < sqrt a /\ &0 <= d` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LOG_POS_LT; MATCH_MP_TAC SQRT_POS_LT; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= d / sqrt a /\ sqrt a * d / sqrt a = d` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE; REAL_DIV_LMUL; REAL_LT_IMP_NZ];
    SPEC_TAC(`d / sqrt a`,`q:real`) THEN GEN_TAC THEN STRIP_TAC] THEN
  MP_TAC(SPECL [`d:real`; `q:real`] REAL_LE_MUL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN DISJ_CASES_TAC(REAL_ARITH `y <= a \/ a <= y`) THENL
   [MP_TAC(SPECL [`y:real`; `a:real`] PRIMES_SHORT_LI_INCREMENT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    DISCH_THEN(MP_TAC o MATCH_MP (REAL_ARITH
     `q <= i2 - i1 ==> !c. abs(i1 - i2) <= c ==> q <= c`)) THEN
    DISCH_THEN(MP_TAC o SPEC `d:real`) THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`a:real`; `y:real`] PRIMES_SHORT_LI_INCREMENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REAL_ARITH
   `q <= i1 - i2 ==> !c. abs(i1 - i2) <= c ==> q <= c`)) THEN
  DISCH_THEN(MP_TAC o SPEC `d:real`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`a:real`; `y:real`; `d:real`] PRIMES_SHORT_SQRT_STEP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < y /\ &0 < log y /\ &0 < sqrt y` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ALL_TAC; MATCH_MP_TAC LOG_POS_LT; MATCH_MP_TAC SQRT_POS_LT] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `log y <= log a + &4 * q` ASSUME_TAC THENL
   [MP_TAC(SPECL [`sqrt y`; `sqrt a * (&1 + &2 * q)`] LOG_MONO_LE_IMP) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`sqrt a`; `&1 + &2 * q`] LOG_MUL) THEN
    MP_TAC(SPEC `&2 * q` LOG_LE) THEN
    ASM_SIMP_TAC[LOG_SQRT; REAL_ARITH `&2 <= x ==> &0 < x`] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `(y - a) / log y <= d` THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
  MP_TAC(SPECL [`d:real`; `log y`; `log a + &4 * q`] REAL_LE_LMUL) THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The n-th prime. Let p be prime, n = pi(p) and Li(y) = n, and let B be a   *)
(* constant of VK_PI_NUM, so that abs(n - Li(p)) <= B sqrt(p) log(p). With   *)
(* d = abs(B) sqrt(p) log(p), PRIMES_SHORT_LI_INVERSE at a = p gives         *)
(*   abs(y - p) <= d (log p + 4 d / sqrt p)                                  *)
(*               = abs(B) (1 + 4 abs(B)) sqrt(p) log(p)^2.                   *)
(* ------------------------------------------------------------------------- *)

let NTH_PRIME_VON_KOCH = prove
 (`?C. !n p y. prime p /\ CARD {q | prime q /\ q <= p} = n /\ &2 <= y /\
               real_integral (real_interval[&2,y]) (\u. inv(log u)) = &n
               ==> abs(&p - y) <= C * sqrt(&p) * log(&p) pow 2`,
  X_CHOOSE_TAC `B:real` VK_PI_NUM THEN
  EXISTS_TAC `abs B * (&1 + &4 * abs B)` THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REPEAT DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:num`) THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `&2 <= &p` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
  MP_TAC(SPEC `&p` PG_SQRT_LOG_LOWER) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`&p`; `y:real`; `abs B * sqrt(&p) * log(&p)`]
    PRIMES_SHORT_LI_INVERSE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
     `abs(i - j) <= b ==> b <= c ==> abs(i - j) <= c`)) THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_LE] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `c = d ==> abs(y - p) <= c ==> abs(p - y) <= d`) THEN
  UNDISCH_TAC `&1 <= sqrt(&p)` THEN CONV_TAC REAL_FIELD);;

prioritize_real();;
prioritize_num();;
