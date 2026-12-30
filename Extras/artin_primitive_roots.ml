(* ========================================================================= *)
(* Artin's conjecture on primitive roots for the number 2, after Hooley: the *)
(* number of the primes p <= x that have 2 as a primitive root is            *)
(* A Li(x) + O(x log(log x) / log(x)^2), where A is Artin's constant.        *)
(*                                                                           *)
(*   ARTIN_PRIMITIVE_ROOT_2_HOOLEY                                           *)
(*     |- ?A C. &0 < A /\                                                    *)
(*              ((\N. product {q | prime q /\ q <= N}                        *)
(*                            (\q. &1 - inv(&q * (&q - &1)))) ---> A)        *)
(*              sequentially /\                                              *)
(*              !x. &3 <= x                                                  *)
(*                  ==> abs(&(CARD {p | prime p /\ &p <= x /\                *)
(*                                      order p 2 = p - 1}) -                *)
(*                          A * real_integral (real_interval[&2,x])          *)
(*                                            (\t. inv(log t)))              *)
(*                      <= C * x * log(log x) / log x pow 2                  *)
(*   ARTIN_PRIMITIVE_ROOT_2                                                  *)
(*     |- ?A. &0 < A /\                                                      *)
(*            ((\N. product {q | prime q /\ q <= N}                          *)
(*                          (\q. &1 - inv(&q * (&q - &1)))) ---> A)          *)
(*            sequentially /\                                                *)
(*            ((\n. &(CARD {p | prime p /\ p <= n /\ order p 2 = p - 1}) *   *)
(*                  log(&n) / &n) ---> A) sequentially                       *)
(*   ARTIN_PRIMITIVE_ROOT_2_INFINITE                                         *)
(*     |- INFINITE {p | prime p /\ order p 2 = p - 1}                        *)
(*                                                                           *)
(* In the usual notation. Let N(x) be the number of the primes p <= x such   *)
(* that 2 is a primitive root modulo p, that is, such that the powers of 2   *)
(* give every residue modulo p that is prime to p. Then for all x >= 3       *)
(*                                                                           *)
(*   |N(x) - A Li(x)| <= C x log(log x) / log(x)^2,                          *)
(*                                                                           *)
(* where Li(x) is the integral of 1 / log t from 2 to x and A is Artin's     *)
(* constant, the product of the 1 - 1/(q (q - 1)) over all primes q          *)
(* (A = 0.3739558...). So N(n) log(n) / n tends to A: by the prime number    *)
(* theorem 2 is a primitive root for the proportion A of the primes. In      *)
(* particular there are infinitely many such primes. In the statements:      *)
(*                                                                           *)
(* - order p 2 (Library/pocklington.ml of HOL Light) is the order of 2 in    *)
(*   the group of the residues modulo p that are prime to p; for an odd      *)
(*   prime p it is p - 1 exactly if 2 is a primitive root modulo p.          *)
(*   (order 2 2 = 0: the prime 2 is not counted.)                            *)
(* - The constant A is given by its property: it is positive, and it is the  *)
(*   limit as N grows of the product of the 1 - 1/(q (q - 1)) over the       *)
(*   primes q <= N. (s ---> l) sequentially is the convergence of a real     *)
(*   sequence (Multivariate/realanalysis.ml), product the product of real    *)
(*   numbers over a finite set, & embeds the natural numbers in the real     *)
(*   numbers, inv is 1/x, and the real_integral is Li(x).                    *)
(* - C is one constant for all x >= 3. (For x <= e the logarithm of log x is *)
(*   not positive, so the statement begins at 3.)                            *)
(*                                                                           *)
(* E. Artin conjectured in 1927 that an integer a other than -1 and the      *)
(* squares is a primitive root modulo infinitely many primes, and that       *)
(* these primes have a density, which for a = 2 is the number A. C. Hooley   *)
(* proved this, with the formula above, from the Riemann hypothesis for the  *)
(* Dedekind zeta functions of the fields Q(zeta_k, a^(1/k)) ("On Artin's     *)
(* conjecture", Journal fuer die reine und angewandte Mathematik 225         *)
(* (1967), 209-220). The extended Riemann hypothesis for Dedekind zeta       *)
(* functions is a theorem of this repository; it enters here through one     *)
(* statement only, the count of the primes that split completely in these    *)
(* fields for a = 2 (KUMMER_2_SPLIT_COUNT of Extras/kummer_split_primes.ml), *)
(* so the statements have no hypothesis.                                     *)
(*                                                                           *)
(* The route. For an odd prime p write i(p) = (p - 1) / order p 2, the index *)
(* of 2 modulo p. Then 2 is a primitive root modulo p exactly if i(p) = 1    *)
(* (ARTIN_PRIMITIVE_INDEX of Extras/hooley_sieve.ml), that is, if no prime q *)
(* divides i(p); and a number k >= 1 divides i(p) exactly if p == 1 (mod k)  *)
(* and 2^((p - 1)/k) == 1 (mod p) (ARTIN_INDEX). For squarefree k these      *)
(* primes are counted by KUMMER_2_SPLIT_COUNT: their number up to x is       *)
(* Li(x) / (k phi(k)) with an error of at most C sqrt(x) log(k x), which     *)
(* for k <= x is at most 2 C sqrt(x) log x (ARTIN_SPLIT_COUNT).              *)
(* The primes q are taken in four ranges, as in Hooley's proof, with the     *)
(* bounds (log x)/6, sqrt(x) / log(x)^3 and sqrt(x) log x between them.      *)
(* - Range 1 (ARTIN_RANGE_1). Let m be the integer part of (log x)/6 and P   *)
(*   the product of the primes q <= m (primorial m of                        *)
(*   Sieve/bernoulli_primorial.ml). The number of the odd primes p <= x      *)
(*   such that no prime q <= m divides i(p) is the sum over the divisors k   *)
(*   of P of mu(k) times the number of the p <= x with k | i(p)              *)
(*   (ARTIN_SIEVE_IDENTITY of Extras/hooley_sieve.ml: inclusion and          *)
(*   exclusion), and the sum of the mu(k) / (k phi(k)) is the product of the *)
(*   1 - 1/(q (q - 1)) over the primes q <= m (ARTIN_EULER_PRODUCT_FINITE).  *)
(*   Every k is squarefree, and P <= 4^m (PRIMORIAL_LE_4_EXP of              *)
(*   100/bertrand.ml) <= x^(1/4), as log 4 <= 3/2. So there are at most      *)
(*   x^(1/4) numbers k, each with an error of at most C sqrt(x) log x, and   *)
(*   x^(3/4) log x <= 1728 x / log(x)^2 (LOG_POW_LE_SQRT of Sieve/nt.ml):    *)
(*   the count is the product over the q <= (log x)/6 times Li(x), with an   *)
(*   error of at most C x / log(x)^2.                                        *)
(* - Range 2 (ARTIN_RANGE_2), for x >= e^12. The number of the p <= x such   *)
(*   that some prime q with (log x)/6 < q <= sqrt(x) / log(x)^3 divides i(p) *)
(*   is at most the sum over these q of the number of the p <= x with        *)
(*   q | i(p) (CARD_EXISTS_LE_SUM of Extras/hooley_sieve.ml), each of which  *)
(*   is at most Li(x) / (q (q - 1)) + C sqrt(x) log x. Here                  *)
(*   1 / (q (q - 1)) <= 2 / q^2, the sum of the 1 / q^2 over the primes      *)
(*   q >= (log x)/6 is at most 18 / log x (SUM_PRIME_SQUARES_TAIL of         *)
(*   Sieve/primes.ml), Li(x) <= 4 x / log x (ARTIN_LI_LE of                  *)
(*   Extras/hooley_sieve.ml), and there are at most sqrt(x) / log(x)^3       *)
(*   primes q: at most (144 + C) x / log(x)^2.                               *)
(* - Ranges 3 and 4 are ARTIN_RANGE_3 and ARTIN_RANGE_4 of                   *)
(*   Extras/hooley_sieve.ml: at most C x log(log x) / log(x)^2 primes p <= x *)
(*   with p == 1 (mod q) for some prime q between sqrt(x) / log(x)^3 and     *)
(*   sqrt(x) log x (the theorem of Brun and Titchmarsh), and at most         *)
(*   x / log(x)^2 with q | i(p) for some prime q > sqrt(x) log x.            *)
(* - The ranges cover (ARTIN_COVER): a prime p <= x with primitive root 2 is *)
(*   counted in range 1, and a prime counted in range 1 with i(p) > 1 is     *)
(*   counted in range 2, 3 or 4, as a prime q that divides i(p) is greater   *)
(*   than (log x)/6 and has p == 1 (mod q). So N(x) is the product over the  *)
(*   primes q <= (log x)/6 times Li(x), with an error of at most             *)
(*   C x log(log x) / log(x)^2 for large x (ARTIN_RANGES).                   *)
(* - Artin's constant (ARTIN_CONSTANT of Extras/hooley_sieve.ml): the        *)
(*   products over the primes q <= m decrease to a limit A > 0 and are at    *)
(*   most A + 1/m. For log x >= 6 the product over the q <= (log x)/6 is     *)
(*   therefore within 12 / log x of A, which with Li(x) <= 4 x / log x gives *)
(*   the formula for large x (ARTIN_HOOLEY_LARGE). On a bounded range        *)
(*   3 <= x <= X both N(x) and A Li(x) are at most 4 x, and                  *)
(*   log(log x) >= log(log 3) > 0 (ARTIN_HOOLEY_SMALL):                      *)
(*   ARTIN_PRIMITIVE_ROOT_2_HOOLEY.                                          *)
(* - Li(n) log(n) / n tends to 1 (ARTIN_LI_PNT), by the prime number theorem *)
(*   (PNT of 100/pnt.ml) and pi(x) = Li(x) + O(sqrt(x) log x) (VON_KOCH_PI   *)
(*   of Extras/von_koch.ml; any o(x / log x) would do). With the formula,    *)
(*   N(n) log(n) / n differs from A Li(n) log(n) / n by at most              *)
(*   C log(log n) / log n <= 2 C / sqrt(log n): ARTIN_PRIMITIVE_ROOT_2.      *)
(* - If only finitely many primes had the primitive root 2, N(n) would be    *)
(*   bounded and N(n) log(n) / n would tend to 0, not to A > 0:              *)
(*   ARTIN_PRIMITIVE_ROOT_2_INFINITE.                                        *)
(* The error term is Hooley's. The second range ends at sqrt(x) / log(x)^3,  *)
(* so that the number of the primes q of that range needs no estimate, and   *)
(* range 3 pays for it with a constant only. The main term of range 1 is the *)
(* finite product itself, which is compared with A at the end, so that no    *)
(* sum over all squarefree k is needed.                                      *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   ARTIN_NUM_FLOOR               the integer part of a real number y >= 0  *)
(*                                 as a natural number                       *)
(*   ARTIN_LOG_LARGE               log x >= 12 and log(log x) >= 1 for       *)
(*                                 x >= e^12                                 *)
(*   ARTIN_ROOTS                   the square root and the fourth root of    *)
(*                                 x >= 2 are at least 1 and at most x       *)
(*   ARTIN_PRIMORIAL_SQUAREFREE    primorial m, the product of the primes up *)
(*                                 to m, is squarefree                       *)
(*   ARTIN_SPLIT_COUNT             the count of the primes with k | i(p),    *)
(*                                 for k <= x: the error is C sqrt(x) log x  *)
(*   ARTIN_RANGE_1, ARTIN_RANGE_2  the first two ranges                      *)
(*   ARTIN_COVER                   the four ranges cover                     *)
(*   ARTIN_RANGES                  the formula with the product over the     *)
(*                                 primes q <= (log x)/6                     *)
(*   ARTIN_HOOLEY_LARGE, ARTIN_HOOLEY_SMALL                                  *)
(*                                 the formula for large x, and on a bounded *)
(*                                 range                                     *)
(*   ARTIN_LI_PNT                  Li(n) log(n) / n tends to 1               *)
(*                                                                           *)
(* Needs: Extras/kummer_split_primes.ml (KUMMER_2_SPLIT_COUNT),              *)
(* Extras/hooley_sieve.ml (ARTIN_PRIMITIVE_INDEX, ARTIN_INDEX,               *)
(* ARTIN_SIEVE_IDENTITY, ARTIN_EULER_PRODUCT_FINITE, ARTIN_CONSTANT,         *)
(* ARTIN_LI_LE, ARTIN_RANGE_3, ARTIN_RANGE_4, CARD_EXISTS_LE_SUM) and        *)
(* Extras/von_koch.ml (VON_KOCH_PI). Of HOL Light: 100/pnt.ml (PNT),         *)
(* 100/bertrand.ml (PRIMORIAL_LE_4_EXP), Sieve/primes.ml                     *)
(* (SUM_PRIME_SQUARES_TAIL, FINITE_PRIMES_LE_REAL), Sieve/nt.ml              *)
(* (LOG_POW_LE_SQRT, CARD_NUM_LE_REAL, FINITE_NUM_RANGE_LE, LOG_2_UPPER,     *)
(* LOG_3_LOWER, LOG_GE_1), Sieve/bernoulli_primorial.ml (primorial,          *)
(* FINITE_PRIMORIAL_PRIMES, PRIMORIAL_NZ), Library/pocklington.ml (order,    *)
(* phi, squarefree, PHI_PRIME, SQUAREFREE_NPRODUCT, SQUAREFREE_DIVISOR,      *)
(* SQUAREFREE_0, PRIME_IMP_SQUAREFREE), Library/multiplicative.ml (mobius,   *)
(* REAL_ABS_MOBIUS), Library/prime.ml (PRIME_FACTOR, PRIME_GE_2,             *)
(* PRIME_IMP_NZ, PRIME_1, DISTINCT_PRIME_COPRIME, DIVIDES_ZERO,              *)
(* FINITE_DIVISORS), Library/floor.ml (FLOOR, FLOOR_POS, REAL_LE_FLOOR,      *)
(* INTEGER_CLOSED), Multivariate/transcendentals.ml (LOG_MUL, LOG_POW,       *)
(* LOG_SQRT, LOG_EXP, LOG_POS, LOG_POS_LT, LOG_MONO_LE, LOG_MONO_LE_IMP,     *)
(* REAL_EXP_LE_X, REAL_EXP_POS_LT), Multivariate/metric.ml                   *)
(* (EVENTUALLY_SEQUENTIALLY, TRIVIAL_LIMIT_SEQUENTIALLY) and                 *)
(* Multivariate/realanalysis.ml (REALLIM_TRANSFORM, REALLIM_NULL_COMPARISON, *)
(* REALLIM_NULL_LMUL, REALLIM_LMUL, REALLIM_UNIQUE, REALLIM_1_OVER_LOG,      *)
(* REALLIM_LOG_OVER_N, REALLIM_REAL_CONTINUOUS_FUNCTION,                     *)
(* REAL_CONTINUOUS_AT_SQRT), with the files below them.                      *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/kummer_split_primes.ml";;
type_invention_error := false;;
needs "Extras/hooley_sieve.ml";;
type_invention_error := false;;
needs "Extras/von_koch.ml";;
type_invention_error := false;;
needs "Library/floor.ml";;
needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/multiplicative.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/transcendentals.ml";;
needs "100/bertrand.ml";;
needs "100/pnt.ml";;
needs "Sieve/nt.ml";;
needs "Sieve/primes.ml";;
needs "Sieve/bernoulli_primorial.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The integer part of a real number y >= 0, as a natural number m: the      *)
(* natural numbers q <= y are those with q <= m.                             *)
(* ------------------------------------------------------------------------- *)

let ARTIN_NUM_FLOOR = prove
 (`!y. &0 <= y
       ==> ?m. &m <= y /\ y < &m + &1 /\ !q. &q <= y <=> q <= m`,
  SMT_TAC[FLOOR_POS; FLOOR; REAL_LE_FLOOR; INTEGER_CLOSED; REAL_OF_NUM_LE]);;

(* ------------------------------------------------------------------------- *)
(* For x >= e^12: x >= 2, log x >= 12 and log(log x) >= 1.                   *)
(* ------------------------------------------------------------------------- *)

let ARTIN_LOG_LARGE = prove
 (`!x. exp(&12) <= x ==> &2 <= x /\ &12 <= log x /\ &1 <= log(log x)`,
  SMT_TAC[LOG_MONO_LE_IMP; LOG_EXP; REAL_EXP_POS_LT; REAL_EXP_LE_X;
          LOG_GE_1]);;

(* ------------------------------------------------------------------------- *)
(* For x >= 2: the square root and the fourth root of x are at least 1 and   *)
(* at most x.                                                                *)
(* ------------------------------------------------------------------------- *)

let ARTIN_ROOTS = prove
 (`!x. &2 <= x
       ==> &0 < x /\ &0 < log x /\
           &1 <= sqrt x /\ sqrt x pow 2 = x /\ sqrt x <= x /\
           &1 <= sqrt(sqrt x) /\ sqrt(sqrt x) pow 2 = sqrt x /\
           sqrt(sqrt x) pow 4 = x /\ sqrt(sqrt x) <= x`,
  SMT_TAC[LOG_POS_LT; REAL_LE_RSQRT; SQRT_POW_2; SQRT_POS_LE; REAL_POW_ONE;
          REAL_POW_POW; REAL_POW_MONO; REAL_POW_1;
          ARITH_RULE `2 * 2 = 4 /\ 1 <= 2 /\ 1 <= 4`]);;

(* ------------------------------------------------------------------------- *)
(* The primorial of m, the product of the primes up to m, is squarefree.     *)
(* ------------------------------------------------------------------------- *)

let ARTIN_PRIMORIAL_SQUAREFREE = prove
 (`!m. squarefree(primorial m)`,
  SIMP_TAC[primorial; SQUAREFREE_NPRODUCT; FINITE_PRIMORIAL_PRIMES;
           pairwise; IN_ELIM_THM] THEN
  MESON_TAC[DISTINCT_PRIME_COPRIME; PRIME_IMP_SQUAREFREE]);;

(* ------------------------------------------------------------------------- *)
(* The count of the primes that split completely in the Kummer field of k,   *)
(* for k <= x: there log(k x) <= 2 log x, and the constant is made           *)
(* nonnegative. This is the form in which both ranges use the count.         *)
(* ------------------------------------------------------------------------- *)

let ARTIN_SPLIT_COUNT = prove
 (`?C. &0 <= C /\
       !k x. squarefree k /\ &k <= x /\ &2 <= x
             ==> abs(&(CARD {p | prime p /\ &p <= x /\ (p == 1) (mod k) /\
                                 (2 EXP ((p - 1) DIV k) == 1) (mod p)}) -
                     real_integral (real_interval[&2,x]) (\t. inv(log t)) /
                     (&k * &(phi k)))
                 <= C * sqrt x * log x`,
  X_CHOOSE_TAC `C:real` KUMMER_2_SPLIT_COUNT THEN
  EXISTS_TAC `&2 * abs C` THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`k:num`; `x:real`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`k:num`; `x:real`]) THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_MUL] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  SUBGOAL_THEN `&1 <= &k` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LE; ARITH_RULE `1 <= k <=> ~(k = 0)`] THEN
    ASM_MESON_TAC[SQUAREFREE_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= log(&k * x) /\ log(&k * x) <= &2 * log x`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[LOG_MUL; LOG_POS; LOG_MONO_LE_IMP]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= sqrt x` ASSUME_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `abs C * sqrt x * log(&k * x)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LE_MUL] THEN
    REAL_ARITH_TAC;
    REWRITE_TAC[REAL_ARITH `(&2 * c) * s * l = c * s * &2 * l`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Range 1: the primes q <= (log x)/6. With m the integer part of (log x)/6  *)
(* and P = primorial m, the product of the primes up to m, the count is a    *)
(* sum over the divisors k of P (inclusion and exclusion) and its main term  *)
(* is the finite Euler product times Li(x). There are at most                *)
(* P <= 4^m <= x^(1/4) divisors, each k <= x^(1/4) with an error of at most  *)
(* C sqrt(x) log x, and log(x)^3 <= 1728 x^(1/4).                            *)
(* ------------------------------------------------------------------------- *)

let ARTIN_RANGE_1 = prove
 (`?C. !x. &2 <= x
           ==> abs(&(CARD {p | prime p /\ &p <= x /\ ~(p = 2) /\
                               !q. prime q /\ &q <= log x / &6
                                   ==> ~(q divides (p - 1) DIV order p 2)}) -
                   product {q | prime q /\ &q <= log x / &6}
                           (\q. &1 - inv(&q * (&q - &1))) *
                   real_integral (real_interval[&2,x]) (\t. inv(log t)))
               <= C * x / log x pow 2`,
  X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC ARTIN_SPLIT_COUNT THEN
  EXISTS_TAC `&1728 * C` THEN X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ARTIN_ROOTS) THEN
  ABBREV_TAC `r = sqrt(sqrt x)` THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < r` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `log x / &6` ARTIN_NUM_FLOOR) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[ARTIN_SIEVE_IDENTITY; GSYM ARTIN_EULER_PRODUCT_FINITE] THEN
  MP_TAC(SPEC `m:num` PRIMORIAL_NZ) THEN
  MP_TAC(SPEC `m:num` ARTIN_PRIMORIAL_SQUAREFREE) THEN
  MP_TAC(REWRITE_RULE[GSYM primorial] (SPEC `m:num` PRIMORIAL_LE_4_EXP)) THEN
  ABBREV_TAC `P = primorial m` THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `&P <= r` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `&4 pow m` THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LE]; ALL_TAC] THEN
    SUBGOAL_THEN `log(&4 pow m) <= log r` MP_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC LOG_MONO_LE THEN
      ASM_SIMP_TAC[REAL_POW_LT; REAL_OF_NUM_LT; ARITH]] THEN
    SUBGOAL_THEN `log(&4) <= &3 / &2 /\ log x = &4 * log r`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [SUBGOAL_THEN `&4 = &2 pow 2` SUBST1_TAC THENL
         [CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
        SIMP_TAC[LOG_POW; REAL_OF_NUM_LT; ARITH] THEN
        MP_TAC LOG_2_UPPER THEN REAL_ARITH_TAC;
        ASM_MESON_TAC[LOG_POW]];
      ALL_TAC] THEN
    SIMP_TAC[LOG_POW; REAL_OF_NUM_LT; ARITH] THEN
    TRANS_TAC REAL_LE_TRANS `&m * &3 / &2` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_POS];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `log x pow 3 <= &1728 * r` ASSUME_TAC THENL
   [MP_TAC(SPECL [`3`; `sqrt x`] LOG_POW_LE_SQRT) THEN
    ASM_SIMP_TAC[LOG_SQRT] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM SUM_SUB; GSYM SUM_RMUL; FINITE_DIVISORS] THEN
  TRANS_TAC REAL_LE_TRANS
   `&(CARD {k | k divides P}) * C * sqrt x * log x` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_ABS_BOUND THEN ASM_SIMP_TAC[FINITE_DIVISORS] THEN
    X_GEN_TAC `k:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    REWRITE_TAC[REAL_ARITH `m * c - m / d * l = m * (c - l / d)`;
                REAL_ABS_MUL] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    REWRITE_TAC[REAL_ABS_POS; REAL_ABS_MOBIUS] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[SQUAREFREE_DIVISOR]; ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `&P` THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_MESON_TAC[DIVIDES_LE];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&(CARD {k | k divides P}) <= r` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `&P` THEN ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN
    TRANS_TAC LE_TRANS `CARD(1..P)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC CARD_SUBSET THEN
      REWRITE_TAC[FINITE_NUMSEG; SUBSET; IN_ELIM_THM; IN_NUMSEG] THEN
      X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP DIVIDES_LE) THEN
      ASM_CASES_TAC `k = 0` THENL
       [ASM_MESON_TAC[DIVIDES_ZERO]; ASM_SIMP_TAC[LE_1]];
      REWRITE_TAC[CARD_NUMSEG_1; LE_REFL]];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `r * C * sqrt x * log x` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `log x <= (&1728 * r) / log x pow 2` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_POW_LT] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(&1728 * C) * x / log x pow 2 =
    r * C * sqrt x * (&1728 * r) / log x pow 2`
  SUBST1_TAC THENL
   [MAP_EVERY (fun t -> UNDISCH_THEN t (SUBST1_TAC o SYM))
     [`r pow 2 = sqrt x`; `r pow 4 = x`] THEN
    REAL_ARITH_TAC;
    REPEAT(MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Range 2: the primes q with (log x)/6 < q <= sqrt(x) / log(x)^3. The count *)
(* is at most the sum over these q of the counts for k = q, each at most     *)
(* 2 Li(x) / q^2 + C sqrt(x) log x; the sum of the 1/q^2 is at most          *)
(* 18 / log x, and there are at most sqrt(x) / log(x)^3 primes q.            *)
(* ------------------------------------------------------------------------- *)

let ARTIN_RANGE_2 = prove
 (`?C X. !x. X <= x
             ==> &(CARD {p | prime p /\ &p <= x /\ ~(p = 2) /\
                             ?q. prime q /\ log x / &6 < &q /\
                                 &q <= sqrt x / log x pow 3 /\
                                 q divides (p - 1) DIV order p 2})
                 <= C * x / log x pow 2`,
  X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC ARTIN_SPLIT_COUNT THEN
  MAP_EVERY EXISTS_TAC [`&144 + C`; `exp(&12)`] THEN
  X_GEN_TAC `x:real` THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP ARTIN_LOG_LARGE) THEN
  MP_TAC(SPEC `x:real` ARTIN_LI_LE) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `li = real_integral (real_interval[&2,x]) (\t. inv(log t))` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ARTIN_ROOTS) THEN
  SUBGOAL_THEN
   `&0 <= sqrt x / log x pow 3 /\ sqrt x / log x pow 3 <= sqrt x`
  MP_TAC THENL
   [SUBGOAL_THEN `&1 <= log x pow 3` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_LE_LDIV_EQ;
                 REAL_ARITH `&1 <= z ==> &0 < z`] THEN
    REWRITE_TAC[REAL_MUL_LZERO] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ABBREV_TAC `y = sqrt x / log x pow 3` THEN STRIP_TAC] THEN
  SUBGOAL_THEN
   `{p | prime p /\ &p <= x /\ ~(p = 2) /\
         ?q. prime q /\ log x / &6 < &q /\ &q <= y /\
             q divides (p - 1) DIV order p 2} =
    {p | prime p /\ &p <= x /\
         ?q. prime q /\ log x / &6 < &q /\ &q <= y /\
             (p == 1) (mod q) /\ (2 EXP ((p - 1) DIV q) == 1) (mod p)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    MESON_TAC[ARTIN_INDEX; PRIME_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {q | prime q /\ log x / &6 < &q /\ &q <= y}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{q | prime q /\ &q <= y}` THEN
    REWRITE_TAC[FINITE_PRIMES_LE_REAL] THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\q p. (p == 1) (mod q) /\ (2 EXP ((p - 1) DIV q) == 1) (mod p)`;
    `{p | prime p /\ &p <= x}`;
    `{q | prime q /\ log x / &6 < &q /\ &q <= y}`] CARD_EXISTS_LE_SUM) THEN
  ASM_REWRITE_TAC[FINITE_PRIMES_LE_REAL; IN_ELIM_THM; GSYM CONJ_ASSOC] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  TRANS_TAC REAL_LE_TRANS
   `sum {q | prime q /\ log x / &6 < &q /\ &q <= y}
        (\q. (&2 * li) * inv(&q pow 2) + C * sqrt x * log x)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
    SUBGOAL_THEN `&2 <= &q` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`q:num`; `x:real`]) THEN
    ASM_SIMP_TAC[PRIME_IMP_SQUAREFREE; PHI_PRIME; GSYM REAL_OF_NUM_SUB;
                 ARITH_RULE `2 <= q ==> 1 <= q`] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH
     `b <= d ==> abs(a - b) <= c ==> a <= d + c`) THEN
    REWRITE_TAC[real_div; REAL_ARITH `(&2 * l) * i = l * &2 * i`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&2 * inv(&q pow 2) = inv(&q pow 2 / &2)` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_INV_DIV] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN
    MP_TAC(SPECL [`&q`; `&q - &2`] REAL_LE_MUL) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_ADD; SUM_LMUL; SUM_CONST] THEN
  SUBGOAL_THEN
   `sum {q | prime q /\ log x / &6 < &q /\ &q <= y} (\q. inv(&q pow 2))
    <= &18 / log x`
  ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS
     `sum {p | prime p /\ log x / &6 <= &p /\ &p < y + &1}
          (\p. inv(&p pow 2))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
      REWRITE_TAC[REAL_LE_INV_EQ; REAL_LE_POW_2] THEN CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `{p | prime p /\ &p <= y + &1}` THEN
        REWRITE_TAC[FINITE_PRIMES_LE_REAL];
        ALL_TAC] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      MP_TAC(SPECL [`log x / &6`; `y + &1`] SUM_PRIME_SQUARES_TAIL) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH `b = c ==> a <= b ==> a <= c`) THEN
      REWRITE_TAC[real_div; REAL_INV_MUL; REAL_INV_INV] THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&(CARD {q | prime q /\ log x / &6 < &q /\ &q <= y}) <= y`
  ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `&(CARD {m | 1 <= m /\ &m <= y})` THEN
    ASM_SIMP_TAC[CARD_NUM_LE_REAL; REAL_OF_NUM_LE] THEN
    MATCH_MP_TAC CARD_SUBSET THEN REWRITE_TAC[FINITE_NUM_RANGE_LE] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[PRIME_IMP_NZ; LE_1];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `a <= &144 * z /\ b <= c * z ==> a + b <= (&144 + c) * z`) THEN
  CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `(&2 * li) * &18 / log x` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `(&2 * &4 * x / log x) * &18 / log x` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC];
      REWRITE_TAC[real_div; REAL_POW_2; REAL_INV_MUL] THEN REAL_ARITH_TAC];
    TRANS_TAC REAL_LE_TRANS `C * sqrt x * y * log x` THEN CONJ_TAC THENL
     [REPEAT(MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      EXPAND_TAC "y" THEN MATCH_MP_TAC REAL_EQ_IMP_LE THEN
      SUBGOAL_THEN `~(log x = &0)` MP_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      UNDISCH_TAC `sqrt x pow 2 = x` THEN CONV_TAC REAL_FIELD]]);;

(* ------------------------------------------------------------------------- *)
(* The four ranges cover. A prime p <= x with primitive root 2 lies in the   *)
(* set of range 1, and a prime of that set without primitive root 2 lies in  *)
(* the set of range 2, 3 or 4, since the index (p - 1) / order then has a    *)
(* prime factor q > (log x)/6. So if the count of range 1 is within b1 of a  *)
(* number e and the counts of ranges 2, 3, 4 are at most b2, b3, b4, the     *)
(* number of the primes p <= x with primitive root 2 is within               *)
(* b1 + b2 + b3 + b4 of e.                                                   *)
(* ------------------------------------------------------------------------- *)

let ARTIN_COVER = prove
 (`!x e b1 b2 b3 b4.
        abs(&(CARD {p | prime p /\ &p <= x /\ ~(p = 2) /\
                        !q. prime q /\ &q <= log x / &6
                            ==> ~(q divides (p - 1) DIV order p 2)}) - e)
        <= b1 /\
        &(CARD {p | prime p /\ &p <= x /\ ~(p = 2) /\
                    ?q. prime q /\ log x / &6 < &q /\
                        &q <= sqrt x / log x pow 3 /\
                        q divides (p - 1) DIV order p 2}) <= b2 /\
        &(CARD {p | prime p /\ &p <= x /\
                    ?q. prime q /\ sqrt x / log x pow 3 < &q /\
                        &q <= sqrt x * log x /\ (p == 1) (mod q)}) <= b3 /\
        &(CARD {p | prime p /\ &p <= x /\ ~(p = 2) /\
                    ?q. prime q /\ sqrt x * log x < &q /\
                        q divides (p - 1) DIV order p 2}) <= b4
        ==> abs(&(CARD {p | prime p /\ &p <= x /\ order p 2 = p - 1}) - e)
            <= b1 + b2 + b3 + b4`,
  let lemma = prove
   (`!s n n1 m2 m3 m4:A->bool.
        FINITE s /\ n SUBSET n1 /\ n1 SUBSET n UNION m2 UNION m3 UNION m4 /\
        n SUBSET s /\ m2 SUBSET s /\ m3 SUBSET s /\ m4 SUBSET s
        ==> !e b1 b2 b3 b4.
                abs(&(CARD n1) - e) <= b1 /\ &(CARD m2) <= b2 /\
                &(CARD m3) <= b3 /\ &(CARD m4) <= b4
                ==> abs(&(CARD n) - e) <= b1 + b2 + b3 + b4`,
    SMT_TAC[CARD_SUBSET; CARD_UNION_LE; FINITE_SUBSET; FINITE_UNION;
            REAL_OF_NUM_ADD; REAL_OF_NUM_LE]) in
  GEN_TAC THEN MATCH_MP_TAC lemma THEN
  EXISTS_TAC `{p | prime p /\ &p <= x}` THEN
  REWRITE_TAC[FINITE_PRIMES_LE_REAL] THEN
  REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THEN X_GEN_TAC `p:num` THEN
  ASM_CASES_TAC `prime p` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `&p <= x` THEN ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[ARTIN_PRIMITIVE_INDEX; ARTIN_INDEX; PRIME_FACTOR; PRIME_1;
              DIVIDES_ONE; PRIME_IMP_NZ]);;

(* ------------------------------------------------------------------------- *)
(* The four ranges together: Hooley's formula with the product over the      *)
(* primes q <= (log x)/6 in the place of Artin's constant.                   *)
(* ------------------------------------------------------------------------- *)

let ARTIN_RANGES = prove
 (`?C X. !x. X <= x
             ==> abs(&(CARD {p | prime p /\ &p <= x /\ order p 2 = p - 1}) -
                     product {q | prime q /\ &q <= log x / &6}
                             (\q. &1 - inv(&q * (&q - &1))) *
                     real_integral (real_interval[&2,x]) (\t. inv(log t)))
                 <= C * x * log(log x) / log x pow 2`,
  let lemma = prove
   (`!c g h. &0 <= g /\ g <= h ==> c * g <= abs c * h`,
    REPEAT STRIP_TAC THEN TRANS_TAC REAL_LE_TRANS `abs c * g` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL; MATCH_MP_TAC REAL_LE_LMUL] THEN
    ASM_REAL_ARITH_TAC) in
  X_CHOOSE_TAC `C1:real` ARTIN_RANGE_1 THEN
  X_CHOOSE_THEN `C2:real` (X_CHOOSE_TAC `X2:real`) ARTIN_RANGE_2 THEN
  X_CHOOSE_THEN `C3:real` (X_CHOOSE_TAC `X3:real`) ARTIN_RANGE_3 THEN
  MAP_EVERY EXISTS_TAC
   [`abs C1 + abs C2 + abs C3 + &1`; `abs X2 + abs X3 + exp(&12)`] THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `X2 <= x /\ X3 <= x /\ exp(&12) <= x` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `&12` REAL_EXP_POS_LT) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ARTIN_LOG_LARGE) THEN
  TRANS_TAC REAL_LE_TRANS
   `C1 * x / log x pow 2 + C2 * x / log x pow 2 +
    C3 * x * log(log x) / log x pow 2 + x / log x pow 2` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ARTIN_COVER THEN ASM_SIMP_TAC[ARTIN_RANGE_4]; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= x / log x pow 2 /\
    x / log x pow 2 <= x * log(log x) / log x pow 2`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[real_div] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN
      REWRITE_TAC[REAL_LE_INV_EQ; REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_REWRITE_TAC[REAL_LE_INV_EQ; REAL_LE_POW_2]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`C1:real`; `x / log x pow 2`;
                `x * log(log x) / log x pow 2`] lemma) THEN
  MP_TAC(SPECL [`C2:real`; `x / log x pow 2`;
                `x * log(log x) / log x pow 2`] lemma) THEN
  MP_TAC(SPECL [`C3:real`; `x * log(log x) / log x pow 2`;
                `x * log(log x) / log x pow 2`] lemma) THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The asymptotic formula for large x, for a number A that the partial       *)
(* products of the 1 - 1/(q (q - 1)) approach from above at the rate 1/m:    *)
(* the product over the primes q <= (log x)/6 is within 12 / log x of A,     *)
(* and the logarithmic integral is at most 4 x / log x.                      *)
(* ------------------------------------------------------------------------- *)

let ARTIN_HOOLEY_LARGE = prove
 (`!A. (!m. 1 <= m
            ==> A <= product {q | prime q /\ q <= m}
                             (\q. &1 - inv(&q * (&q - &1))) /\
                product {q | prime q /\ q <= m}
                        (\q. &1 - inv(&q * (&q - &1))) <= A + inv(&m))
       ==> ?C X. !x. X <= x
                     ==> abs(&(CARD {p | prime p /\ &p <= x /\
                                         order p 2 = p - 1}) -
                             A * real_integral (real_interval[&2,x])
                                               (\t. inv(log t)))
                         <= C * x * log(log x) / log x pow 2`,
  GEN_TAC THEN DISCH_THEN(LABEL_TAC "A") THEN
  X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `X:real` (LABEL_TAC "R"))
    ARTIN_RANGES THEN
  MAP_EVERY EXISTS_TAC [`abs C + &48`; `abs X + exp(&12)`] THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `X <= x /\ exp(&12) <= x` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `&12` REAL_EXP_POS_LT) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ARTIN_LOG_LARGE) THEN
  MP_TAC(SPEC `log x / &6` ARTIN_NUM_FLOOR) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `1 <= m` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM th]) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `inv(&m) <= &12 / log x` ASSUME_TAC THENL
   [SUBGOAL_THEN `&12 / log x = inv(log x / &12)` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_INV_DIV]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN
    UNDISCH_TAC `1 <= m` THEN REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "A" (MP_TAC o SPEC `m:num`) THEN
  REMOVE_THEN "R" (MP_TAC o SPEC `x:real`) THEN
  MP_TAC(SPEC `x:real` ARTIN_LI_LE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `li = real_integral (real_interval[&2,x]) (\t. inv(log t))` THEN
  ABBREV_TAC
   `pm = product {q | prime q /\ q <= m} (\q. &1 - inv(&q * (&q - &1)))` THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 <= (pm - A) * li /\
    (pm - A) * li <= &48 * x * log(log x) / log x pow 2 /\
    C * x * log(log x) / log x pow 2 <= abs C * x * log(log x) / log x pow 2`
  MP_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= x * log(log x) / log x pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC; MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
             REAL_ARITH_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `(&12 / log x) * (&4 * x / log x)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(&12 / log x) * (&4 * x / log x) = &48 * x * &1 / log x pow 2`
  SUBST1_TAC THENL
   [REWRITE_TAC[real_div; REAL_POW_2; REAL_INV_MUL] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
  SUBGOAL_THEN `&0 < log x pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_DIV2_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The same on a bounded range 3 <= x <= X, where both sides are at most a   *)
(* multiple of x: there are at most x primes up to x, the logarithmic        *)
(* integral is at most 4 x, and log(log x) >= log(log 3) > 0.                *)
(* ------------------------------------------------------------------------- *)

let ARTIN_HOOLEY_SMALL = prove
 (`!A X. &0 <= A /\ A <= &1
         ==> ?C. !x. &3 <= x /\ x <= X
                     ==> abs(&(CARD {p | prime p /\ &p <= x /\
                                         order p 2 = p - 1}) -
                             A * real_integral (real_interval[&2,x])
                                               (\t. inv(log t)))
                         <= C * x * log(log x) / log x pow 2`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `&5 * log X pow 2 / log(log(&3))` THEN
  X_GEN_TAC `x:real` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `log x <= log X /\ &1 <= log x /\
    &0 < log(log(&3)) /\ log(log(&3)) <= log(log x)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[LOG_3_LOWER; LOG_MONO_LE_IMP; LOG_POS_LT]; ALL_TAC] THEN
  MP_TAC(SPEC `x:real` ARTIN_LI_LE) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `li = real_integral (real_interval[&2,x]) (\t. inv(log t))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `&(CARD {p | prime p /\ &p <= x /\ order p 2 = p - 1}) <= x`
  ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `&(CARD {m | 1 <= m /\ &m <= x})` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LE] THEN MATCH_MP_TAC CARD_SUBSET THEN
      REWRITE_TAC[FINITE_NUM_RANGE_LE; SUBSET; IN_ELIM_THM] THEN
      MESON_TAC[PRIME_IMP_NZ; LE_1];
      MATCH_MP_TAC CARD_NUM_LE_REAL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `&5 * x` THEN CONJ_TAC THENL
   [SUBGOAL_THEN `&0 <= A * li /\ A * li <= &4 * x` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_MUL] THEN
      TRANS_TAC REAL_LE_TRANS `&1 * &4 * x / log x` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      REWRITE_TAC[REAL_POS] THEN
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&1 <= l ==> &0 < l`] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      MP_TAC(SPEC `CARD {p | prime p /\ &p <= x /\ order p 2 = p - 1}`
        REAL_POS) THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(&5 * log X pow 2 / log(log(&3))) * x * log(log x) / log x pow 2 =
    (&5 * x) * (log X pow 2 * log(log x)) / (log(log(&3)) * log x pow 2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[real_div; REAL_INV_MUL] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < log(log(&3)) * log x pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_MUL_LID] THEN
  GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_LE_POW_2] THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Artin's conjecture for the number 2 with Hooley's error term.             *)
(* ------------------------------------------------------------------------- *)

let ARTIN_PRIMITIVE_ROOT_2_HOOLEY = prove
 (`?A C. &0 < A /\
         ((\N. product {q | prime q /\ q <= N}
                       (\q. &1 - inv(&q * (&q - &1)))) ---> A)
         sequentially /\
         !x. &3 <= x
             ==> abs(&(CARD {p | prime p /\ &p <= x /\ order p 2 = p - 1}) -
                     A * real_integral (real_interval[&2,x])
                                       (\t. inv(log t)))
                 <= C * x * log(log x) / log x pow 2`,
  X_CHOOSE_THEN `A:real` STRIP_ASSUME_TAC ARTIN_CONSTANT THEN
  FIRST_ASSUM(X_CHOOSE_THEN `C1:real` (X_CHOOSE_TAC `X:real`) o
    MATCH_MP ARTIN_HOOLEY_LARGE) THEN
  MP_TAC(SPECL [`A:real`; `X:real`] ARTIN_HOOLEY_SMALL) THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `1`) THEN
    SUBGOAL_THEN `{q | prime q /\ q <= 1} = {}` SUBST1_TAC THENL
     [SMT_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY; PRIME_GE_2];
      SIMP_TAC[PRODUCT_CLAUSES; LE_REFL]];
    DISCH_THEN(X_CHOOSE_TAC `C2:real`)] THEN
  MAP_EVERY EXISTS_TAC [`A:real`; `abs C1 + abs C2`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= x * log(log x) / log x pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    MATCH_MP_TAC LOG_POS THEN
    MP_TAC(SPECL [`&3`; `x:real`] LOG_MONO_LE_IMP) THEN
    MP_TAC LOG_3_LOWER THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISJ_CASES_TAC(REAL_ARITH `X <= x \/ x <= X`) THENL
   [TRANS_TAC REAL_LE_TRANS `C1 * x * log(log x) / log x pow 2`;
    TRANS_TAC REAL_LE_TRANS `C2 * x * log(log x) / log x pow 2`] THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The logarithmic integral against n / log n: Li(n) log n / n tends to 1,   *)
(* by the prime number theorem and the estimate of pi(x) - Li(x) under the   *)
(* Riemann hypothesis (any o(x / log x) would do).                           *)
(* ------------------------------------------------------------------------- *)

let ARTIN_LI_PNT = prove
 (`((\n. real_integral (real_interval[&2,&n]) (\t. inv(log t)) *
         log(&n) / &n) ---> &1) sequentially`,
  X_CHOOSE_TAC `C:real` VON_KOCH_PI THEN
  MATCH_MP_TAC REALLIM_TRANSFORM THEN
  EXISTS_TAC `\n. &(CARD {p | prime p /\ p <= n}) / (&n / log(&n))` THEN
  REWRITE_TAC[PNT] THEN MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN
  EXISTS_TAC `\n. (&216 * abs C) * inv(log(&n))` THEN CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC REALLIM_NULL_LMUL THEN REWRITE_TAC[REALLIM_1_OVER_LOG]] THEN
  REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `2` THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&2 <= &n` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < &n /\ &0 < log(&n) /\ &0 < sqrt(&n) /\ sqrt(&n) pow 2 = &n /\
    log(&n) pow 3 <= &216 * sqrt(&n)`
  MP_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC LOG_POS_LT THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC;
      MP_TAC(SPECL [`3`; `&n`] LOG_POW_LE_SQRT) THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `&n`) THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN
  MAP_EVERY ABBREV_TAC
   [`s = sqrt(&n)`; `l = log(&n)`;
    `li = real_integral (real_interval[&2,&n]) (\t. inv(log t))`;
    `pn = &(CARD {p | prime p /\ p <= n})`] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `pn / (&n / l) - li * l / &n = (pn - li) * l / &n`
  SUBST1_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`&0 < &n`; `&0 < l`] THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= l / &n` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_MUL] THEN
  FIRST_ASSUM(SUBST1_TAC o GEN_REWRITE_RULE I [GSYM REAL_ABS_REFL]) THEN
  TRANS_TAC REAL_LE_TRANS `(abs C * s * l) * l / &n` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS `C * s * l:real` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(abs C * s * l) * l / &n = abs C * l pow 3 / (s * l) /\
    (&216 * abs C) * inv l = abs C * (&216 * s) / (s * l)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [UNDISCH_THEN `s pow 2 = &n` (SUBST1_TAC o SYM) THEN
    MAP_EVERY UNDISCH_TAC [`&0 < s`; `&0 < l`] THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
  ASM_SIMP_TAC[REAL_LE_DIV2_EQ; REAL_LT_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Artin's conjecture for the number 2: the density of the primes with       *)
(* primitive root 2 among the primes is Artin's constant.                    *)
(* ------------------------------------------------------------------------- *)

let ARTIN_PRIMITIVE_ROOT_2 = prove
 (`?A. &0 < A /\
       ((\N. product {q | prime q /\ q <= N}
                     (\q. &1 - inv(&q * (&q - &1)))) ---> A)
       sequentially /\
       ((\n. &(CARD {p | prime p /\ p <= n /\ order p 2 = p - 1}) *
             log(&n) / &n) ---> A) sequentially`,
  X_CHOOSE_THEN `A:real` (X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC)
    ARTIN_PRIMITIVE_ROOT_2_HOOLEY THEN
  EXISTS_TAC `A:real` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REALLIM_TRANSFORM THEN
  EXISTS_TAC
   `\n. A * real_integral (real_interval[&2,&n]) (\t. inv(log t)) *
            log(&n) / &n` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MP_TAC(SPEC `A:real` (MATCH_MP REALLIM_LMUL ARTIN_LI_PNT)) THEN
    REWRITE_TAC[REAL_MUL_RID]] THEN
  MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN
  EXISTS_TAC `\n. (&2 * abs C) * sqrt(inv(log(&n)))` THEN CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC REALLIM_NULL_LMUL THEN
    MP_TAC(ISPECL [`sqrt`; `sequentially`; `\n. inv(log(&n))`; `&0`]
      REALLIM_REAL_CONTINUOUS_FUNCTION) THEN
    REWRITE_TAC[REAL_CONTINUOUS_AT_SQRT; REALLIM_1_OVER_LOG; SQRT_0]] THEN
  REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `3` THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&3 <= &n` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= log(&n)` ASSUME_TAC THENL
   [ASM_SMT_TAC[LOG_MONO_LE_IMP; LOG_3_LOWER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < &n /\ &0 < sqrt(log(&n)) /\ sqrt(log(&n)) pow 2 = log(&n) /\
    &0 <= log(log(&n)) /\ log(log(&n)) <= &2 * sqrt(log(&n))`
  MP_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC LOG_POS THEN ASM_REWRITE_TAC[];
      MP_TAC(SPECL [`1`; `log(&n)`] LOG_POW_LE_SQRT) THEN
      ASM_REWRITE_TAC[REAL_POW_1; REAL_MUL_RID]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `&n`) THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_LE; SQRT_INV] THEN
  MAP_EVERY ABBREV_TAC
   [`l = log(&n)`; `w = sqrt l`; `ll = log l`;
    `li = real_integral (real_interval[&2,&n]) (\t. inv(log t))`;
    `N = &(CARD {p | prime p /\ p <= n /\ order p 2 = p - 1})`] THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[REAL_ARITH `a * l * i - n * i = (a * l - n) * i`] THEN
  SUBGOAL_THEN `&0 <= l / &n` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_MUL] THEN
  FIRST_ASSUM(SUBST1_TAC o GEN_REWRITE_RULE I [GSYM REAL_ABS_REFL]) THEN
  ONCE_REWRITE_TAC[REAL_ABS_SUB] THEN
  TRANS_TAC REAL_LE_TRANS `(C * &n * ll / l pow 2) * l / &n` THEN
  ASM_SIMP_TAC[REAL_LE_RMUL] THEN
  SUBGOAL_THEN
   `(C * &n * ll / l pow 2) * l / &n = C * ll / l /\
    (&2 * abs C) * inv w = abs C * (&2 * w) / l`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [UNDISCH_THEN `w pow 2 = l` (SUBST1_TAC o SYM) THEN
    MAP_EVERY UNDISCH_TAC [`&0 < &n`; `&0 < w`] THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `abs C * ll / l` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    ASM_SIMP_TAC[REAL_LE_DIV2_EQ; REAL_ARITH `&1 <= l ==> &0 < l`]]);;

(* ------------------------------------------------------------------------- *)
(* There are infinitely many primes with primitive root 2: otherwise their   *)
(* number up to n, times log n / n, would tend to 0 and not to A > 0.        *)
(* ------------------------------------------------------------------------- *)

let ARTIN_PRIMITIVE_ROOT_2_INFINITE = prove
 (`INFINITE {p | prime p /\ order p 2 = p - 1}`,
  X_CHOOSE_THEN `A:real` STRIP_ASSUME_TAC ARTIN_PRIMITIVE_ROOT_2 THEN
  REWRITE_TAC[INFINITE] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `((\n. &(CARD {p | prime p /\ p <= n /\ order p 2 = p - 1}) *
          log(&n) / &n) ---> &0) sequentially`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN
    EXISTS_TAC
     `\n. &(CARD {p | prime p /\ order p 2 = p - 1}) * log(&n) / &n` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `1` THEN
      X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `&0 <= log(&n) / &n` ASSUME_TAC THENL
       [MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_POS] THEN
        MATCH_MP_TAC LOG_POS THEN ASM_REWRITE_TAC[REAL_OF_NUM_LE];
        ALL_TAC] THEN
      REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM] THEN
      FIRST_ASSUM(SUBST1_TAC o GEN_REWRITE_RULE I [GSYM REAL_ABS_REFL]) THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN
      MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[] THEN SET_TAC[];
      MATCH_MP_TAC REALLIM_NULL_LMUL THEN REWRITE_TAC[REALLIM_LOG_OVER_N]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`sequentially`;
    `\n. &(CARD {p | prime p /\ p <= n /\ order p 2 = p - 1}) *
         log(&n) / &n`;
    `A:real`; `&0`] REALLIM_UNIQUE) THEN
  ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN ASM_REAL_ARITH_TAC);;

prioritize_real();;
prioritize_num();;
