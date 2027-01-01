(* ========================================================================= *)
(* Hasse's densities. The primes that divide some number 2^n + 1 have the    *)
(* density 17/24 among the primes, and for an odd prime q and an integer a   *)
(* that is not a q-th power the primes p for which q divides the order of    *)
(* a modulo p have the density q / (q^2 - 1); each with the number of        *)
(* these primes up to x and the error term of the extended Riemann           *)
(* hypothesis.                                                               *)
(*                                                                           *)
(*   HASSE_TWO_POWER_PLUS_ONE                                                *)
(*     |- ?C. !x. &2 <= x                                                    *)
(*                ==> abs(&(CARD {p | prime p /\ &p <= x /\                  *)
(*                                    ?n. p divides 2 EXP n + 1}) -          *)
(*                        &17 / &24 *                                        *)
(*                        real_integral (real_interval[&2,x])                *)
(*                                      (\u. inv(log u)))                    *)
(*                    <= C * sqrt x * log x pow 2                            *)
(*   HASSE_ORDER_DIVISIBLE                                                   *)
(*     |- !q a. prime q /\ ODD q /\ ~(?n. a = n pow q)                       *)
(*              ==> ?C. !x. &2 <= x                                          *)
(*                          ==> abs(&(CARD {p | prime p /\ &p <= x /\        *)
(*                                              ~(&p divides a) /\           *)
(*                                              !n. (a pow n == &1)          *)
(*                                                  (mod &p)                 *)
(*                                                  ==> q divides n}) -      *)
(*                                  &q / (&q pow 2 - &1) *                   *)
(*                                  real_integral (real_interval[&2,x])      *)
(*                                                (\u. inv(log u)))          *)
(*                              <= C * sqrt x * log x pow 2                  *)
(*   HASSE_DENSITY_TWO                                                       *)
(*     |- ((\N. &(CARD {p | prime p /\ p <= N /\                             *)
(*                          ?n. p divides 2 EXP n + 1}) /                    *)
(*              &(CARD {p | prime p /\ p <= N})) ---> &17 / &24)             *)
(*        sequentially                                                       *)
(*   HASSE_DENSITY_ODD                                                       *)
(*     |- !q a. prime q /\ ODD q /\ ~(?n. a = n pow q)                       *)
(*              ==> ((\N. &(CARD {p | prime p /\ p <= N /\                   *)
(*                                    ~(&p divides a) /\                     *)
(*                                    !n. (a pow n == &1) (mod &p)           *)
(*                                        ==> q divides n}) /                *)
(*                        &(CARD {p | prime p /\ p <= N}))                   *)
(*                   ---> &q / (&q pow 2 - &1)) sequentially                 *)
(*                                                                           *)
(* In the usual notation. Let Li(x) be the integral of 1 / log t from 2 to   *)
(* x and pi(N) the number of the primes up to N.                             *)
(* - The number of the primes p <= x that divide at least one of the         *)
(*   numbers 2^n + 1, n >= 0, is (17/24) Li(x) + O(sqrt(x) log(x)^2). (The   *)
(*   prime 2 divides 2^0 + 1; an odd prime divides some 2^n + 1 if and       *)
(*   only if the order of 2 modulo it is even.)                              *)
(* - Let q be an odd prime and a an integer that is not the q-th power of    *)
(*   an integer. The number of the primes p <= x that do not divide a and    *)
(*   for which q divides the order of a modulo p is                          *)
(*   (q / (q^2 - 1)) Li(x) + O(sqrt(x) log(x)^2), with a constant that       *)
(*   depends on q and a.                                                     *)
(* - So the proportion of these primes among the primes up to N tends to     *)
(*   17/24 and to q / (q^2 - 1).                                             *)
(* These are the densities of H. Hasse: Mathematische Annalen 162 (1965),    *)
(* 74-76, for the odd primes q, and Mathematische Annalen 166 (1966),        *)
(* 19-23, for the orders that are even, with 17/24 for the base 2. The       *)
(* densities themselves need no hypothesis: the sets are made of             *)
(* countably many sets of primes that split completely in number fields,     *)
(* each of which has a density by Chebotarev's theorem. What is proved       *)
(* here is the count with the error term sqrt(x) log(x)^2, which comes       *)
(* from the extended Riemann hypothesis for the Dedekind zeta functions      *)
(* of the fields Q(zeta_k, a^(1/k)). That hypothesis is a theorem of this    *)
(* repository; it enters through KUMMER_SPLIT_COUNT_FIELD of                 *)
(* Extras/kummer_split_primes.ml, so the statements have no hypothesis.      *)
(* The constants are only said to exist. Not proved here: Hasse's            *)
(* densities for the q-th powers a, which are other numbers, and for the     *)
(* even orders of the bases other than 2; and a form of the second count     *)
(* that is uniform in q and a. In the statements:                            *)
(*                                                                           *)
(* - a is an integer: a pow n is the power of an integer,                    *)
(*   (x == &1) (mod &p) a congruence of integers and &p divides a the        *)
(*   divisibility of integers, with &p and &1 integers. The clause           *)
(*   !n. (a pow n == &1) (mod &p) ==> q divides n says that q divides        *)
(*   every exponent n with a^n == 1 (mod p); for a prime p that does not     *)
(*   divide a this says that q divides the order of a modulo p.              *)
(*   ~(?n. a = n pow q) says that a is not the q-th power of an integer;     *)
(*   it excludes 0, 1 and -1.                                                *)
(* - p divides 2 EXP n + 1 and q divides n are about natural numbers, EXP    *)
(*   is their power, and n = 0 is allowed.                                   *)
(* - real_integral (real_interval[&2,x]) (\u. inv(log u)) is Li(x); CARD is  *)
(*   the number of elements of a finite set; & embeds the natural numbers    *)
(*   in the real numbers where it does not stand beside a;                   *)
(*   (f ---> l) sequentially is the convergence of a real sequence.          *)
(*                                                                           *)
(* The route, for a prime q, an integer a and x >= 2. For j >= 1 let         *)
(*   S_j = {p <= x | p == 1 (mod q^j), a^((p-1)/q^j) == 1 (mod p)},          *)
(*   T_j = {p <= x | p == 1 (mod q^j), a^((p-1)/q^(j-1)) == 1 (mod p)},      *)
(* sets of primes p; T_(j+1) is a subset of S_j.                             *)
(* - The reduction (Extras/hasse_orders.ml). Let p be a prime that does      *)
(*   not divide a and q^j the exact power of q in p - 1. Then q divides      *)
(*   the order of a modulo p if and only if a^((p-1)/q^j) is not 1           *)
(*   modulo p. So the p <= x, not dividing a, with the exact power q^j       *)
(*   and with q not dividing the order are the p of S_j that are not in      *)
(*   T_(j+1) (for j = 0: the p, not dividing a, that are not in T_1),        *)
(*   and if q^(J+1) > x the number of the p <= x, not dividing a, with q     *)
(*   dividing the order is                                                   *)
(*   |T_1| + ... + |T_(J+1)| - |S_1| - ... - |S_J|                           *)
(*   (HASSE_ORDER_DECOMPOSITION).                                            *)
(* - The sets are sets of split primes. S_j is the set of                    *)
(*   KUMMER_SPLIT_COUNT_FIELD for the index k = q^j and the base a, and      *)
(*   T_j is that set for the same index and the base a^q, as                 *)
(*   (a^q)^((p-1)/q^j) = a^((p-1)/q^(j-1)) (HASSE_SPLIT_BASE_POW). So no     *)
(*   field with two indices is needed: apart from the primes that divide     *)
(*   q a, S_j and T_j are the primes that split completely in                *)
(*   Q(zeta_k, a^(1/k)) and in Q(zeta_k, (a^q)^(1/k)), k = q^j, and each     *)
(*   is Li(x) / n up to C sqrt(x) log(|b| k x), with the degree n of the     *)
(*   field, its base b and one constant C.                                   *)
(* - The degrees (Extras/kummer_prime_power.ml). For q odd and a not a       *)
(*   q-th power they are q^j phi(q^j) and q^j phi(q^j) / q                   *)
(*   (HASSE_SPLIT_COUNT_ODD); for q = 2 and a = 2 they are 2, 8,             *)
(*   2^(2j-2) for the base 2 and 1, 4, 2^(2j-3) for the base 4, for          *)
(*   j = 1, j = 2, j >= 3 (HASSE_SPLIT_COUNT_TWO).                           *)
(* - The sum (HASSE_COUNT_SUM, general in q). Take J with                    *)
(*   q^J <= x < q^(J+1) (HASSE_CUT). There are 2 J + 1 <= 4 log x + 1        *)
(*   sets, each with an error at most C sqrt(x) (log |b| + log q +           *)
(*   2 log x) (HASSE_SUM_BOUND): together O(sqrt(x) log(x)^2). The           *)
(*   coefficients of Li(x) add up to                                         *)
(*   q / (q^2 - 1) + 1 / ((q^2 - 1) q^(2J)) for q odd                        *)
(*   (HASSE_COEFFICIENTS_ODD) and to 17/24 + (2/3) / 4^J for q = 2 and       *)
(*   J >= 2 (HASSE_COEFFICIENTS_TWO); the difference to the limit, times     *)
(*   Li(x) <= 4 x / log x (ARTIN_LI_LE of Extras/hooley_sieve.ml), is        *)
(*   bounded, as q^(2J) >= q^J > x / q.                                      *)
(* - For q odd this is HASSE_ORDER_DIVISIBLE. For q = 2 and a = 2 the        *)
(*   primes counted are the odd primes for which the order of 2 is even,     *)
(*   and with the prime 2 they are the primes that divide some 2^n + 1       *)
(*   (HASSE_TWO_POWER_PLUS_ONE_ORDER of Extras/hasse_orders.ml):             *)
(*   HASSE_TWO_POWER_PLUS_ONE.                                               *)
(* - The densities (HASSE_DENSITY_LIMIT, for any set of primes): a count     *)
(*   c Li(x) + O(sqrt(x) log(x)^2) gives the limit c of the proportion       *)
(*   among the primes, by ARTIN_DENSITY_LIMIT_GENERAL of                     *)
(*   Extras/artin_primitive_roots.ml, as log(n)^3 / sqrt(n) tends to 0.      *)
(* The file proves the theorems for odd q first, then those for 2.           *)
(*                                                                           *)
(* Needs Extras/kummer_split_primes.ml (KUMMER_SPLIT_COUNT_FIELD,            *)
(* KUMMER_COMPLEX_FIELD_EXISTS), Extras/artin_primitive_roots.ml             *)
(* (ARTIN_DENSITY_LIMIT_GENERAL), Extras/hooley_sieve.ml (ARTIN_LI_LE),      *)
(* Extras/kummer_prime_power.ml (KUMMER_ODD_PRIME_POWER_DEGREE,              *)
(* KUMMER_ODD_PRIME_POWER_DEGREE_POW, KUMMER_2_POWER_DEGREE,                 *)
(* KUMMER_4_POWER_DEGREE, KUMMER_NOT_POWER_NONZERO) and                      *)
(* Extras/hasse_orders.ml (HASSE_ORDER_DECOMPOSITION,                        *)
(* HASSE_TWO_POWER_PLUS_ONE_ORDER). From HOL Light the proofs cite           *)
(* Sieve/nt.ml (LOG_POW_LE_SQRT, LOG_2_LOWER),                               *)
(* Sieve/primes.ml (FINITE_PRIMES_LE_REAL), Library/pocklington.ml           *)
(* (phi, PHI_PRIMEPOW_ALT, CONG_1_DIVIDES), Library/prime.ml (PRIME_2,       *)
(* PRIME_GE_2, PRIME_IMP_NZ, DIVIDES_REFL), Library/integer.ml               *)
(* (INT_DIVIDES_REFL), Library/ringtheory.ml (RING_OF_INT_OF_NUM),           *)
(* Multivariate/transcendentals.ml (LOG_MUL, LOG_POW, LOG_POS,               *)
(* LOG_POS_LT, LOG_MONO_LE_IMP), Multivariate/metric.ml                      *)
(* (EVENTUALLY_SEQUENTIALLY) and Multivariate/realanalysis.ml                *)
(* (REALLIM_NULL_COMPARISON, REALLIM_NULL_LMUL, REALLIM_1_OVER_LOG).         *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

(* The files that read the proof of the extended Riemann hypothesis come     *)
(* first: with it they read Multivariate/make_complex.ml of HOL Light, which *)
(* must be read before the files that need parts of it.                      *)

type_invention_error := false;;
needs "Extras/kummer_split_primes.ml";;
type_invention_error := false;;
needs "Extras/artin_primitive_roots.ml";;
type_invention_error := false;;
needs "Extras/hooley_sieve.ml";;
type_invention_error := false;;
needs "Extras/kummer_prime_power.ml";;
type_invention_error := false;;
needs "Extras/hasse_orders.ml";;
type_invention_error := false;;
needs "Library/prime.ml";;
type_invention_error := false;;
needs "Library/pocklington.ml";;
type_invention_error := false;;
needs "Library/integer.ml";;
type_invention_error := false;;
needs "Library/ringtheory.ml";;
type_invention_error := false;;
needs "Multivariate/transcendentals.ml";;
type_invention_error := false;;
needs "Multivariate/realanalysis.ml";;
type_invention_error := false;;
needs "Sieve/nt.ml";;
type_invention_error := false;;
needs "Sieve/primes.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The general lemmas: the cut of the sums, the sum of the error terms, the  *)
(* count as a sum of counts of split primes, the base a^q, the density.      *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* HASSE_CUT: for q >= 2 and x >= 1 there is J with q^J <= x < q^(J+1): the  *)
(* least n with x < q^n (there is one, as n < 2^n <= q^n: LT_POW2_REFL) is   *)
(* not 0, as q^0 = 1 <= x.                                                   *)
(* ------------------------------------------------------------------------- *)

let HASSE_CUT = prove
 (`!q x. 2 <= q /\ &1 <= x
         ==> ?J. &(q EXP J) <= x /\ x < &(q EXP (J + 1))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `\n. x < &(q EXP n)` num_WOP) THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
   [MP_TAC(SPEC `x:real` REAL_ARCH_LT) THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    TRANS_TAC REAL_LTE_TRANS `&n` THEN ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN
    TRANS_TAC LE_TRANS `2 EXP n` THEN
    ASM_SIMP_TAC[LT_IMP_LE; LT_POW2_REFL; EXP_MONO_LE_IMP];
    DISCH_THEN(X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN2 MP_TAC MP_TAC)) THEN
    DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `J:num` SUBST1_TAC)
     (SPEC `n:num` num_CASES) THENL
     [ASM_REWRITE_TAC[EXP; LT; GSYM REAL_NOT_LE];
      DISCH_THEN(MP_TAC o SPEC `J:num`) THEN
      REWRITE_TAC[LT; REAL_NOT_LT; ADD1] THEN MESON_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* HASSE_SQRT_LOG: for x >= 2: sqrt(x) >= 1, log x >= log 2 >= 1/2           *)
(* (LOG_2_LOWER), and so sqrt(x) log(x)^2 >= 1/4.                            *)
(* ------------------------------------------------------------------------- *)

let HASSE_SQRT_LOG = prove
 (`!x. &2 <= x
       ==> &1 <= sqrt x /\ &1 / &2 <= log x /\
           &1 / &4 <= sqrt x * log x pow 2`,
  GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `a /\ b /\ (a /\ b ==> c) ==> a /\ b /\ c`) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RSQRT THEN ASM_REAL_ARITH_TAC;
    MP_TAC(SPECL [`&2`; `x:real`] LOG_MONO_LE_IMP) THEN
    MP_TAC LOG_2_LOWER THEN ASM_REAL_ARITH_TAC;
    STRIP_TAC THEN
    SUBST1_TAC(SYM(REAL_RAT_REDUCE_CONV `&1 * (&1 / &2) pow 2`)) THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_POS] THEN
    CONJ_TAC THENL [CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV]);;

(* ------------------------------------------------------------------------- *)
(* HASSE_SUM_BOUND: the sum of n <= J + 1 error terms, where q^J <= x. If    *)
(* |f(j) - u(j) L| <= C sqrt(x) log(M q^j x) for 1 <= j <= n, with M >= 1,   *)
(* then the sum of the f(j) differs from L times the sum of the u(j) by at   *)
(* most 8 |C| (log M + log q + 1) sqrt(x) log(x)^2.                          *)
(* - For j <= J + 1: 1 <= M q^j x <= M (q x) x, so 0 <= log(M q^j x)         *)
(*   <= log M + log q + 2 log x <= (log M + log q + 1) 2 log x, as           *)
(*   2 log x >= 2 log 2 >= 1 (LOG_2_LOWER).                                  *)
(* - n <= J + 1 <= 4 log x, as J log q <= log x and log q >= 1/2.            *)
(* ------------------------------------------------------------------------- *)

let HASSE_SUM_BOUND = prove
 (`!q x J C M L f u n.
      2 <= q /\ &2 <= x /\ &(q EXP J) <= x /\ &1 <= M /\ n <= J + 1 /\
      (!j. 1 <= j /\ j <= n
           ==> abs(f j - u j * L) <= C * sqrt x * log(M * &(q EXP j) * x))
      ==> abs(sum(1..n) f - sum(1..n) u * L)
          <= (&8 * abs C * (log M + log(&q) + &1)) * sqrt x * log x pow 2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&2 <= &q /\ &0 < &q /\ &0 < x /\ &0 < M` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LE; REAL_OF_NUM_LT] THEN
    REPEAT CONJ_TAC THENL
     [ASM_ARITH_TAC; ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPEC `x:real` HASSE_SQRT_LOG) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&1 / &2 <= log(&q) /\ &0 <= log M` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LOG_POS] THEN
    MP_TAC(SPECL [`&2`; `&q`] LOG_MONO_LE_IMP) THEN
    MP_TAC LOG_2_LOWER THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&J * log(&q) <= log x` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `log(&(q EXP J))` THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[GSYM REAL_OF_NUM_POW; LOG_POW; REAL_LE_REFL];
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN
      ASM_REWRITE_TAC[REAL_OF_NUM_LT; EXP_LT_0] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. 1 <= j /\ j <= n
        ==> abs(f j - u j * L)
            <= abs C * sqrt x * (log M + log(&q) + &2 * log x)`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `b <= d ==> a <= b ==> a <= d`) THEN
    SUBGOAL_THEN `&1 <= &(q EXP j) /\ &(q EXP j) <= &q * x`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[REAL_OF_NUM_LE; ARITH_RULE `1 <= k <=> ~(k = 0)`;
                    EXP_EQ_0] THEN
        ASM_ARITH_TAC;
        TRANS_TAC REAL_LE_TRANS `&q * &(q EXP J)` THEN
        ASM_SIMP_TAC[REAL_LE_LMUL; REAL_LT_IMP_LE] THEN
        REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_LE; GSYM(CONJUNCT2 EXP)] THEN
        ASM_SIMP_TAC[LE_EXP; ARITH_RULE `2 <= q ==> ~(q = 0)`] THEN
        ASM_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `&1 <= M * &(q EXP j) * x` ASSUME_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [REAL_ARITH `&1 = &1 * &1 * &1`] THEN
      REPEAT(MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC) THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `&0 <= log(M * &(q EXP j) * x) /\
      log(M * &(q EXP j) * x) <= log M + log(&q) + &2 * log x`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC LOG_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      TRANS_TAC REAL_LE_TRANS `log(M * (&q * x) * x)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC LOG_MONO_LE_IMP THEN
        CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN
        CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
        ASM_SIMP_TAC[LOG_MUL; REAL_LT_MUL] THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS
     `abs C * sqrt x * log(M * &(q EXP j) * x)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN
      CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`1..n`; `\j. (f:num->real) j - u j * L`;
    `abs C * sqrt x * (log M + log(&q) + &2 * log x)`] SUM_ABS_BOUND) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; CARD_NUMSEG_1; SUM_SUB_NUMSEG;
                  SUM_RMUL; ETA_AX] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= d ==> a <= b ==> a <= d`) THEN
  SUBGOAL_THEN `&n <= &4 * log x` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `&J + &1` THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_LE];
      MP_TAC(SPECL [`&J`; `&1 / &2`; `log(&q)`] REAL_LE_LMUL) THEN
      ASM_REWRITE_TAC[REAL_POS] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `log M + log(&q) + &2 * log x
    <= (log M + log(&q) + &1) * &2 * log x`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`log M + log(&q)`; `&2 * log x - &1`] REAL_LE_MUL) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `(&4 * log x) *
    (abs C * sqrt x * ((log M + log(&q) + &1) * &2 * log x))` THEN
  CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_POS] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* HASSE_COUNT_SUM: from the counts of the split primes to the count of      *)
(* the primes p, not dividing a, with q dividing the order of a modulo p;    *)
(* general in the prime q, the integer a, the coefficients s(j), t(j) of     *)
(* Li(x) in the counts and their limit c. Let                                *)
(*   S_j = {p <= x | p == 1 (mod q^j), a^((p-1)/q^j) == 1 (mod p)},          *)
(*   T_j = {p <= x | p == 1 (mod q^j), a^((p-1)/q^(j-1)) == 1 (mod p)}       *)
(* for j >= 1. If | |S_j| - s(j) Li(x) | <= C sqrt(x) log(M1 q^j x) and      *)
(* | |T_j| - t(j) Li(x) | <= C sqrt(x) log(M2 q^j x) for all j >= 1 and      *)
(* x >= 2, with constants M1, M2 >= 1, and if                                *)
(*   | t(1) + ... + t(J+1) - s(1) - ... - s(J) - c | <= K / q^(2J)           *)
(* for all J, then the number of the primes p <= x that do not divide a      *)
(* and for which q divides the order of a is c Li(x) up to a constant        *)
(* times sqrt(x) log(x)^2.                                                   *)
(* - For x >= 2 take J with q^J <= x < q^(J+1) (HASSE_CUT). The number is    *)
(*   |T_1| + ... + |T_(J+1)| - |S_1| - ... - |S_J|                           *)
(*   (HASSE_ORDER_DECOMPOSITION, with the first sum from 0 to J shifted:     *)
(*   SUM_OFFSET).                                                            *)
(* - The two sums of errors are bounded by HASSE_SUM_BOUND.                  *)
(* - The coefficient of Li(x) differs from c by at most K / q^(2J), and      *)
(*   Li(x) <= 4 x / log x <= 8 x (ARTIN_LI_LE), x <= q q^J <= q q^(2J); so   *)
(*   this part is at most 8 |K| q <= 32 |K| q sqrt(x) log(x)^2.              *)
(* ------------------------------------------------------------------------- *)

let HASSE_COUNT_SUM = prove
 (`!q (a:int) s t c.
      prime q /\
      (?C M1 M2.
         &1 <= M1 /\ &1 <= M2 /\
         !j x. ~(j = 0) /\ &2 <= x
               ==> abs(&(CARD {p | prime p /\ &p <= x /\
                                   (p == 1) (mod (q EXP j)) /\
                                   (a pow ((p - 1) DIV (q EXP j)) == &1)
                                   (mod &p)}) -
                       s j * real_integral (real_interval[&2,x])
                                           (\u. inv(log u)))
                   <= C * sqrt x * log(M1 * &(q EXP j) * x) /\
                   abs(&(CARD {p | prime p /\ &p <= x /\
                                   (p == 1) (mod (q EXP j)) /\
                                   (a pow ((p - 1) DIV (q EXP (j - 1))) == &1)
                                   (mod &p)}) -
                       t j * real_integral (real_interval[&2,x])
                                           (\u. inv(log u)))
                   <= C * sqrt x * log(M2 * &(q EXP j) * x)) /\
      (?K. !J. abs(sum(1..J+1) t - sum(1..J) s - c) <= K / &(q EXP (2 * J)))
      ==> ?C. !x. &2 <= x
                  ==> abs(&(CARD {p | prime p /\ &p <= x /\ ~(&p divides a) /\
                                      !n. (a pow n == &1) (mod &p)
                                          ==> q divides n}) -
                          c * real_integral (real_interval[&2,x])
                                            (\u. inv(log u)))
                      <= C * sqrt x * log x pow 2`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `M1:real`
     (X_CHOOSE_THEN `M2:real` STRIP_ASSUME_TAC)))
   (X_CHOOSE_TAC `K:real`))) THEN
  EXISTS_TAC
   `&8 * abs C * (log M2 + log(&q) + &1) +
    &8 * abs C * (log M1 + log(&q) + &1) + &32 * abs K * &q` THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  MP_TAC(SPECL [`q:num`; `x:real`] HASSE_CUT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `J:num` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(ASSUME_TAC o SPEC `J:num`) THEN
  FIRST_X_ASSUM(MP_TAC o GEN `j:num` o SPECL [`j:num`; `x:real`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `&(CARD {p | prime p /\ &p <= x /\ ~(&p divides a) /\
                 !n. ((a:int) pow n == &1) (mod &p) ==> q divides n}) =
    sum(1..J+1)
       (\j. &(CARD {p | prime p /\ &p <= x /\ (p == 1) (mod (q EXP j)) /\
                        ((a:int) pow ((p - 1) DIV (q EXP (j - 1))) == &1)
                        (mod &p)})) -
    sum(1..J)
       (\j. &(CARD {p | prime p /\ &p <= x /\ (p == 1) (mod (q EXP j)) /\
                        ((a:int) pow ((p - 1) DIV (q EXP j)) == &1)
                        (mod &p)}))`
  SUBST1_TAC THENL
   [MP_TAC(SPECL [`q:num`; `a:int`; `x:real`; `J:num`]
      HASSE_ORDER_DECOMPOSITION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o AP_TERM `real_of_num`) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_ADD; REAL_OF_NUM_SUM_NUMSEG] THEN
    MP_TAC(ISPECL
     [`1`;
      `\j. &(CARD {p | prime p /\ &p <= x /\ (p == 1) (mod (q EXP j)) /\
                       ((a:int) pow ((p - 1) DIV (q EXP (j - 1))) == &1)
                       (mod &p)})`;
      `0`; `J:num`] SUM_OFFSET) THEN
    REWRITE_TAC[ADD_CLAUSES; ADD_SUB] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[REAL_ARITH `a = c - b <=> a + b = c`];
    ALL_TAC] THEN
  ABBREV_TAC `L = real_integral (real_interval[&2,x]) (\u. inv(log u))` THEN
  ABBREV_TAC
   `cS (j:num) =
    &(CARD {p | prime p /\ &p <= x /\ (p == 1) (mod (q EXP j)) /\
                ((a:int) pow ((p - 1) DIV (q EXP j)) == &1) (mod &p)})` THEN
  ABBREV_TAC
   `cT (j:num) =
    &(CARD {p | prime p /\ &p <= x /\ (p == 1) (mod (q EXP j)) /\
                ((a:int) pow ((p - 1) DIV (q EXP (j - 1))) == &1)
                (mod &p)})` THEN
  REWRITE_TAC[ETA_AX] THEN
  SUBGOAL_THEN
   `(!j. 1 <= j /\ j <= J
         ==> abs(cS j - s j * L) <= C * sqrt x * log(M1 * &(q EXP j) * x)) /\
    (!j. 1 <= j /\ j <= J + 1
         ==> abs(cT j - t j * L) <= C * sqrt x * log(M2 * &(q EXP j) * x))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ARITH_RULE `1 <= j ==> ~(j = 0)`]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`q:num`; `x:real`; `J:num`; `C:real`; `M2:real`; `L:real`;
    `cT:num->real`; `t:num->real`; `J + 1`] HASSE_SUM_BOUND) THEN
  MP_TAC(ISPECL
   [`q:num`; `x:real`; `J:num`; `C:real`; `M1:real`; `L:real`;
    `cS:num->real`; `s:num->real`; `J:num`] HASSE_SUM_BOUND) THEN
  ASM_REWRITE_TAC[LE_REFL; ARITH_RULE `J <= J + 1`] THEN
  SUBGOAL_THEN
   `abs((sum(1..J+1) t - sum(1..J) s - c) * L)
    <= (&32 * abs K * &q) * sqrt x * log x pow 2`
  MP_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  MP_TAC(SPEC `x:real` ARTIN_LI_LE) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&2 <= &q /\ &0 < x` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `x:real` HASSE_SQRT_LOG) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `L <= &8 * x` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `&4 * x / log x` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_ARITH `&4 * y <= &8 * x <=> y <= &2 * x`] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&1 / &2 <= l ==> &0 < l`] THEN
    MP_TAC(SPECL [`x:real`; `&1`; `&2 * log x`] REAL_LE_LMUL) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < &(q EXP (2 * J)) /\ x <= &q * &(q EXP (2 * J))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT; EXP_LT_0] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `&(q EXP (J + 1))` THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_LE; GSYM(CONJUNCT2 EXP)] THEN
    ASM_SIMP_TAC[LE_EXP; ARITH_RULE `2 <= q ==> ~(q = 0)`] THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_MUL] THEN
  TRANS_TAC REAL_LE_TRANS
   `abs K / &(q EXP (2 * J)) * &8 * &q * &(q EXP (2 * J))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_ABS_POS] THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `K / &(q EXP (2 * J))` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_FIELD
   `&0 < d ==> k / d * &8 * q * d = (&32 * k * q) * &1 / &4`] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* HASSE_SPLIT_BASE_POW: the base a^q. For j >= 1 and p == 1 (mod q^j):      *)
(* (a^q)^((p - 1)/q^j) = a^((p - 1)/q^(j-1)), as q^j divides p - 1           *)
(* (CONG_1_DIVIDES).                                                         *)
(* ------------------------------------------------------------------------- *)

let HASSE_SPLIT_BASE_POW = prove
 (`!q j (a:int) p.
      ~(q = 0) /\ ~(j = 0) /\ (p == 1) (mod (q EXP j))
      ==> (a pow q) pow ((p - 1) DIV (q EXP j)) =
          a pow ((p - 1) DIV (q EXP (j - 1)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[INT_POW_POW] THEN AP_TERM_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CONG_1_DIVIDES) THEN
  REWRITE_TAC[divides] THEN DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST1_TAC) THEN
  UNDISCH_TAC `~(j = 0)` THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `i:num` SUBST1_TAC)
   (SPEC `j:num` num_CASES) THEN
  REWRITE_TAC[NOT_SUC; SUC_SUB1; EXP] THEN
  ASM_SIMP_TAC[DIV_MULT; MULT_EQ_0; EXP_EQ_0] THEN
  SUBGOAL_THEN `(q * q EXP i) * m = q EXP i * (q * m)` SUBST1_TAC THENL
   [REWRITE_TAC[MULT_AC]; ALL_TAC] THEN
  ASM_SIMP_TAC[DIV_MULT; EXP_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* HASSE_DENSITY_LIMIT: from a count with the error term to the density,     *)
(* for any set of primes {p | P p}. If the number N(x) of the primes         *)
(* p <= x in the set is c Li(x) up to C sqrt(x) log(x)^2, then N(n) / pi(n)  *)
(* tends to c: ARTIN_DENSITY_LIMIT_GENERAL for the error term                *)
(* E(x) = C sqrt(x) log(x)^2, where E(n) log(n) / n tends to 0, as           *)
(* |E(n)| log(n) / n = |C| log(n)^3 / sqrt(n) <= 4096 |C| / log n by         *)
(* log(n)^4 <= 8^4 sqrt(n) (LOG_POW_LE_SQRT).                                *)
(* ------------------------------------------------------------------------- *)

let HASSE_DENSITY_LIMIT = prove
 (`!P c. (?C. !x. &2 <= x
                  ==> abs(&(CARD {p | prime p /\ &p <= x /\ P p}) -
                          c * real_integral (real_interval[&2,x])
                                            (\u. inv(log u)))
                      <= C * sqrt x * log x pow 2)
         ==> ((\N. &(CARD {p | prime p /\ p <= N /\ P p}) /
                   &(CARD {p | prime p /\ p <= N})) ---> c) sequentially`,
  REPEAT GEN_TAC THEN DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN
  MP_TAC(ISPECL
   [`P:num->bool`; `c:real`; `\x. C * sqrt x * log x pow 2`]
   ARTIN_DENSITY_LIMIT_GENERAL) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:real` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN
  EXISTS_TAC `\n. (&4096 * abs C) * inv(log(&n))` THEN CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC REALLIM_NULL_LMUL THEN REWRITE_TAC[REALLIM_1_OVER_LOG]] THEN
  REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `2` THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&2 <= &n` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < log(&n) /\ &0 < sqrt(&n) /\ sqrt(&n) pow 2 = &n /\
    log(&n) pow 4 <= &4096 * sqrt(&n)`
  MP_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LOG_POS_LT THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC;
      MP_TAC(SPECL [`4`; `&n`] LOG_POW_LE_SQRT) THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MAP_EVERY ABBREV_TAC [`s = sqrt(&n)`; `l = log(&n)`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(C * s * l pow 2) * l / &n = C * l pow 4 / (s * l) /\
    (&4096 * abs C) * inv l = abs C * (&4096 * s) / (s * l)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [UNDISCH_THEN `s pow 2 = &n` (SUBST1_TAC o SYM) THEN
    MAP_EVERY UNDISCH_TAC [`&0 < s`; `&0 < l`] THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  REWRITE_TAC[REAL_ABS_POS] THEN
  ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ABS_MUL; REAL_ABS_POW; REAL_LE_DIV2_EQ;
               REAL_LT_MUL; REAL_ARITH `&0 < x ==> abs x = x`]);;

(* ------------------------------------------------------------------------- *)
(* The odd primes q.                                                         *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* HASSE_SPLIT_COUNT_ODD: the counts for the index q^j, q an odd prime,      *)
(* j >= 1, and a not a q-th power, with one constant for all q, j, a, x.     *)
(* - The primes p <= x with p == 1 (mod q^j), a^((p-1)/q^j) == 1 (mod p)     *)
(*   are Li(x) / (q^j phi(q^j)) up to C sqrt(x) log(|a| q^j x):              *)
(*   KUMMER_SPLIT_COUNT_FIELD for the field of                               *)
(*   KUMMER_COMPLEX_FIELD_EXISTS with k = q^j and the base a, which is       *)
(*   not 0 (KUMMER_NOT_POWER_NONZERO); its degree is q^j phi(q^j)            *)
(*   (KUMMER_ODD_PRIME_POWER_DEGREE).                                        *)
(* - Those with p == 1 (mod q^j), a^((p-1)/q^(j-1)) == 1 (mod p) are         *)
(*   q Li(x) / (q^j phi(q^j)) up to C sqrt(x) log(|a|^q q^j x): the same     *)
(*   for the base a^q, which is not 0; the degree n has                      *)
(*   n q = q^j phi(q^j) (KUMMER_ODD_PRIME_POWER_DEGREE_POW), and the         *)
(*   second congruence is that of the base a^q (HASSE_SPLIT_BASE_POW).       *)
(* ------------------------------------------------------------------------- *)

let HASSE_SPLIT_COUNT_ODD = prove
 (`?C. !q j (a:int) x.
         prime q /\ ODD q /\ ~(?n. a = n pow q) /\ ~(j = 0) /\ &2 <= x
         ==> abs(&(CARD {p | prime p /\ &p <= x /\ (p == 1) (mod (q EXP j)) /\
                             (a pow ((p - 1) DIV (q EXP j)) == &1) (mod &p)}) -
                 real_integral (real_interval[&2,x]) (\u. inv(log u)) /
                 &(q EXP j * phi(q EXP j)))
             <= C * sqrt x * log(abs(real_of_int a) * &(q EXP j) * x) /\
             abs(&(CARD {p | prime p /\ &p <= x /\ (p == 1) (mod (q EXP j)) /\
                             (a pow ((p - 1) DIV (q EXP (j - 1))) == &1)
                             (mod &p)}) -
                 &q * real_integral (real_interval[&2,x]) (\u. inv(log u)) /
                 &(q EXP j * phi(q EXP j)))
             <= C * sqrt x *
                log(abs(real_of_int a) pow q * &(q EXP j) * x)`,
  X_CHOOSE_TAC `C:real`
   (INST_TYPE [`:complex`,`:A`] KUMMER_SPLIT_COUNT_FIELD) THEN
  EXISTS_TAC `C:real` THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0) /\ ~(q EXP j = 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[EXP_EQ_0; PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `~(a:int = &0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[KUMMER_NOT_POWER_NONZERO]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`q EXP j`; `a:int`] KUMMER_COMPLEX_FIELD_EXISTS) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`K:complex ring`; `z:complex`; `t:complex`] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`K:complex ring`; `z:complex`; `t:complex`; `q EXP j`; `a:int`;
      `x:real`]) THEN
    MP_TAC(ISPECL
     [`K:complex ring`; `z:complex`; `t:complex`; `q:num`; `j:num`; `a:int`]
     KUMMER_ODD_PRIME_POWER_DEGREE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((a:int) pow q = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_POW_EQ_0]; ALL_TAC] THEN
  MP_TAC(SPECL [`q EXP j`; `(a:int) pow q`] KUMMER_COMPLEX_FIELD_EXISTS) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`K:complex ring`; `z:complex`; `t:complex`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`K:complex ring`; `z:complex`; `t:complex`; `q EXP j`; `(a:int) pow q`;
    `x:real`]) THEN
  MP_TAC(ISPECL
   [`K:complex ring`; `z:complex`; `t:complex`; `q:num`; `j:num`; `a:int`]
   KUMMER_ODD_PRIME_POWER_DEGREE_POW) THEN
  ASM_REWRITE_TAC[int_pow_th; REAL_ABS_POW] THEN DISCH_TAC THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  BINOP_TAC THENL
   [AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `p:num` THEN
    ASM_CASES_TAC `(p == 1) (mod (q EXP j))` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[HASSE_SPLIT_BASE_POW];
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; real_div; REAL_INV_MUL] THEN
    MATCH_MP_TAC(REAL_FIELD
     `~(q = &0) ==> l * i = q * l * i * inv q`) THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* HASSE_COEFFICIENTS_ODD: the coefficients of Li(x) for q odd, with the     *)
(* sums cut at J: the sum of the q / (q^j phi(q^j)) over 1 <= j <= J + 1     *)
(* less the sum of the 1 / (q^j phi(q^j)) over 1 <= j <= J is                *)
(* q / (q^2 - 1) + 1 / ((q^2 - 1) q^(2J)). By induction on J, with           *)
(* q^(i+1) phi(q^(i+1)) = (q - 1) q q^(2i) (PHI_PRIMEPOW_ALT).               *)
(* ------------------------------------------------------------------------- *)

let HASSE_COEFFICIENTS_ODD = prove
 (`!q J. prime q
         ==> sum(1..J+1) (\j. &q / &(q EXP j * phi(q EXP j))) -
             sum(1..J) (\j. inv(&(q EXP j * phi(q EXP j)))) =
             &q / (&q pow 2 - &1) +
             inv((&q pow 2 - &1) * &(q EXP (2 * J)))`,
  GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(&q = &0) /\ ~(&q = &1) /\ ~(&q = -- &1)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. &(q EXP (SUC i) * phi(q EXP (SUC i))) =
        (&q - &1) * &q * &q pow (2 * i)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    ASM_SIMP_TAC[PHI_PRIMEPOW_ALT; NOT_SUC; SUC_SUB1; GSYM REAL_OF_NUM_MUL;
                 GSYM REAL_OF_NUM_POW; GSYM REAL_OF_NUM_SUB; PRIME_IMP_NZ;
                 LE_1] THEN
    REWRITE_TAC[real_pow; MULT_2; REAL_POW_ADD] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[ADD_CLAUSES; MULT_CLAUSES; EXP; SUM_SING_NUMSEG;
                SUM_CLAUSES_NUMSEG; ARITH_EQ; REAL_MUL_RID] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN
    REWRITE_TAC[GSYM ONE; MULT_CLAUSES; real_pow; REAL_MUL_RID] THEN
    DISCH_THEN SUBST1_TAC THEN
    MAP_EVERY UNDISCH_TAC
     [`~(&q = &0)`; `~(&q = &1)`; `~(&q = -- &1)`] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  REWRITE_TAC[ARITH_RULE `SUC J + 1 = SUC(J + 1)`; SUM_CLAUSES_NUMSEG;
              ARITH_RULE `1 <= SUC n`] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC
   [REAL_ARITH `(a + t) - (b + s) = (a - b) + t - s`; th]) THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_POW; REAL_POW_ADD; ARITH_RULE
   `2 * (J + 1) = 2 * J + 2 /\ 2 * SUC J = 2 * J + 2`] THEN
  SUBGOAL_THEN `~(&q pow (2 * J) = &0)` MP_TAC THENL
   [ASM_REWRITE_TAC[REAL_POW_EQ_0]; ALL_TAC] THEN
  SPEC_TAC(`&q pow (2 * J)`,`y:real`) THEN
  MAP_EVERY UNDISCH_TAC
   [`~(&q = &0)`; `~(&q = &1)`; `~(&q = -- &1)`] THEN
  CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* HASSE_ORDER_DIVISIBLE: for an odd prime q and an integer a that is not    *)
(* a q-th power the primes p <= x, not dividing a, with q dividing the       *)
(* order of a modulo p are (q / (q^2 - 1)) Li(x) up to C sqrt(x) log(x)^2.   *)
(* HASSE_COUNT_SUM with the counts HASSE_SPLIT_COUNT_ODD (M1 = |a|,          *)
(* M2 = |a|^q, both >= 1 as a is not 0: KUMMER_NOT_POWER_NONZERO) and the    *)
(* coefficients HASSE_COEFFICIENTS_ODD (K = 1 / (q^2 - 1)).                  *)
(* ------------------------------------------------------------------------- *)

let HASSE_ORDER_DIVISIBLE = prove
 (`!q (a:int).
      prime q /\ ODD q /\ ~(?n. a = n pow q)
      ==> ?C. !x. &2 <= x
                  ==> abs(&(CARD {p | prime p /\ &p <= x /\ ~(&p divides a) /\
                                      !n. (a pow n == &1) (mod &p)
                                          ==> q divides n}) -
                          &q / (&q pow 2 - &1) *
                          real_integral (real_interval[&2,x])
                                        (\u. inv(log u)))
                      <= C * sqrt x * log x pow 2`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HASSE_COUNT_SUM THEN
  MAP_EVERY EXISTS_TAC
   [`\j. inv(&(q EXP j * phi(q EXP j)))`;
    `\j. &q / &(q EXP j * phi(q EXP j))`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_CHOOSE_TAC `C:real` HASSE_SPLIT_COUNT_ODD THEN
    MAP_EVERY EXISTS_TAC
     [`C:real`; `abs(real_of_int a)`; `abs(real_of_int a) pow q`] THEN
    MATCH_MP_TAC(TAUT `a /\ (a ==> b) /\ c ==> a /\ b /\ c`) THEN
    SIMP_TAC[REAL_POW_LE_1] THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM int_of_num_th; GSYM int_abs_th; GSYM int_le] THEN
      MATCH_MP_TAC(INT_ARITH `~(a:int = &0) ==> &1 <= abs a`) THEN
      ASM_MESON_TAC[KUMMER_NOT_POWER_NONZERO; PRIME_IMP_NZ];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL
       [`q:num`; `j:num`; `a:int`; `x:real`]) THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[REAL_ARITH `inv d * l = l / d`;
                  REAL_ARITH `q / d * l = q * l / d`] THEN
      SIMP_TAC[]];
    EXISTS_TAC `inv(&q pow 2 - &1)` THEN X_GEN_TAC `J:num` THEN
    ASM_SIMP_TAC[HASSE_COEFFICIENTS_ODD] THEN
    REWRITE_TAC[REAL_ARITH `(c + e) - c = e`; REAL_INV_MUL; real_div] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= y ==> abs y <= y`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN
    REWRITE_TAC[REAL_LE_INV_EQ; REAL_POS; REAL_SUB_LE] THEN
    MATCH_MP_TAC REAL_POW_LE_1 THEN
    ASM_SIMP_TAC[REAL_OF_NUM_LE; PRIME_IMP_NZ; LE_1]]);;

(* ------------------------------------------------------------------------- *)
(* HASSE_DENSITY_ODD: the density q / (q^2 - 1), from HASSE_ORDER_DIVISIBLE  *)
(* by HASSE_DENSITY_LIMIT.                                                   *)
(* ------------------------------------------------------------------------- *)

let HASSE_DENSITY_ODD = prove
 (`!q (a:int).
      prime q /\ ODD q /\ ~(?n. a = n pow q)
      ==> ((\N. &(CARD {p | prime p /\ p <= N /\ ~(&p divides a) /\
                            !n. (a pow n == &1) (mod &p) ==> q divides n}) /
                &(CARD {p | prime p /\ p <= N})) ---> &q / (&q pow 2 - &1))
          sequentially`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\p. ~(&p divides (a:int)) /\
         !n. (a pow n == &1) (mod &p) ==> q divides n`;
    `&q / (&q pow 2 - &1)`] HASSE_DENSITY_LIMIT) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC HASSE_ORDER_DIVISIBLE THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The prime 2.                                                              *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* HASSE_SPLIT_COUNT_TWO: the counts for the index 2^j, j >= 1, and the      *)
(* bases 2 and 4, with one constant for all j and x.                         *)
(* - The primes p <= x with p == 1 (mod 2^j), 2^((p-1)/2^j) == 1 (mod p)     *)
(*   are Li(x) / n up to C sqrt(x) log(2 2^j x), with n = 2, 8, 2^(2j-2)     *)
(*   for j = 1, j = 2, j >= 3: KUMMER_SPLIT_COUNT_FIELD for the field of     *)
(*   KUMMER_COMPLEX_FIELD_EXISTS with k = 2^j and the base 2, whose          *)
(*   degree is n (KUMMER_2_POWER_DEGREE).                                    *)
(* - Those with p == 1 (mod 2^j), 2^((p-1)/2^(j-1)) == 1 (mod p) are         *)
(*   Li(x) / n up to C sqrt(x) log(4 2^j x), with n = 1, 4, 2^(2j-3): the    *)
(*   same for the base 4 = 2^2 (KUMMER_4_POWER_DEGREE), whose second         *)
(*   congruence is this one (HASSE_SPLIT_BASE_POW).                          *)
(* ------------------------------------------------------------------------- *)

let HASSE_SPLIT_COUNT_TWO = prove
 (`?C. !j x.
         ~(j = 0) /\ &2 <= x
         ==> abs(&(CARD {p | prime p /\ &p <= x /\ (p == 1) (mod (2 EXP j)) /\
                             ((&2:int) pow ((p - 1) DIV (2 EXP j)) == &1)
                             (mod &p)}) -
                 real_integral (real_interval[&2,x]) (\u. inv(log u)) /
                 &(if j = 1 then 2 else if j = 2 then 8
                   else 2 EXP (2 * j - 2)))
             <= C * sqrt x * log(&2 * &(2 EXP j) * x) /\
             abs(&(CARD {p | prime p /\ &p <= x /\ (p == 1) (mod (2 EXP j)) /\
                             ((&2:int) pow ((p - 1) DIV (2 EXP (j - 1))) == &1)
                             (mod &p)}) -
                 real_integral (real_interval[&2,x]) (\u. inv(log u)) /
                 &(if j = 1 then 1 else if j = 2 then 4
                   else 2 EXP (2 * j - 3)))
             <= C * sqrt x * log(&4 * &(2 EXP j) * x)`,
  X_CHOOSE_TAC `C:real`
   (INST_TYPE [`:complex`,`:A`] KUMMER_SPLIT_COUNT_FIELD) THEN
  EXISTS_TAC `C:real` THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(2 EXP j = 0)` ASSUME_TAC THENL
   [REWRITE_TAC[EXP_EQ_0; ARITH_EQ]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`2 EXP j`; `&2:int`] KUMMER_COMPLEX_FIELD_EXISTS) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM; INT_OF_NUM_EQ; ARITH_EQ] THEN
    MAP_EVERY X_GEN_TAC [`K:complex ring`; `z:complex`; `t:complex`] THEN
    REWRITE_TAC[RING_OF_INT_OF_NUM] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`K:complex ring`; `z:complex`; `t:complex`; `2 EXP j`; `&2:int`;
      `x:real`]) THEN
    MP_TAC(ISPECL [`K:complex ring`; `z:complex`; `t:complex`; `j:num`]
      KUMMER_2_POWER_DEGREE) THEN
    ASM_REWRITE_TAC[RING_OF_INT_OF_NUM; INT_OF_NUM_EQ; ARITH_EQ;
                    int_of_num_th; REAL_ABS_NUM] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`2 EXP j`; `&4:int`] KUMMER_COMPLEX_FIELD_EXISTS) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM; INT_OF_NUM_EQ; ARITH_EQ] THEN
  MAP_EVERY X_GEN_TAC [`K:complex ring`; `z:complex`; `t:complex`] THEN
  REWRITE_TAC[RING_OF_INT_OF_NUM] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`K:complex ring`; `z:complex`; `t:complex`; `2 EXP j`; `&4:int`;
    `x:real`]) THEN
  MP_TAC(ISPECL [`K:complex ring`; `z:complex`; `t:complex`; `j:num`]
    KUMMER_4_POWER_DEGREE) THEN
  ASM_REWRITE_TAC[RING_OF_INT_OF_NUM; INT_OF_NUM_EQ; ARITH_EQ;
                  int_of_num_th; REAL_ABS_NUM] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `p:num` THEN
  ASM_CASES_TAC `(p == 1) (mod (2 EXP j))` THEN ASM_REWRITE_TAC[] THEN
  SUBST1_TAC(SYM(INT_REDUCE_CONV `(&2:int) pow 2`)) THEN
  ASM_SIMP_TAC[HASSE_SPLIT_BASE_POW; ARITH_EQ]);;

(* ------------------------------------------------------------------------- *)
(* HASSE_COEFFICIENTS_TWO: the coefficients of Li(x) for the bases 2 and     *)
(* 4, with the sums cut at J: the sum of the 1 / n over 1 <= j <= J + 1      *)
(* with n = 1, 4, 2^(2j-3) less the sum of the 1 / n over 1 <= j <= J with   *)
(* n = 2, 8, 2^(2j-2) is within 1 / 2^(2J) of 17/24. It is 1 for J = 0,      *)
(* 3/4 for J = 1, and 17/24 + (2/3) / 4^J for J >= 2, by induction: the      *)
(* step adds 1 / (2 4^J) - 1 / 4^J.                                          *)
(* ------------------------------------------------------------------------- *)

let HASSE_COEFFICIENTS_TWO = prove
 (`!J. abs(sum(1..J+1)
              (\j. inv(&(if j = 1 then 1 else if j = 2 then 4
                         else 2 EXP (2 * j - 3)))) -
           sum(1..J)
              (\j. inv(&(if j = 1 then 2 else if j = 2 then 8
                         else 2 EXP (2 * j - 2)))) -
           &17 / &24)
       <= &1 / &(2 EXP (2 * J))`,
  SUBGOAL_THEN
   `!J. 2 <= J
        ==> sum(1..J+1)
               (\j. inv(&(if j = 1 then 1 else if j = 2 then 4
                          else 2 EXP (2 * j - 3)))) -
            sum(1..J)
               (\j. inv(&(if j = 1 then 2 else if j = 2 then 8
                          else 2 EXP (2 * j - 2)))) =
            &17 / &24 + &2 / &3 / &4 pow J`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[ARITH] THEN DISCH_TAC THEN
    ASM_CASES_TAC `J = 1` THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
      CONV_TAC(ONCE_DEPTH_CONV EXPAND_SUM_CONV) THEN
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV;
      ALL_TAC] THEN
    SUBGOAL_THEN `2 <= J` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ARITH_RULE `SUC J + 1 = SUC(J + 1)`; SUM_CLAUSES_NUMSEG;
                ARITH_RULE `1 <= SUC n`] THEN
    ASM_SIMP_TAC[ARITH_RULE
     `2 <= J ==> ~(SUC(J + 1) = 1) /\ ~(SUC(J + 1) = 2) /\
                 ~(SUC J = 1) /\ ~(SUC J = 2)`] THEN
    REWRITE_TAC[ARITH_RULE
     `2 * SUC(J + 1) - 3 = SUC(2 * J) /\ 2 * SUC J - 2 = 2 * J`] THEN
    DISCH_THEN(fun th -> REWRITE_TAC
     [REAL_ARITH `(a + t) - (b + s) = (a - b) + t - s`; th]) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_POW; real_pow; GSYM REAL_POW_POW] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    SUBGOAL_THEN `~(&4 pow J = &0)` MP_TAC THENL
     [REWRITE_TAC[REAL_POW_EQ_0] THEN CONV_TAC REAL_RAT_REDUCE_CONV;
      ALL_TAC] THEN
    SPEC_TAC(`&4 pow J`,`y:real`) THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  GEN_TAC THEN ASM_CASES_TAC `2 <= J` THENL
   [ASM_SIMP_TAC[] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_POW; GSYM REAL_POW_POW] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[real_div] THEN
    SUBGOAL_THEN `&0 < inv(&4 pow J)` MP_TAC THENL
     [REWRITE_TAC[REAL_LT_INV_EQ] THEN MATCH_MP_TAC REAL_POW_LT THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    SPEC_TAC(`inv(&4 pow J)`,`y:real`) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `J = 0 \/ J = 1` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_SUM_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* HASSE_TWO_POWER_PLUS_ONE: the primes p <= x that divide some 2^n + 1      *)
(* are (17/24) Li(x) up to C sqrt(x) log(x)^2. They are 2 and the primes     *)
(* p, not dividing 2, with 2 dividing the order of 2 modulo p                *)
(* (HASSE_TWO_POWER_PLUS_ONE_ORDER), and 2 is not among the latter; these    *)
(* are counted by HASSE_COUNT_SUM with the counts HASSE_SPLIT_COUNT_TWO      *)
(* (M1 = 2, M2 = 4) and the coefficients HASSE_COEFFICIENTS_TWO (K = 1),     *)
(* and 1 <= 4 sqrt(x) log(x)^2 (HASSE_SQRT_LOG).                             *)
(* ------------------------------------------------------------------------- *)

let HASSE_TWO_POWER_PLUS_ONE = prove
 (`?C. !x. &2 <= x
           ==> abs(&(CARD {p | prime p /\ &p <= x /\
                               ?n. p divides 2 EXP n + 1}) -
                   &17 / &24 *
                   real_integral (real_interval[&2,x]) (\u. inv(log u)))
               <= C * sqrt x * log x pow 2`,
  MP_TAC(ISPECL
   [`2`; `&2:int`;
    `\j. inv(&(if j = 1 then 2 else if j = 2 then 8
               else 2 EXP (2 * j - 2)))`;
    `\j. inv(&(if j = 1 then 1 else if j = 2 then 4
               else 2 EXP (2 * j - 3)))`;
    `&17 / &24`] HASSE_COUNT_SUM) THEN
  REWRITE_TAC[PRIME_2] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_CHOOSE_TAC `C:real` HASSE_SPLIT_COUNT_TWO THEN
      MAP_EVERY EXISTS_TAC [`C:real`; `&2`; `&4`] THEN
      CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`j:num`; `x:real`]) THEN
      ASM_REWRITE_TAC[REAL_ARITH `inv d * l = l / d`];
      EXISTS_TAC `&1` THEN REWRITE_TAC[HASSE_COEFFICIENTS_TWO]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN EXISTS_TAC `abs C + &4` THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:real`) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `{p | prime p /\ &p <= x /\ ?n. p divides 2 EXP n + 1} =
    2 INSERT {p | prime p /\ &p <= x /\ ~(&p divides (&2:int)) /\
                  !n. ((&2:int) pow n == &1) (mod &p) ==> 2 divides n}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM] THEN X_GEN_TAC `p:num` THEN
    ASM_CASES_TAC `p = 2` THENL
     [ASM_REWRITE_TAC[PRIME_2] THEN EXISTS_TAC `0` THEN
      REWRITE_TAC[EXP; ARITH; DIVIDES_REFL];
      ASM_CASES_TAC `prime p` THEN
      ASM_SIMP_TAC[HASSE_TWO_POWER_PLUS_ONE_ORDER]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE {p | prime p /\ &p <= x /\ ~(&p divides (&2:int)) /\
                !n. ((&2:int) pow n == &1) (mod &p) ==> 2 divides n}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{p | prime p /\ &p <= x}` THEN
    REWRITE_TAC[FINITE_PRIMES_LE_REAL] THEN SET_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CARD_CLAUSES; IN_ELIM_THM; INT_DIVIDES_REFL;
               GSYM REAL_OF_NUM_SUC] THEN
  MP_TAC(SPEC `x:real` HASSE_SQRT_LOG) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`C:real`; `abs C`; `sqrt x * log x pow 2`] REAL_LE_RMUL) THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* HASSE_DENSITY_TWO: the density 17/24, from HASSE_TWO_POWER_PLUS_ONE by    *)
(* HASSE_DENSITY_LIMIT.                                                      *)
(* ------------------------------------------------------------------------- *)

let HASSE_DENSITY_TWO = prove
 (`((\N. &(CARD {p | prime p /\ p <= N /\ ?n. p divides 2 EXP n + 1}) /
         &(CARD {p | prime p /\ p <= N})) ---> &17 / &24) sequentially`,
  MP_TAC(ISPECL [`\p. ?n. p divides 2 EXP n + 1`; `&17 / &24`]
    HASSE_DENSITY_LIMIT) THEN
  REWRITE_TAC[HASSE_TWO_POWER_PLUS_ONE]);;

prioritize_real();;
prioritize_num();;
