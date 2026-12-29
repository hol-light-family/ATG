(* ========================================================================= *)
(* Gaps between primes from the Riemann hypothesis: Cramer's theorem.        *)
(*                                                                           *)
(*   PRIME_GAP_VON_KOCH                                                      *)
(*     |- ?C. !x. &2 <= x                                                    *)
(*                ==> ?p. prime p /\ x < &p /\                               *)
(*                        &p <= x + C * sqrt x * log x pow 2                 *)
(*   CRAMER_PRIME_GAP                                                        *)
(*     |- ?C. !x. &2 <= x                                                    *)
(*                ==> ?p. prime p /\ x < &p /\ &p <= x + C * sqrt x * log x  *)
(*   CRAMER_CONSECUTIVE_PRIMES                                               *)
(*     |- ?C. !p q. prime p /\ prime q /\ p < q /\                           *)
(*                  (!r. prime r ==> ~(p < r /\ r < q))                      *)
(*                  ==> &q - &p <= C * sqrt(&p) * log(&p)                    *)
(*   PRIMES_BETWEEN_CUBES                                                    *)
(*     |- ?N. !n. N <= n ==> ?p. prime p /\ n EXP 3 < p /\ p < (n + 1) EXP 3 *)
(*   PRIME_POWER_SUM_INTERVAL                                                *)
(*     |- !a b. &1 <= a /\ a <= b                                            *)
(*              ==> sum {n | a < &n /\ &n <= b}                              *)
(*                      (\n. mangoldt n - (if prime n then log(&n) else &0)) *)
(*                  <= log b * (log b / log(&2)) * ((b - a) / sqrt a + &1)   *)
(*                                                                           *)
(* In the usual notation: for every real x >= 2 there is a prime p with      *)
(*   x < p <= x + C sqrt(x) log(x)^2,                                        *)
(* and, which is Cramer's theorem, there is one with                         *)
(*   x < p <= x + C sqrt(x) log(x);                                          *)
(* if p < q are consecutive primes, then q - p <= C sqrt(p) log(p); for all  *)
(* large n there is a prime between n^3 and (n + 1)^3; and the sum of        *)
(* Lambda(n) over the proper prime powers n in (a,b] is at most              *)
(*   log(b)^2 / log(2) * ((b - a) / sqrt(a) + 1)   for 1 <= a <= b.          *)
(* H. Cramer proved in 1920 that the Riemann hypothesis implies              *)
(* q - p = O(sqrt(p) log(p)) for consecutive primes ("Some theorems          *)
(* concerning prime numbers", Arkiv for Matematik, Astronomi och Fysik 15,   *)
(* no. 5); a textbook account is section 13.1, with its exercises, of        *)
(* H. L. Montgomery and R. C. Vaughan, Multiplicative Number Theory I. The   *)
(* gap with log(x)^2 is what von Koch's estimate for theta gives at once.    *)
(* That there is a prime between the cubes of consecutive numbers, from some *)
(* point on, was proved without a hypothesis by A. E. Ingham in 1937 ("On    *)
(* the difference between consecutive primes", Quarterly Journal of          *)
(* Mathematics 8, 255-266), from a density estimate for the zeros of zeta;   *)
(* here it follows from the gap with log(x)^2, with room to spare. (Between  *)
(* consecutive squares these gaps say nothing: (n + 1)^2 - n^2 is of the     *)
(* size of sqrt(x) at x = n^2.) The Riemann hypothesis is a theorem of this  *)
(* repository (RH_MAIN_RIEMANN_HYPOTHESIS, RH/riemann_hypothesis.ml), so     *)
(* everything is stated without a hypothesis. In the statements:             *)
(*                                                                           *)
(* - x, a, b are real numbers and & embeds the natural numbers in the reals; *)
(*   p, q, r, n are natural numbers. mangoldt n (Examples/mangoldt.ml of HOL *)
(*   Light) is log p if n is a power p^k, k >= 1, of a prime p, and 0        *)
(*   otherwise, so the term mangoldt n - (if prime n then log(&n) else &0)   *)
(*   is log p at the proper prime powers p^k, k >= 2, and 0 elsewhere.       *)
(* - The primes p < q of CRAMER_CONSECUTIVE_PRIMES are consecutive: no prime *)
(*   lies strictly between them. (HOL Light has no constant for the n-th     *)
(*   prime.)                                                                 *)
(* - log is the natural logarithm. Small x are no special case of the        *)
(*   statements: sqrt(x) log(x) >= sqrt(2) log(2) > 0.98 for x >= 2, and the *)
(*   constant C is as large as they need.                                    *)
(*                                                                           *)
(* The proofs, in the order of the file.                                     *)
(*                                                                           *)
(* The gap with log(x)^2. Put f(x) = sqrt(x) log(x)^2, let theta(x) be the   *)
(* sum of log p over the primes p <= x, and let B >= 0 be a constant of      *)
(* VON_KOCH_THETA (Extras/von_koch.ml): abs(theta(x) - x) <= B f(x) for      *)
(* x >= 2. If no prime lies in (x,y], then theta(y) = theta(x), and so       *)
(*   y - x <= B (f(x) + f(y)).                                               *)
(* Take x so large that (8 B + 1) f(x) <= x, and y = x + (8 B + 1) f(x).     *)
(* Then y <= 2 x, so sqrt(y) <= (3/2) sqrt(x), log y <= 2 log x and          *)
(* f(y) <= 6 f(x), and the inequality would say (8 B + 1) f(x) <= 7 B f(x).  *)
(* So there is a prime in (x,y] for x >= X. For 2 <= x < X a larger          *)
(* constant serves: one prime q > X lies in (x, x + C f(x)] for all these x  *)
(* as soon as C f(x) >= q, and f >= 1/4 on [2,oo). This last step is         *)
(* PG_GAP_FROM_LARGE, for any function g that is bounded below by a positive *)
(* constant on [2,oo); it serves again for g(x) = sqrt(x) log(x).            *)
(*                                                                           *)
(* Cubes. At x = n^3 the gap is C sqrt(n^3) log(n^3)^2 =                     *)
(* 9 C n sqrt(n) log(n)^2, which is at most n^2 < (n + 1)^3 - n^3 as soon as *)
(* 9 C log(n)^2 <= sqrt(n).                                                  *)
(*                                                                           *)
(* Prime powers in a short interval. PRIME_POWER_SUM_BOUND of                *)
(* Sieve/vaughan.ml bounds the sum of Lambda over the proper prime powers up *)
(* to n by sqrt(n) log(n)^2, which is of no use for an interval of the       *)
(* length sqrt(x) log(x) at x. Here: a term of the sum is not 0 only at      *)
(* n = p^k with p prime and k >= 2 (PG_PROPER_POWER); it is at most log b;   *)
(* and then 2^k <= b, that is, k <= log b / log 2. For a fixed k >= 2 the    *)
(* natural numbers m with a < m^k <= b lie in the interval                   *)
(* (u, u + (b - a) / sqrt(a)], where u >= 1 is the k-th root of a:           *)
(*   m^k - u^k >= (m - u) u^(k - 1)   and   u^(k - 1) >= sqrt(a),            *)
(* the second since 2 (k - 1) >= k. So there are at most                     *)
(* (b - a) / sqrt(a) + 1 of them (PG_POWER_COUNT). Hence a term is at most   *)
(* the sum over k from 2 to K, the integer part of log b / log 2, of log b   *)
(* if n is a k-th power and 0 if not (PG_POWER_TERM), and the sum over n is  *)
(* at most the sum over these k of log b times the number of the k-th powers *)
(* in (a,b].                                                                 *)
(*                                                                           *)
(* Cramer's theorem. The analytic part is PG_PSI_SHORT_INTERVAL of           *)
(* Extras/prime_gaps_explicit.ml: there is a constant C >= 0 with            *)
(*   H^2 - C (H sqrt(x) log(x) + H x^(9/20) log(x)^2 + 1)                    *)
(*     <= H (psi(x + H) - psi(x - H))                                        *)
(* for real x >= 2 and natural numbers H with 1 <= H and 2 H <= x, where     *)
(* psi(x + H) - psi(x - H) is the sum of Lambda(n) over x - H < n <= x + H.  *)
(* (It comes from the explicit formula for the sum of                        *)
(* Lambda(n) (H - abs(n - x)) over these n, in which the sum over the zeros  *)
(* of zeta is kept and estimated with the Riemann hypothesis; see that       *)
(* file.) Suppose that no prime lies in (x - H, x + H]. Then the sum is over *)
(* proper prime powers only, and the bound above, with a = x - H >= x / 2    *)
(* and b = x + H <= 2 x, gives                                               *)
(*   psi(x + H) - psi(x - H) <= 8 log(x)^2 (3 H / sqrt(x) + 1)               *)
(* (PG_PSI_PRIME_FREE: log b <= 2 log x, 1 / log 2 <= 2 and sqrt(a) >=       *)
(* (2/3) sqrt(x)). Let x be so large that 96 log(x)^2 <= sqrt(x) and         *)
(* 2 log(x)^2 <= x^(1/20), and let (8 C + 3) sqrt(x) log(x) <= H, so that    *)
(* H >= 1. Then the right side is at most H / 4 + sqrt(x) / 12 <=            *)
(* H / 2 + sqrt(x) log(x); also x^(9/20) log(x)^2 <= sqrt(x) log(x) and      *)
(* 1 <= 2 H sqrt(x) log(x); and the inequality becomes                       *)
(*   H^2 / 2 <= (4 C + 1) H sqrt(x) log(x),                                  *)
(* that is, H <= (8 C + 2) sqrt(x) log(x), which is not so. Hence, with      *)
(* A = 8 C + 3: if x is large, A sqrt(x) log(x) <= H and 2 H <= x, there is  *)
(* a prime in (x - H, x + H] (PG_CRAMER_LARGE). For the interval             *)
(* (x, x + 2 H] take the centre x + H, with H = n + 1 and n the integer part *)
(* of 3 A sqrt(x) log(x). For large x, H <= x, so x + H <= 2 x and           *)
(*   A sqrt(x + H) log(x + H) <= 3 A sqrt(x) log(x) < H,                     *)
(* and 2 H <= (6 A + 4) sqrt(x) log(x). The small x are covered by           *)
(* PG_GAP_FROM_LARGE again. For consecutive primes p < q the prime found in  *)
(* (p, p + C sqrt(p) log(p)] is not less than q.                             *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   PG_LOG_LARGE            K log(x)^2 <= x^e for all large x               *)
(*   PG_LOG_SQRT_LARGE       K log(x)^2 <= sqrt(x) for all large x           *)
(*   PG_SQRT_LOG_LOWER       sqrt(x), log(x) and their products are bounded  *)
(*                           below for x >= 2                                *)
(*   PG_SQRT_LOG_DOUBLE      sqrt(y) <= (3/2) sqrt(x) and log y <= 2 log x   *)
(*                           for x <= y <= 2 x                               *)
(*   PG_GAP_FROM_LARGE       a prime in (x, x + A g(x)] for all large x      *)
(*                           gives one in (x, x + C g(x)] for all x >= 2     *)
(*   PG_POWER_COUNT          the number of the m with a < m^k <= b           *)
(*   PG_PROPER_POWER         mangoldt n and log n at a prime n differ at the *)
(*                           proper prime powers only                        *)
(*   PG_POWER_TERM           a term of the sum over n, bounded by a sum over *)
(*                           the exponents k                                 *)
(*   PG_PSI_PRIME_FREE       psi(x + H) - psi(x - H) when (x - H, x + H] has *)
(*                           no prime                                        *)
(*   PG_CRAMER_LARGE         a prime in (x - H, x + H] for large x and       *)
(*                           A sqrt(x) log(x) <= H <= x / 2                  *)
(*                                                                           *)
(* Needs: Extras/von_koch.ml (VON_KOCH_THETA, VK_LOG_POW_2_LE_RPOW,          *)
(* VK_NUM_LE_REAL) and Extras/prime_gaps_explicit.ml                         *)
(* (PG_PSI_SHORT_INTERVAL). Of HOL Light, all in the load of these two:      *)
(* Sieve/vaughan.ml (CARD_REAL_INTERVAL), Sieve/nt.ml (FINITE_NUM_INTERVAL,  *)
(* MANGOLDT_LE_LOG), Examples/mangoldt.ml (mangoldt, MANGOLDT_PRIMEPOW,      *)
(* LOG_2_BOUNDS), ANT/algmisc.ml (REAL_LE_LMUL_ABS), Library/prime.ml        *)
(* (PRIME_EXP, PRIME_GE_2), Library/floor.ml (FLOOR, FLOOR_POS) and          *)
(* Multivariate/transcendentals.ml (log, rpow, root).                        *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/von_koch.ml";;
type_invention_error := false;;
needs "Library/floor.ml";;
needs "Library/prime.ml";;
needs "Examples/mangoldt.ml";;
needs "ANT/algmisc.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Sieve/nt.ml";;
needs "Sieve/vaughan.ml";;
needs "Extras/prime_gaps_explicit.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Logarithms against powers, for large x.                                   *)
(*                                                                           *)
(* PG_LOG_LARGE: K log(x)^2 <= x^e for x >= X, and X >= 2. By                *)
(* VK_LOG_POW_2_LE_RPOW with e / 2, log(x)^2 <= (4 / e)^2 x^(e/2), so it is  *)
(* enough that x^(e/2) >= M = abs(K) (4 / e)^2 + 1, that is, x >= M^(2/e).   *)
(* PG_LOG_SQRT_LARGE: the case e = 1/2.                                      *)
(* ------------------------------------------------------------------------- *)

let PG_LOG_LARGE = prove
 (`!K e. &0 < e
         ==> ?X. !x. X <= x ==> &2 <= x /\ K * log x pow 2 <= x rpow e`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `M = abs K * (&4 / e) pow 2 + &1` THEN
  EXISTS_TAC `&2 + M rpow (&2 / e)` THEN X_GEN_TAC `x:real` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `&0 < M` ASSUME_TAC THENL
   [EXPAND_TAC "M" THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= a ==> &0 < a + &1`) THEN
    SIMP_TAC[REAL_LE_MUL; REAL_ABS_POS; REAL_LE_POW_2];
    ALL_TAC] THEN
  MP_TAC(SPECL [`M:real`; `&2 / e`] RPOW_POS_LT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `&2 <= x /\ M rpow (&2 / e) <= x` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`M rpow (&2 / e)`; `x:real`; `e / &2`] RPOW_LE2) THEN
  MP_TAC(SPECL [`e / &2`; `x:real`] VK_LOG_POW_2_LE_RPOW) THEN
  ASM_SIMP_TAC[RPOW_RPOW; REAL_LT_IMP_LE; RPOW_POW; REAL_POW_1;
               REAL_ARITH `&0 < e ==> &0 < e / &2`;
               REAL_FIELD `&0 < e ==> &2 / e * e / &2 = &1 /\
                                      &2 / (e / &2) = &4 / e`] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REPEAT DISCH_TAC] THEN
  SUBGOAL_THEN `x rpow e = x rpow (e / &2) * x rpow (e / &2)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM RPOW_ADD; REAL_ARITH `&2 <= x ==> &0 < x`] THEN
    AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `abs K * (&4 / e) pow 2 * x rpow (e / &2)` THEN
  ASM_SIMP_TAC[REAL_LE_LMUL_ABS; REAL_LE_POW_2] THEN
  REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_SIMP_TAC[RPOW_POS_LE; REAL_ARITH `&2 <= x ==> &0 <= x`] THEN
  ASM_REAL_ARITH_TAC);;

let PG_LOG_SQRT_LARGE = prove
 (`!K. ?X. !x. X <= x ==> &2 <= x /\ K * log x pow 2 <= sqrt x`,
  MESON_TAC[PG_LOG_LARGE; RPOW_SQRT; REAL_ARITH `&0 < &1 / &2`;
            REAL_ARITH `&2 <= x ==> &0 <= x`]);;

(* ------------------------------------------------------------------------- *)
(* The functions sqrt(x) log(x) and sqrt(x) log(x)^2 on [2,oo).              *)
(*                                                                           *)
(* PG_SQRT_LOG_LOWER: sqrt(x) >= 1 and log(x) >= log(2) >= 1/2 for x >= 2,   *)
(* so sqrt(x) log(x) >= 1/2 and sqrt(x) log(x)^2 >= 1/4.                     *)
(* PG_SQRT_LOG_DOUBLE: for x <= y <= 2 x, y <= (9/4) x and                   *)
(* log y <= log 2 + log x <= 2 log x.                                        *)
(* ------------------------------------------------------------------------- *)

let PG_SQRT_LOG_LOWER = prove
 (`!x. &2 <= x
       ==> &1 <= sqrt x /\ &1 / &2 <= log x /\
           &1 / &2 <= sqrt x * log x /\ &1 / &4 <= sqrt x * log x pow 2`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&1 <= sqrt x /\ &1 / &2 <= log x` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[LOG_2_BOUNDS; LOG_MONO_LE_IMP; REAL_LE_RSQRT;
                REAL_ARITH `&1 pow 2 <= &2`];
    ALL_TAC] THEN
  MP_TAC(SPECL [`&1`; `sqrt x`; `&1 / &2`; `log x`] REAL_LE_MUL2) THEN
  MP_TAC(SPECL [`&1`; `sqrt x`; `(&1 / &2) pow 2`; `log x pow 2`]
    REAL_LE_MUL2) THEN
  MP_TAC(SPECL [`2`; `&1 / &2`; `log x`] REAL_POW_LE2) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC);;

let PG_SQRT_LOG_DOUBLE = prove
 (`!x y. &2 <= x /\ x <= y /\ y <= &2 * x
         ==> sqrt y <= &3 / &2 * sqrt x /\ log y <= &2 * log x`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LSQRT THEN
    ASM_SIMP_TAC[REAL_POW_MUL; SQRT_POW_2;
                 REAL_ARITH `&2 <= x ==> &0 <= x`] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_SMT_TAC[SQRT_POS_LE];
    ASM_SMT_TAC[LOG_MONO_LE_IMP; LOG_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* From large x to all x >= 2.                                               *)
(*                                                                           *)
(* PG_GAP_FROM_LARGE: let g >= c > 0 on [2,oo), and let every x >= X have a  *)
(* prime in (x, x + A g(x)]. Take one prime q for the point abs(X) + 2. For  *)
(* x >= X the constant abs(A) serves, and for 2 <= x < X the prime q does:   *)
(* x < q and q <= (q / c) g(x). So C = abs(A) + q / c serves for all x >= 2. *)
(* ------------------------------------------------------------------------- *)

let PG_GAP_FROM_LARGE = prove
 (`!g c A X.
        &0 < c /\ (!x. &2 <= x ==> c <= g x) /\
        (!x. X <= x ==> ?p. prime p /\ x < &p /\ &p <= x + A * g x)
        ==> ?C. !x. &2 <= x ==> ?p. prime p /\ x < &p /\ &p <= x + C * g x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `abs X + &2`) THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `abs A + &q / c` THEN X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `A * g x <= abs A * g x /\ &0 <= abs A * g x /\
    &q <= &q / c * (g:real->real) x`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_RMUL; REAL_ABS_LE; REAL_LE_MUL; REAL_ABS_POS;
                REAL_LE_LMUL; REAL_LE_DIV; REAL_POS; REAL_DIV_RMUL;
                REAL_LT_IMP_NZ; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  ASM_CASES_TAC `X <= x` THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `x:real`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* PRIME_GAP_VON_KOCH: the gap C sqrt(x) log(x)^2.                           *)
(*                                                                           *)
(* With B a constant of VON_KOCH_THETA, K = 8 abs(B) + 1 and                 *)
(* f(x) = sqrt(x) log(x)^2: for x so large that K log(x)^2 <= sqrt(x) the    *)
(* point y = x + K f(x) is at most 2 x, so f(y) <= 6 f(x). If no prime were  *)
(* in (x,y], the sets of the primes up to x and up to y would be equal and   *)
(* so would theta(x) and theta(y), whence                                    *)
(*   K f(x) = y - x <= abs(B) (f(x) + f(y)) <= 7 abs(B) f(x) < K f(x).       *)
(* ------------------------------------------------------------------------- *)

let PRIME_GAP_VON_KOCH = prove
 (`?C. !x. &2 <= x
           ==> ?p. prime p /\ x < &p /\ &p <= x + C * sqrt x * log x pow 2`,
  X_CHOOSE_TAC `B:real` VON_KOCH_THETA THEN
  X_CHOOSE_TAC `X:real` (SPEC `&8 * abs B + &1` PG_LOG_SQRT_LARGE) THEN
  MATCH_MP_TAC PG_GAP_FROM_LARGE THEN
  MAP_EVERY EXISTS_TAC [`&1 / &4`; `&8 * abs B + &1`; `X:real`] THEN
  SIMP_TAC[PG_SQRT_LOG_LOWER] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:real`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN MP_TAC(SPEC `x:real` PG_SQRT_LOG_LOWER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(&8 * abs B + &1) * sqrt x * log x pow 2 <= x`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`sqrt x`; `(&8 * abs B + &1) * log x pow 2`; `sqrt x`]
      REAL_LE_LMUL) THEN
    ASM_SIMP_TAC[GSYM REAL_POW_2; SQRT_POW_2;
                 REAL_ARITH `&2 <= x ==> &0 <= x`] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `f = sqrt x * log x pow 2` THEN
  ABBREV_TAC `y = x + (&8 * abs B + &1) * f` THEN
  SUBGOAL_THEN `x <= y /\ y <= &2 * x` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; REAL_ABS_POS]; ALL_TAC] THEN
  MP_TAC(SPECL [`x:real`; `y:real`] PG_SQRT_LOG_DOUBLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `&2 <= y /\ &0 <= sqrt y * log y pow 2 /\
    sqrt y * log y pow 2 <= &6 * f`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `y:real` PG_SQRT_LOG_LOWER) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `(&3 / &2 * sqrt x) * (&2 * log x) pow 2` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_LE_POW_2] THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
      EXPAND_TAC "f" THEN REWRITE_TAC[REAL_POW_MUL] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  REFUTE_THEN(ASSUME_TAC o REWRITE_RULE[NOT_EXISTS_THM]) THEN
  SUBGOAL_THEN `{p | prime p /\ &p <= y} = {p | prime p /\ &p <= x}`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPEC `x:real` th) THEN MP_TAC(SPEC `y:real` th)) THEN
  MP_TAC(SPECL [`B:real`; `sqrt y * log y pow 2`; `&6 * f`]
    REAL_LE_LMUL_ABS) THEN
  MP_TAC(SPECL [`B:real`; `f:real`; `f:real`] REAL_LE_LMUL_ABS) THEN
  MP_TAC(SPECL [`abs B`; `f:real`] REAL_LE_MUL) THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* PRIMES_BETWEEN_CUBES: a prime between n^3 and (n + 1)^3 for all large n.  *)
(*                                                                           *)
(* With C a constant of PRIME_GAP_VON_KOCH take N so large that              *)
(* 9 abs(C) log(n)^2 <= sqrt(n) for n >= N. At x = n^3, sqrt(x) = n sqrt(n)  *)
(* and log x = 3 log n, so the prime p of that theorem has                   *)
(*   n^3 < p <= n^3 + 9 abs(C) n sqrt(n) log(n)^2 <= n^3 + n^2 < (n + 1)^3.  *)
(* ------------------------------------------------------------------------- *)

let PRIMES_BETWEEN_CUBES = prove
 (`?N. !n. N <= n ==> ?p. prime p /\ n EXP 3 < p /\ p < (n + 1) EXP 3`,
  X_CHOOSE_TAC `C:real` PRIME_GAP_VON_KOCH THEN
  X_CHOOSE_TAC `X:real` (SPEC `&9 * abs C` PG_LOG_SQRT_LARGE) THEN
  X_CHOOSE_TAC `N:num` (SPEC `X:real` REAL_ARCH_SIMPLE) THEN
  EXISTS_TAC `N:num` THEN X_GEN_TAC `n:num` THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `&n`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `&n pow 3`) THEN
  MP_TAC(SPECL [`1`; `3`; `&n`] REAL_POW_MONO) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[REAL_POW_1] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `sqrt(&n pow 3) = &n * sqrt(&n) /\ log(&n pow 3) = &3 * log(&n)`
   (CONJUNCTS_THEN SUBST1_TAC)
  THENL
   [ASM_SIMP_TAC[LOG_POW; REAL_ARITH `&2 <= x ==> &0 < x`] THEN
    REWRITE_TAC[REAL_ARITH `x pow 3 = x pow 2 * x`; SQRT_MUL] THEN
    SIMP_TAC[POW_2_SQRT; REAL_POS];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `p:num` THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_LT; GSYM REAL_OF_NUM_POW;
              GSYM REAL_OF_NUM_ADD] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`C:real`; `(&n * sqrt(&n)) * (&3 * log(&n)) pow 2`;
                `(&n * sqrt(&n)) * (&3 * log(&n)) pow 2`]
    REAL_LE_LMUL_ABS) THEN
  MP_TAC(SPECL [`&n * sqrt(&n)`; `(&9 * abs C) * log(&n) pow 2`; `sqrt(&n)`]
    REAL_LE_LMUL) THEN
  MP_TAC(SPEC `&n` REAL_LE_POW_2) THEN
  ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_POW_2; REAL_POS; SQRT_POS_LE;
               REAL_LE_REFL; GSYM REAL_MUL_ASSOC; GSYM REAL_POW_2;
               SQRT_POW_2] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Prime powers in a short interval.                                         *)
(*                                                                           *)
(* PG_POWER_COUNT: for 1 <= a <= b and k >= 2 there are at most              *)
(* (b - a) / sqrt(a) + 1 natural numbers m with a < m^k <= b. Let u be the   *)
(* k-th root of a, so u >= 1 and u^k = a. With j = k - 1 >= 1,               *)
(* u^j >= sqrt(a), as (u^j)^2 >= u u^j = a. If a < m^k <= b, then u < m and  *)
(*   (m - u) sqrt(a) <= (m - u) u^j <= m m^j - u u^j <= b - a,               *)
(* so m lies in (u, u + (b - a) / sqrt(a)], and CARD_REAL_INTERVAL counts    *)
(* the natural numbers in such an interval.                                  *)
(* ------------------------------------------------------------------------- *)

let PG_POWER_COUNT = prove
 (`!a b k. &1 <= a /\ a <= b /\ 2 <= k
           ==> FINITE {m | a < &(m EXP k) /\ &(m EXP k) <= b} /\
               &(CARD {m | a < &(m EXP k) /\ &(m EXP k) <= b})
               <= (b - a) / sqrt a + &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?j. k = SUC j /\ 1 <= j`
   (X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))
  THENL [EXISTS_TAC `k - 1` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `u = root (SUC j) a` THEN
  SUBGOAL_THEN `&1 <= u /\ u * u pow j = a` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN REWRITE_TAC[GSYM(CONJUNCT2 real_pow)] THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[ROOT_MONO_LE; ROOT_1];
      MATCH_MP_TAC REAL_POW_ROOT THEN REWRITE_TAC[NOT_SUC] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < sqrt a /\ sqrt a <= u pow j` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LSQRT THEN
    ASM_SIMP_TAC[REAL_POW_LE; REAL_ARITH `&1 <= u ==> &0 <= u`] THEN
    EXPAND_TAC "a" THEN REWRITE_TAC[REAL_POW_2] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC[REAL_POW_LE; REAL_ARITH `&1 <= u ==> &0 <= u`] THEN
    MP_TAC(SPECL [`1`; `j:num`; `u:real`] REAL_POW_MONO) THEN
    ASM_REWRITE_TAC[REAL_POW_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{m | a < &(m EXP SUC j) /\ &(m EXP SUC j) <= b} SUBSET
    {m | u < &m /\ &m <= u + (b - a) / sqrt a}`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM; GSYM REAL_OF_NUM_POW; real_pow] THEN
    X_GEN_TAC `m:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `u < &m` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT2_REV THEN EXISTS_TAC `SUC j` THEN
      ASM_REWRITE_TAC[real_pow; REAL_POS];
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ;
                 REAL_ARITH `m <= u + x <=> m - u <= x`] THEN
    TRANS_TAC REAL_LE_TRANS `(&m - u) * u pow j` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`&m`; `u pow j`; `&m pow j`] REAL_LE_LMUL) THEN
    ASM_SIMP_TAC[REAL_POW_LE2; REAL_POS; REAL_LT_IMP_LE;
                 REAL_ARITH `&1 <= u ==> &0 <= u`] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{m | u < &m /\ &m <= u + (b - a) / sqrt a}` THEN
    ASM_REWRITE_TAC[FINITE_NUM_INTERVAL];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `&(CARD {m | u < &m /\ &m <= u + (b - a) / sqrt a})` THEN
  ASM_SIMP_TAC[REAL_OF_NUM_LE; CARD_SUBSET; FINITE_NUM_INTERVAL] THEN
  MP_TAC(SPECL [`u:real`; `u + (b - a) / sqrt a`] CARD_REAL_INTERVAL) THEN
  ASM_SIMP_TAC[REAL_LE_ADDR; REAL_LE_DIV; REAL_SUB_LE; REAL_LT_IMP_LE;
               REAL_ARITH `(u + l) - u + &1 = l + &1`]);;

(* ------------------------------------------------------------------------- *)
(* PG_PROPER_POWER: if mangoldt n - (log n if n is prime, 0 if not) is not   *)
(* 0, then n = p^k with p prime and k >= 2. (If n is no prime power both     *)
(* terms are 0, and at n = p^1 both are log p.)                              *)
(* PG_POWER_TERM: for 1 <= n <= b, and K the integer part of                 *)
(* log b / log 2, that term is at most the sum over k from 2 to K of log b   *)
(* if n is a k-th power and 0 if not. The term is at most                    *)
(* mangoldt n <= log n <= log b; and if it is not 0, then n = p^j with       *)
(* j >= 2, 2^j <= p^j = n <= b, so j <= K, and the summand of k = j is       *)
(* log b.                                                                    *)
(* ------------------------------------------------------------------------- *)

let PG_PROPER_POWER = prove
 (`!n. ~(mangoldt n - (if prime n then log(&n) else &0) = &0)
       ==> ?p k. prime p /\ 2 <= k /\ n = p EXP k`,
  SMT_TAC[mangoldt; MANGOLDT_PRIMEPOW; EXP_1; PRIME_EXP;
          ARITH_RULE `1 <= k <=> k = 1 \/ 2 <= k`]);;

let PG_POWER_TERM = prove
 (`!b K n. &1 <= &n /\ &n <= b /\
           (!j. &j <= log b / log(&2) <=> j <= K)
           ==> mangoldt n - (if prime n then log(&n) else &0)
               <= sum(2..K) (\k. if ?m. m EXP k = n then log b else &0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= log(&n) /\ log(&n) <= log b` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[LOG_POS; LOG_MONO_LE_IMP]; ALL_TAC] THEN
  ASM_CASES_TAC `mangoldt n - (if prime n then log(&n) else &0) = &0` THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN
    REWRITE_TAC[] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `p:num` (X_CHOOSE_THEN `j:num`
    STRIP_ASSUME_TAC) o MATCH_MP PG_PROPER_POWER) THEN
  SUBGOAL_THEN `(j:num) <= K` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o SPEC `j:num`) THEN
    SIMP_TAC[REAL_LE_RDIV_EQ; LOG_POS_LT; REAL_ARITH `&1 < &2`;
             GSYM LOG_POW; REAL_ARITH `&0 < &2`] THEN
    TRANS_TAC REAL_LE_TRANS `log(&n)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC LOG_MONO_LE_IMP THEN
    SIMP_TAC[REAL_POW_LT; REAL_ARITH `&0 < &2`; GSYM REAL_OF_NUM_POW] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN
    ASM_SIMP_TAC[REAL_POS; REAL_OF_NUM_LE; PRIME_GE_2];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `log b` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[MANGOLDT_LE_LOG; REAL_OF_NUM_LE;
                ARITH_RULE `1 <= n ==> ~(n = 0)`];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`{j:num}`; `2..K`; `\k. if ?m. m EXP k = n then log b else &0`]
   SUM_SUBSET_SIMPLE) THEN
  REWRITE_TAC[SUM_SING; FINITE_NUMSEG; SING_SUBSET; IN_NUMSEG] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* PRIME_POWER_SUM_INTERVAL: with K the integer part of log b / log 2        *)
(* (VK_NUM_LE_REAL), sum PG_POWER_TERM over the n in (a,b] and exchange the  *)
(* two sums. For each k from 2 to K the inner sum is log b times the number  *)
(* of the k-th powers in (a,b], which are the images of the m of             *)
(* PG_POWER_COUNT (SUM_LE_INCLUDED): at most ((b - a) / sqrt(a) + 1) log b.  *)
(* There are at most K - 1 <= log b / log 2 such k.                          *)
(* ------------------------------------------------------------------------- *)

let PRIME_POWER_SUM_INTERVAL = prove
 (`!a b. &1 <= a /\ a <= b
         ==> sum {n | a < &n /\ &n <= b}
                 (\n. mangoldt n - (if prime n then log(&n) else &0))
             <= log b * (log b / log(&2)) * ((b - a) / sqrt a + &1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 <= log b /\ &0 <= log b / log(&2) /\ &0 <= (b - a) / sqrt a + &1`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_DIV; LOG_POS; LOG_2_BOUNDS; SQRT_POS_LE;
                REAL_ARITH `&0 <= x ==> &0 <= x + &1`;
                REAL_ARITH `a <= b ==> &0 <= b - a`];
    ALL_TAC] THEN
  MP_TAC(SPEC `log b / log(&2)` VK_NUM_LE_REAL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `K:num`) THEN
  TRANS_TAC REAL_LE_TRANS
   `sum {n | a < &n /\ &n <= b}
        (\n. sum(2..K) (\k. if ?m. m EXP k = n then log b else &0))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN
    REWRITE_TAC[FINITE_NUM_INTERVAL; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC PG_POWER_TERM THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_SWAP o lhand o snd) THEN
  REWRITE_TAC[FINITE_NUM_INTERVAL; FINITE_NUMSEG] THEN
  DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `sum(2..K) (\k. ((b - a) / sqrt a + &1) * log b)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    REWRITE_TAC[GSYM SUM_RESTRICT_SET] THEN
    MP_TAC(SPECL [`a:real`; `b:real`; `k:num`] PG_POWER_COUNT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    TRANS_TAC REAL_LE_TRANS
     `sum {m | a < &(m EXP k) /\ &(m EXP k) <= b} (\m. log b)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_LE_INCLUDED THEN EXISTS_TAC `\m. m EXP k` THEN
      ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_NUM_INTERVAL; IN_ELIM_THM;
                   REAL_LE_REFL] THEN
      MESON_TAC[];
      ASM_SIMP_TAC[SUM_CONST; REAL_LE_RMUL]];
    ALL_TAC] THEN
  REWRITE_TAC[SUM_CONST_NUMSEG] THEN
  GEN_REWRITE_TAC RAND_CONV [REAL_ARITH `w * y * z = y * z * w`] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LE_MUL] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Cramer's theorem.                                                         *)
(*                                                                           *)
(* PG_PSI_PRIME_FREE: if 2 <= x, 2 H <= x and no prime lies in               *)
(* (x - H, x + H], then the sum of mangoldt over the n in that interval is   *)
(* the sum of PRIME_POWER_SUM_INTERVAL with a = x - H and b = x + H, where   *)
(* 1 <= a. Now log b <= 2 log x as b <= 2 x, log b / log 2 <= 2 log b as     *)
(* log 2 >= 1/2, and sqrt(a) >= (2/3) sqrt(x) as a >= (4/9) x, so that       *)
(* (b - a) / sqrt(a) <= 3 H / sqrt(x): the bound is at most                  *)
(* 8 log(x)^2 (3 H / sqrt(x) + 1).                                           *)
(* ------------------------------------------------------------------------- *)

let PG_PSI_PRIME_FREE = prove
 (`!x H. &2 <= x /\ &2 * &H <= x /\
         (!p. prime p ==> ~(x - &H < &p /\ &p <= x + &H))
         ==> sum {n | x - &H < &n /\ &n <= x + &H} mangoldt
             <= &8 * log x pow 2 * (&3 * &H / sqrt x + &1)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `sum {n | x - &H < &n /\ &n <= x + &H}
        (\n. mangoldt n - (if prime n then log(&n) else &0))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_EQ_IMP_LE THEN MATCH_MP_TAC SUM_EQ THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[REAL_SUB_RZERO];
    ALL_TAC] THEN
  MP_TAC(SPEC `x:real` PG_SQRT_LOG_LOWER) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN STRIP_ASSUME_TAC LOG_2_BOUNDS THEN
  ASSUME_TAC(SPEC `H:num` REAL_POS) THEN
  MP_TAC(SPECL [`x - &H`; `x + &H`] PRIME_POWER_SUM_INTERVAL) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  REWRITE_TAC[REAL_ARITH `(x + h) - (x - h) = &2 * h`] THEN
  ABBREV_TAC `lb = log(x + &H)` THEN ABBREV_TAC `q = sqrt(x - &H)` THEN
  SUBGOAL_THEN `&0 <= lb /\ lb <= &2 * log x` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "lb" THEN CONJ_TAC THENL
     [MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC;
      MP_TAC(SPECL [`x:real`; `x + &H`] PG_SQRT_LOG_DOUBLE) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= lb / log(&2) /\ lb / log(&2) <= &2 * &2 * log x`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`&2 * &2 * log x`; `&1 / &2`; `log(&2)`] REAL_LE_LMUL) THEN
    ASM_SIMP_TAC[REAL_LE_DIV; REAL_LE_LDIV_EQ;
                 REAL_ARITH `&1 / &2 <= l ==> &0 < l /\ &0 <= l`] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&2 / &3 * sqrt x <= q` ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN MATCH_MP_TAC REAL_LE_RSQRT THEN
    ASM_SIMP_TAC[REAL_POW_MUL; SQRT_POW_2;
                 REAL_ARITH `&2 <= x ==> &0 <= x`] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= (&2 * &H) / q /\ (&2 * &H) / q <= &3 * &H / sqrt x`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`&H`; `&3 * q - &2 * sqrt x`] REAL_LE_MUL) THEN
    ASM_SIMP_TAC[REAL_ARITH `a * b / c = (a * b) / c`; REAL_LE_LDIV_EQ;
                 REAL_ARITH `a / s * q = (a * q) / s`; REAL_LE_RDIV_EQ;
                 REAL_ARITH `&1 <= s /\ &2 / &3 * s <= q ==> &0 < q`;
                 REAL_ARITH `&1 <= s ==> &0 < s`; REAL_MUL_LZERO] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `(&2 * log x) * (&2 * &2 * log x) * (&3 * &H / sqrt x + &1)` THEN
  CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  REPEAT(MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC) THEN
  ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_ADD; REAL_POS; REAL_LE_RADD]);;

(* ------------------------------------------------------------------------- *)
(* PG_CRAMER_LARGE: with C a constant of PG_PSI_SHORT_INTERVAL, A =          *)
(* 8 abs(C) + 3, and x so large that 96 log(x)^2 <= sqrt(x) and              *)
(* 2 log(x)^2 <= x^(1/20): if A sqrt(x) log(x) <= H and 2 H <= x, there is   *)
(* a prime in (x - H, x + H]. Write u = sqrt(x) log(x) >= 1/2,               *)
(* v = x^(9/20) log(x)^2 and P for the sum of mangoldt over the interval.    *)
(* Then v <= u, since log x <= 2 log(x)^2 <= x^(1/20) and                    *)
(* x^(9/20) x^(1/20) = sqrt(x); and H >= A u >= 3/2. If the interval had no  *)
(* prime, PG_PSI_PRIME_FREE and 8 log(x)^2 <= sqrt(x) / 12 would give        *)
(*   P <= (sqrt(x) / 12) (3 H / sqrt(x) + 1) = H / 4 + sqrt(x) / 12          *)
(*     <= H / 2 + u,                                                         *)
(* and H^2 - C (H u + H v + 1) <= H P with H u + H v + 1 <= 4 H u would give *)
(*   H^2 <= H (H / 2 + u) + 4 abs(C) H u,                                    *)
(* while A u <= H gives (8 abs(C) + 3) H u <= H^2: together H u <= 0.        *)
(* ------------------------------------------------------------------------- *)

let PG_CRAMER_LARGE = prove
 (`?A X. !x H. X <= x /\ A * sqrt x * log x <= &H /\ &2 * &H <= x
               ==> ?p. prime p /\ x - &H < &p /\ &p <= x + &H`,
  X_CHOOSE_TAC `X1:real` (SPEC `&96` PG_LOG_SQRT_LARGE) THEN
  MP_TAC(SPECL [`&2`; `&1 / &20`] PG_LOG_LARGE) THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN DISCH_THEN(X_CHOOSE_TAC `X2:real`) THEN
  X_CHOOSE_TAC `C:real` PG_PSI_SHORT_INTERVAL THEN
  MAP_EVERY EXISTS_TAC [`&8 * abs C + &3`; `max X1 X2`] THEN
  REWRITE_TAC[REAL_MAX_LE] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `H:num`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:real`; `H:num`]) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `x:real`)) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `x:real` PG_SQRT_LOG_LOWER) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASSUME_TAC(SPEC `H:num` REAL_POS) THEN
  SUBGOAL_THEN
   `&0 <= x rpow (&9 / &20) * log x pow 2 /\
    x rpow (&9 / &20) * log x pow 2 <= sqrt x * log x`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_MUL; RPOW_POS_LE; REAL_LE_POW_2;
                 REAL_ARITH `&2 <= x ==> &0 <= x`] THEN
    REWRITE_TAC[REAL_POW_2; REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `x rpow (&9 / &20) * x rpow (&1 / &20)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_SIMP_TAC[RPOW_POS_LE; REAL_ARITH `&2 <= x ==> &0 <= x`] THEN
      MP_TAC(SPECL [`log x`; `&2 * log x - &1`] REAL_LE_MUL) THEN
      ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[GSYM RPOW_ADD; REAL_ARITH `&2 <= x ==> &0 < x`] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN
      ASM_SIMP_TAC[RPOW_SQRT; REAL_ARITH `&2 <= x ==> &0 <= x`;
                   REAL_LE_REFL]];
    ALL_TAC] THEN
  ABBREV_TAC `u = sqrt x * log x` THEN
  ABBREV_TAC `v = x rpow (&9 / &20) * log x pow 2` THEN
  SUBGOAL_THEN `&1 <= &H /\ sqrt x <= &2 * u` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`abs C`; `u:real`] REAL_LE_MUL) THEN
    MP_TAC(SPECL [`sqrt x`; `&1 / &2`; `log x`] REAL_LE_LMUL) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN
  REFUTE_THEN(MP_TAC o REWRITE_RULE[NOT_IMP; NOT_EXISTS_THM]) THEN
  ABBREV_TAC `P = sum {n | x - &H < &n /\ &n <= x + &H} mangoldt` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `P <= &H / &2 + u` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS
     `&8 * log x pow 2 * (&3 * &H / sqrt x + &1)` THEN
    CONJ_TAC THENL
     [EXPAND_TAC "P" THEN MATCH_MP_TAC PG_PSI_PRIME_FREE THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `sqrt x / &12 * (&3 * &H / sqrt x + &1)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_ADD THEN REWRITE_TAC[REAL_POS] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
      MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_FIELD
       `&1 <= s ==> s / &12 * (&3 * h / s + &1) = h / &4 + s / &12`] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`&H`; `P:real`; `&H / &2 + u`] REAL_LE_LMUL) THEN
  MP_TAC(SPECL [`C:real`; `&H * u + &H * v + &1`; `&4 * &H * u`]
    REAL_LE_LMUL_ABS) THEN
  MP_TAC(SPECL [`(&8 * abs C + &3) * u`; `&H`; `&H`] REAL_LE_RMUL) THEN
  MP_TAC(SPECL [`&H`; `v:real`; `u:real`] REAL_LE_LMUL) THEN
  MP_TAC(SPECL [`&H`; `v:real`] REAL_LE_MUL) THEN
  MP_TAC(SPECL [`&1`; `&H`; `&1 / &2`; `u:real`] REAL_LE_MUL2) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* CRAMER_PRIME_GAP: with A, X of PG_CRAMER_LARGE, a = abs(A) and            *)
(* u = sqrt(x) log(x), let x >= X be so large that 12 a log(x)^2 <= sqrt(x); *)
(* then 3 a u <= 6 a sqrt(x) log(x)^2 <= x / 2. Let n be the integer part of *)
(* 3 a u and H = n + 1, so that 3 a u < H <= 3 a u + 1 <= x. The centre      *)
(* x + H is at most 2 x, hence                                               *)
(*   A sqrt(x + H) log(x + H) <= a (3/2) sqrt(x) 2 log(x) = 3 a u < H,       *)
(* and 2 H <= x + H: there is a prime in (x, x + 2 H], and                   *)
(* 2 H <= 6 a u + 2 <= (6 a + 4) u. PG_GAP_FROM_LARGE gives all x >= 2.      *)
(* CRAMER_CONSECUTIVE_PRIMES: at x = p the prime found is not less than q.   *)
(* ------------------------------------------------------------------------- *)

let CRAMER_PRIME_GAP = prove
 (`?C. !x. &2 <= x
           ==> ?p. prime p /\ x < &p /\ &p <= x + C * sqrt x * log x`,
  X_CHOOSE_THEN `A:real` (X_CHOOSE_TAC `X:real`) PG_CRAMER_LARGE THEN
  X_CHOOSE_TAC `X1:real` (SPEC `&12 * abs A` PG_LOG_SQRT_LARGE) THEN
  MATCH_MP_TAC PG_GAP_FROM_LARGE THEN
  MAP_EVERY EXISTS_TAC [`&1 / &2`; `&6 * abs A + &4`; `max X X1`] THEN
  SIMP_TAC[PG_SQRT_LOG_LOWER; REAL_MAX_LE] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  X_GEN_TAC `x:real` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:real`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN MP_TAC(SPEC `x:real` PG_SQRT_LOG_LOWER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 <= abs A * sqrt x * log x /\ &3 * abs A * sqrt x * log x <= x / &2`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`sqrt x * log x`; `&2 * log x - &1`] REAL_LE_MUL) THEN
    MP_TAC(SPECL [`sqrt x`; `(&12 * abs A) * log x pow 2`; `sqrt x`]
      REAL_LE_LMUL) THEN
    MP_TAC(SPECL [`abs A`; `(sqrt x * log x) * (&2 * log x - &1)`]
      REAL_LE_MUL) THEN
    MP_TAC(SPECL [`abs A`; `sqrt x * log x`] REAL_LE_MUL) THEN
    ASM_SIMP_TAC[GSYM REAL_POW_2; SQRT_POW_2; REAL_ABS_POS;
                 REAL_ARITH `&2 <= x ==> &0 <= x`] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `&3 * abs A * sqrt x * log x` FLOOR_POS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(X_CHOOSE_TAC `n:num`)] THEN
  MP_TAC(SPEC `&3 * abs A * sqrt x * log x` FLOOR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x + &(n + 1)`; `n + 1`]) THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD; REAL_ARITH `(x + h) - h = x`] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    MP_TAC(SPECL [`x:real`; `x + &n + &1`] PG_SQRT_LOG_DOUBLE) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
    MP_TAC(SPECL
     [`A:real`; `sqrt(x + &n + &1) * log(x + &n + &1)`;
      `&3 * sqrt x * log x`] REAL_LE_LMUL_ABS) THEN
    ANTS_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    SUBGOAL_THEN `&0 <= sqrt(x + &n + &1) /\ &0 <= log(x + &n + &1)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [MATCH_MP_TAC SQRT_POS_LE; MATCH_MP_TAC LOG_POS] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_MUL] THEN
    TRANS_TAC REAL_LE_TRANS `(&3 / &2 * sqrt x) * (&2 * log x)` THEN
    CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]);;

let CRAMER_CONSECUTIVE_PRIMES = prove
 (`?C. !p q. prime p /\ prime q /\ p < q /\
             (!r. prime r ==> ~(p < r /\ r < q))
             ==> &q - &p <= C * sqrt(&p) * log(&p)`,
  X_CHOOSE_TAC `C:real` CRAMER_PRIME_GAP THEN EXISTS_TAC `C:real` THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `&p`) THEN
  ASM_SIMP_TAC[REAL_OF_NUM_LE; PRIME_GE_2; REAL_OF_NUM_LT] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `r:num`) THEN ASM_REWRITE_TAC[NOT_LT] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN ASM_REAL_ARITH_TAC);;

prioritize_real();;
prioritize_num();;
