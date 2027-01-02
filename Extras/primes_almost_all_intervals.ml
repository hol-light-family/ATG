(* ========================================================================= *)
(* Selberg's theorem on primes in almost all short intervals: by the         *)
(* Riemann hypothesis, the intervals (x, x + h] with x in [X, 2 X] contain a *)
(* prime, and the expected number of primes, but for a set of x of small     *)
(* measure.                                                                  *)
(*                                                                           *)
(*   SELBERG_PRIME_FREE_MEASURE                                              *)
(*     |- ?C. !X h. &2 <= X /\ &0 < h /\ h <= X                              *)
(*                  ==> real_measurable                                      *)
(*                       {x | X <= x /\ x <= &2 * X /\                       *)
(*                            ~(?p. prime p /\ x < &p /\ &p <= x + h)} /\    *)
(*                      real_measure                                         *)
(*                       {x | X <= x /\ x <= &2 * X /\                       *)
(*                            ~(?p. prime p /\ x < &p /\ &p <= x + h)}       *)
(*                      <= C * X * log X pow 2 / h                           *)
(*   SELBERG_SHORT_INTERVAL_COUNT                                            *)
(*     |- ?C. !X h e. &2 <= X /\ &0 < h /\ h <= sqrt X /\ &0 < e /\ e <= &1  *)
(*                    ==> real_measurable                                    *)
(*                         {x | X <= x /\ x <= &2 * X /\                     *)
(*                              e * h < abs(&(CARD {p | prime p /\ x < &p /\ *)
(*                                                      &p <= x + h}) *      *)
(*                                          log x - h)} /\                   *)
(*                        real_measure                                       *)
(*                         {x | X <= x /\ x <= &2 * X /\                     *)
(*                              e * h < abs(&(CARD {p | prime p /\ x < &p /\ *)
(*                                                      &p <= x + h}) *      *)
(*                                          log x - h)}                      *)
(*                        <= C * X * log X pow 2 / (e pow 2 * h)             *)
(*   SELBERG_ALMOST_ALL_INTERVALS                                            *)
(*     |- !f. (!B. ?x0. !x. x0 <= x ==> B <= f x)                            *)
(*            ==> !e. &0 < e                                                 *)
(*                    ==> ?X0. !X. X0 <= X                                   *)
(*                                 ==> ?E. real_measurable E /\              *)
(*                                         real_measure E <= e * X /\        *)
(*                                         !x. X <= x /\ x <= &2 * X /\      *)
(*                                             ~(x IN E)                     *)
(*                                             ==> ?p. prime p /\ x < &p /\  *)
(*                                                     &p <= x + f x *       *)
(*                                                           log x pow 2     *)
(*                                                                           *)
(* In the usual notation, with pi(y) the number of the primes up to y. There *)
(* are constants C such that for every real X >= 2                           *)
(*   for 0 < h <= X the set of the x in [X, 2 X] for which the interval      *)
(*   (x, x + h] contains no prime is measurable, and its measure is at most  *)
(*   C X log(X)^2 / h;                                                       *)
(*   for 0 < h <= sqrt X and 0 < e <= 1 the set of the x in [X, 2 X] with    *)
(*       abs((pi(x + h) - pi(x)) log x - h) > e h                            *)
(*   is measurable, and its measure is at most C X log(X)^2 / (e^2 h).       *)
(* The interval [X, 2 X] has the measure X. So if h / log(X)^2 is large, all *)
(* x in [X, 2 X] but a small part of them have a prime in (x, x + h]; and if *)
(* e^2 h / log(X)^2 is large, all but a small part of them have              *)
(* (h / log x) (1 + O(e)) primes there. The third theorem says the first of  *)
(* these in the words in which it is quoted: if f(x) tends to infinity with  *)
(* x, then for every e > 0 and all large X the x in [X, 2 X] for which       *)
(* (x, x + f(x) log(x)^2] contains no prime lie in a set of measure at most  *)
(* e X. Almost all intervals (x, x + f(x) log(x)^2] contain a prime.         *)
(*                                                                           *)
(* These are the theorems of A. Selberg (1943) on the primes in almost all   *)
(* short intervals, consequences of the Riemann hypothesis. They follow by   *)
(* the inequality of Chebyshev from the mean square estimate for             *)
(* psi(x + h) - psi(x) - h over [X, 2 X], where psi is Chebyshev's function: *)
(* SELBERG_MEAN_SQUARE of Extras/selberg_mean_square.ml, the bound           *)
(* C h X log(2 X / h)^2 for log(X)^2 <= h <= X. For that estimate see        *)
(* B. Saffari and R. C. Vaughan, "On the fractional parts of x/n and         *)
(* related sequences. II", Annales de l'Institut Fourier 27 (1977), no. 2,   *)
(* 1-30, and H. L. Montgomery and R. C. Vaughan, Multiplicative number       *)
(* theory I, chapter 13. The Riemann hypothesis is a theorem of this         *)
(* repository (RH_MAIN_RIEMANN_HYPOTHESIS, RH/riemann_hypothesis.ml), so the *)
(* statements have no hypothesis; the proofs of this file use it through     *)
(* SELBERG_MEAN_SQUARE alone. The constants are only said to exist. Nothing  *)
(* is lost by the range of the mean square: when h is at most a multiple     *)
(* of log(X)^2 the two bounds are at least X, the measure of [X, 2 X], and   *)
(* say nothing. What the classical theory has beyond these statements is     *)
(* not proved here: the number of the primes in intervals (x, x + Phi(x)]    *)
(* whose length varies with x (here h is the same for all x of [X, 2 X],     *)
(* and the third theorem has the existence of a prime only). Bounds for the  *)
(* sums of the squares of the gaps between consecutive primes follow from    *)
(* SELBERG_PRIME_FREE_MEASURE: they are in Extras/prime_gaps_squares.ml. In  *)
(* the statements:                                                           *)
(*                                                                           *)
(* - X, h, e, x are real numbers, & embeds the natural numbers in the reals  *)
(*   and log is the natural logarithm. "The interval (x, x + h] contains a   *)
(*   prime" is ?p. prime p /\ x < &p /\ &p <= x + h, as in CRAMER_PRIME_GAP  *)
(*   of Extras/prime_gaps.ml, and the number of the primes in (x, x + h] is  *)
(*   the CARD of the set of these p, as in PRIMES_SHORT_INTERVAL_COUNT of    *)
(*   Extras/primes_short_intervals.ml.                                       *)
(* - real_measurable and real_measure are the Lebesgue measure on the real   *)
(*   line of Multivariate/realanalysis.ml of HOL Light, for the sets of      *)
(*   finite measure. The first conjunct of the first two theorems says that  *)
(*   the set is measurable; without it real_measure would say nothing.       *)
(* - The hypothesis on f says that f(x) tends to infinity with x: for every  *)
(*   B there is an x0 with f(x) >= B for all x >= x0. Nothing else is asked  *)
(*   of f, and the set of the x for which (x, x + f(x) log(x)^2] contains    *)
(*   no prime need not be measurable: the theorem says that it lies in a     *)
(*   measurable set E of measure at most e X.                                *)
(* - e <= 1 is used by the proof of the count: when e h is at most a         *)
(*   multiple of log(X)^2 the proof has no more than the measure X of the    *)
(*   interval, and X is at most the bound of the theorem only as long as     *)
(*   e^2 h <= e h. The range h <= sqrt X: there the proper powers of primes  *)
(*   and the difference between log p and log x cost a multiple of           *)
(*   log(X)^2 at each point. For h >= x^(1/2 + d) with a fixed d > 0 the     *)
(*   number of the primes in (x, x + h] is known for every x                 *)
(*   (PRIMES_SHORT_INTERVAL_COUNT).                                          *)
(*                                                                           *)
(* The proofs, in the order of the file. Lambda is mangoldt                  *)
(* (Examples/mangoldt.ml of HOL Light) and psi(y) the sum of Lambda(n) over  *)
(* the n <= y, so that psi(x + h) - psi(x) is the sum of Lambda(n) over the  *)
(* n with x < n <= x + h; L is log X.                                        *)
(* - The inequality of Chebyshev for the measure (SAI_MARKOV): if f is       *)
(*   integrable over [a,b] without negative values there, and f >= c on a    *)
(*   measurable subset E of [a,b], then c measure(E) is at most the          *)
(*   integral of f over [a,b].                                               *)
(* - Measurable sets. The set of the x in [a,b] without a prime in           *)
(*   (x, x + h] is [a,b] without finitely many intervals [p - h, p)          *)
(*   (SAI_PRIME_FREE_MEASURABLE). The number of the primes in (x, x + h] is  *)
(*   pi(x + h) - pi(x), a difference of functions that do not decrease, so   *)
(*   it is a measurable function of x (SAI_COUNT_MEASURABLE), and so is its  *)
(*   product with log x; and the set where a measurable function exceeds a   *)
(*   bound is measurable (SAI_LEVEL_MEASURABLE, SAI_COUNT_LEVEL_MEASURABLE). *)
(* - The primes and Lambda. With D the number of the primes in (x, x + h]    *)
(*   and P = psi(x + h) - psi(x): D log x <= P <= D log(x + h) + Q, where Q  *)
(*   bounds the weight of the proper powers of primes in (x, x + h]          *)
(*   (SAI_PSI_COUNT, from PRIME_POWER_SUM_INTERVAL of                        *)
(*   Extras/prime_gaps.ml). For X <= x <= 2 X and h <= X,                    *)
(*   Q <= 18 L^2 (h / sqrt X + 1) (SAI_POWERS_BOUND).                        *)
(* - The mean square. SELBERG_MEAN_SQUARE: for X >= 2 and L^2 <= h <= X the  *)
(*   integral over [X, 2 X] of (psi(x + h) - psi(x) - h)^2 exists and is at  *)
(*   most C1 h X log(2 X / h)^2, which is at most 16 abs(C1) h X L^2. By     *)
(*   the inequality of Chebyshev a measurable subset of [X, 2 X] on which    *)
(*   abs(psi(x + h) - psi(x) - h) >= c h has measure at most                 *)
(*   16 abs(C1) X L^2 / (c^2 h) (SAI_DEVIATION_MEASURE).                     *)
(* - The intervals without a prime (SELBERG_PRIME_FREE_MEASURE). If          *)
(*   h <= 72 L^2, or if X is below the point from which 72 L^2 <= sqrt X,    *)
(*   the bound is at least X (SAI_INTERVAL_BOUND). Otherwise Q <= h / 2, so  *)
(*   that P <= h / 2 on the set: the case c = 1/2.                           *)
(* - The count (SELBERG_SHORT_INTERVAL_COUNT). For h <= sqrt X,              *)
(*   abs(D log x - h) <= abs(P - h) + 44 L^2 (SAI_COUNT_DEVIATION). If       *)
(*   e h <= 88 L^2 the bound is at least X; otherwise                        *)
(*   abs(P - h) >= e h / 2 on the set: the case c = e / 2.                   *)
(* - The corollary (SELBERG_ALMOST_ALL_INTERVALS): the first theorem with    *)
(*   h = B L^2, where B is so large that C / B <= e, for the X beyond which  *)
(*   f >= B and B L^2 <= X.                                                  *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   SAI_MARKOV                  the inequality of Chebyshev for the measure *)
(*   SAI_LEVEL_MEASURABLE        the x in [a,b] with f(x) > c, for f         *)
(*                               measurable on [a,b]                         *)
(*   SAI_PRIME_FREE_MEASURABLE   the x in [a,b] without a prime in           *)
(*                               (x, x + h]                                  *)
(*   SAI_COUNT_MEASURABLE        the number of the primes in (x, x + h] as   *)
(*                               a function of x                             *)
(*   SAI_COUNT_LEVEL_MEASURABLE  the x in [a,b] where that number times      *)
(*                               log x differs from h by more than c         *)
(*   SAI_PSI_COUNT               psi(x + h) - psi(x) against the number of   *)
(*                               the primes in (x, x + h]                    *)
(*   SAI_PSI_PRIME_FREE          psi(x + h) - psi(x) when (x, x + h] has     *)
(*                               no prime                                    *)
(*   SAI_LOG_SQUARE_LOWER        log(X)^2 >= 1/4 for X >= 2                  *)
(*   SAI_POWERS_BOUND            the weight of the proper powers of primes   *)
(*                               in (x, x + h] for x in [X, 2 X]             *)
(*   SAI_INTERVAL_BOUND          a subset of [X, 2 X] has measure at most    *)
(*                               X <= K X M / h when h <= K M                *)
(*   SAI_DEVIATION_MEASURE       the measure of a set on which               *)
(*                               abs(psi(x + h) - psi(x) - h) >= c h         *)
(*   SAI_COUNT_DEVIATION         abs(D log x - h) against                    *)
(*                               abs(psi(x + h) - psi(x) - h)                *)
(*                                                                           *)
(* Needs: Extras/selberg_mean_square.ml (SELBERG_MEAN_SQUARE),               *)
(* Extras/primes_short_intervals.ml (PRIMES_SHORT_COUNT_DIFFERENCE),         *)
(* Extras/prime_gaps.ml (PRIME_POWER_SUM_INTERVAL, PG_LOG_SQRT_LARGE,        *)
(* PG_SQRT_LOG_LOWER) and, in their load, Extras/von_koch_contour.ml         *)
(* (VK_LOG_LE) and RH/rh_digit_sum_estimates.ml                              *)
(* (RH_DIGIT_SUM_SQRT_LE_SELF). Of HOL Light, all in that load:              *)
(* Library/prime.ml (prime), Examples/mangoldt.ml (mangoldt,                 *)
(* MANGOLDT_PRIMEPOW, MANGOLDT_POS_LE, LOG_2_BOUNDS), Sieve/nt.ml            *)
(* (FINITE_NUM_INTERVAL, REAL_LE_DIV_BOTH), Sieve/vaughan.ml                 *)
(* (CARD_REAL_INTERVAL), Sieve/primes.ml (FINITE_PRIMES_LE_REAL),            *)
(* Multivariate/metric.ml (REAL_BOUNDED_REAL_INTERVAL,                       *)
(* REAL_CLOSED_REAL_INTERVAL), Multivariate/misc.ml (IN_REAL_INTERVAL),      *)
(* Multivariate/transcendentals.ml (log with LOG_POS, LOG_LE, LOG_MUL,       *)
(* LOG_MONO_LE_IMP), Multivariate/realanalysis.ml (the measure and the       *)
(* integral on the real line: has_real_measure, HAS_REAL_MEASURE_MEASURE,    *)
(* REAL_MEASURE_SUBSET, REAL_MEASURE_REAL_INTERVAL,                          *)
(* REAL_MEASURABLE_REAL_INTERVAL, REAL_MEASURABLE_DIFF,                      *)
(* REAL_MEASURABLE_UNIONS, REAL_BOUNDED_SUBSET,                              *)
(* REAL_LEBESGUE_MEASURABLE_IFF_MEASURABLE, REAL_LEBESGUE_MEASURABLE_INTER,  *)
(* REAL_LEBESGUE_MEASURABLE_INTERVAL, REAL_MEASURABLE_ON_UNIV,               *)
(* REAL_MEASURABLE_ON_PREIMAGE_HALFSPACE_GT, REAL_MEASURABLE_ON_INCREASING,  *)
(* REAL_MEASURABLE_ON_SUB, REAL_MEASURABLE_ON_MUL, REAL_MEASURABLE_ON_ABS,   *)
(* REAL_CONTINUOUS_IMP_REAL_MEASURABLE_ON_CLOSED_SUBSET,                     *)
(* REAL_CONTINUOUS_ON_LOG, REAL_CONTINUOUS_ON_CONST,                         *)
(* HAS_REAL_INTEGRAL_INTEGRAL, HAS_REAL_INTEGRAL_LE,                         *)
(* HAS_REAL_INTEGRAL_RESTRICT_INTER, HAS_REAL_INTEGRAL_LMUL) and the core    *)
(* (REAL_LE_SQUARE_ABS, REAL_POW_LE2, SQRT_MONO_LE, SQRT_POW_2,              *)
(* CARD_SUBSET).                                                             *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/selberg_mean_square.ml";;
type_invention_error := false;;
needs "Extras/primes_short_intervals.ml";;
type_invention_error := false;;
needs "Extras/prime_gaps.ml";;
type_invention_error := false;;
needs "Extras/von_koch_contour.ml";;
type_invention_error := false;;
needs "RH/rh_digit_sum_estimates.ml";;
type_invention_error := false;;
needs "Library/prime.ml";;
type_invention_error := false;;
needs "Examples/mangoldt.ml";;
type_invention_error := false;;
needs "Sieve/nt.ml";;
type_invention_error := false;;
needs "Sieve/vaughan.ml";;
type_invention_error := false;;
needs "Sieve/primes.ml";;
type_invention_error := false;;
needs "Multivariate/metric.ml";;
type_invention_error := false;;
needs "Multivariate/transcendentals.ml";;
type_invention_error := false;;
needs "Multivariate/realanalysis.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The inequality of Chebyshev for the measure.                              *)
(*                                                                           *)
(* SAI_MARKOV: let E be a measurable subset of [a,b] and f a function that   *)
(* is integrable over [a,b], has no negative value there and is at least c   *)
(* on E. Then c times the measure of E is at most the integral of f over     *)
(* [a,b]. Indeed the function that is c on E and 0 elsewhere is at most f    *)
(* on [a,b], and its integral over [a,b] is c times the measure of E: the    *)
(* measure of a set is the integral of 1 over it (has_real_measure), and     *)
(* the integral of a function that vanishes outside E is the integral over   *)
(* E (HAS_REAL_INTEGRAL_RESTRICT_INTER). HAS_REAL_INTEGRAL_LE compares the   *)
(* two integrals.                                                            *)
(* ------------------------------------------------------------------------- *)

let SAI_MARKOV = prove
 (`!f E a b c.
        real_measurable E /\ E SUBSET real_interval[a,b] /\
        f real_integrable_on real_interval[a,b] /\
        (!x. a <= x /\ x <= b ==> &0 <= f x) /\
        (!x. x IN E ==> c <= f x)
        ==> c * real_measure E <= real_integral (real_interval[a,b]) f`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC HAS_REAL_INTEGRAL_LE THEN
  MAP_EVERY EXISTS_TAC
   [`\x:real. if x IN E then c * &1 else &0`; `f:real->real`;
    `real_interval[a,b]`] THEN
  ASM_REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL] THEN CONJ_TAC THENL
   [REWRITE_TAC[HAS_REAL_INTEGRAL_RESTRICT_INTER] THEN
    SUBGOAL_THEN `E INTER real_interval[a,b] = E` SUBST1_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL THEN
    REWRITE_TAC[GSYM has_real_measure; GSYM HAS_REAL_MEASURE_MEASURE] THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[REAL_MUL_RID]]);;

(* ------------------------------------------------------------------------- *)
(* Measurable sets.                                                          *)
(*                                                                           *)
(* SAI_LEVEL_MEASURABLE: if f is measurable on [a,b], the set of the x in    *)
(* [a,b] with f(x) > c is measurable. It is the intersection of [a,b] with   *)
(* the set where the function that is f on [a,b] and 0 elsewhere is greater  *)
(* than c. That set is Lebesgue measurable                                   *)
(* (REAL_MEASURABLE_ON_PREIMAGE_HALFSPACE_GT, with REAL_MEASURABLE_ON_UNIV), *)
(* so the intersection is, and a bounded Lebesgue measurable set is          *)
(* measurable (REAL_LEBESGUE_MEASURABLE_IFF_MEASURABLE).                     *)
(* SAI_PRIME_FREE_MEASURABLE: the set of the x in [a,b] for which (x, x + h] *)
(* contains no prime is measurable, for all real a, b, h. A prime p lies in  *)
(* (x, x + h] exactly if x lies in [p - h, p), so the set is [a,b] without   *)
(* the union of the sets [p - h, p] minus {p} over the primes p <= b + h,    *)
(* which are finitely many (FINITE_PRIMES_LE_REAL of Sieve/primes.ml).       *)
(* SAI_COUNT_MEASURABLE: for h >= 0 the number of the primes in (x, x + h]   *)
(* is a measurable function of x on every interval [a,b]. It is              *)
(* pi(x + h) - pi(x), where pi(y) is the number of the primes p <= y         *)
(* (PRIMES_SHORT_COUNT_DIFFERENCE of Extras/primes_short_intervals.ml), and  *)
(* both terms do not decrease (REAL_MEASURABLE_ON_INCREASING,                *)
(* REAL_MEASURABLE_ON_SUB).                                                  *)
(* SAI_COUNT_LEVEL_MEASURABLE: for a > 0 and h >= 0 the set of the x in      *)
(* [a,b] where that number times log x differs from h by more than c is      *)
(* measurable: log is continuous on [a,b], so that function of x is          *)
(* measurable there (REAL_MEASURABLE_ON_MUL, REAL_MEASURABLE_ON_SUB,         *)
(* REAL_MEASURABLE_ON_ABS), and SAI_LEVEL_MEASURABLE applies.                *)
(* ------------------------------------------------------------------------- *)

let SAI_LEVEL_MEASURABLE = prove
 (`!f a b c. f real_measurable_on real_interval[a,b]
             ==> real_measurable {x | a <= x /\ x <= b /\ c < f x}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{x | a <= x /\ x <= b /\ c < f x} =
    {x | (if x IN real_interval[a,b] then f x else &0) > c} INTER
    real_interval[a,b]`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; IN_REAL_INTERVAL;
                real_gt] THEN
    GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    POP_ASSUM MP_TAC THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (rand o rand)
    REAL_LEBESGUE_MEASURABLE_IFF_MEASURABLE o snd) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC REAL_BOUNDED_SUBSET THEN
    EXISTS_TAC `real_interval[a,b]` THEN
    REWRITE_TAC[REAL_BOUNDED_REAL_INTERVAL; INTER_SUBSET];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC REAL_LEBESGUE_MEASURABLE_INTER THEN
  REWRITE_TAC[REAL_LEBESGUE_MEASURABLE_INTERVAL] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I
    [GSYM REAL_MEASURABLE_ON_UNIV]) THEN
  REWRITE_TAC[REAL_MEASURABLE_ON_PREIMAGE_HALFSPACE_GT] THEN
  DISCH_THEN(MP_TAC o SPEC `c:real`) THEN REWRITE_TAC[]);;

let SAI_PRIME_FREE_MEASURABLE = prove
 (`!a b h. real_measurable {x | a <= x /\ x <= b /\
                               ~(?p. prime p /\ x < &p /\ &p <= x + h)}`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `{x | a <= x /\ x <= b /\ ~(?p. prime p /\ x < &p /\ &p <= x + h)} =
    real_interval[a,b] DIFF
    UNIONS (IMAGE (\p. real_interval[&p - h,&p] DIFF real_interval[&p,&p])
                  {p | prime p /\ &p <= b + h})`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_DIFF; IN_UNIONS; EXISTS_IN_IMAGE; IN_ELIM_THM;
                IN_REAL_INTERVAL] THEN
    X_GEN_TAC `x:real` THEN REWRITE_TAC[GSYM CONJ_ASSOC] THEN
    ASM_CASES_TAC `a <= x` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `x <= b` THEN ASM_REWRITE_TAC[] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
    ASM_CASES_TAC `prime p` THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_MEASURABLE_DIFF THEN
  REWRITE_TAC[REAL_MEASURABLE_REAL_INTERVAL] THEN
  MATCH_MP_TAC REAL_MEASURABLE_UNIONS THEN
  SIMP_TAC[FINITE_IMAGE; FINITE_PRIMES_LE_REAL; FORALL_IN_IMAGE;
           REAL_MEASURABLE_DIFF; REAL_MEASURABLE_REAL_INTERVAL]);;

let SAI_COUNT_MEASURABLE = prove
 (`!a b h. &0 <= h
           ==> (\x. &(CARD {p | prime p /\ x < &p /\ &p <= x + h}))
               real_measurable_on real_interval[a,b]`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[PRIMES_SHORT_COUNT_DIFFERENCE; REAL_LE_ADDR] THEN
  MATCH_MP_TAC REAL_MEASURABLE_ON_SUB THEN CONJ_TAC THEN
  MATCH_MP_TAC REAL_MEASURABLE_ON_INCREASING THEN
  REWRITE_TAC[REAL_OF_NUM_LE] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CARD_SUBSET THEN
  REWRITE_TAC[FINITE_PRIMES_LE_REAL; SUBSET; IN_ELIM_THM] THEN
  GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let SAI_COUNT_LEVEL_MEASURABLE = prove
 (`!a b h c. &0 < a /\ &0 <= h
             ==> real_measurable
                  {x | a <= x /\ x <= b /\
                       c < abs(&(CARD {p | prime p /\ x < &p /\ &p <= x + h}) *
                               log x - h)}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\x. abs(&(CARD {p | prime p /\ x < &p /\ &p <= x + h}) * log x - h)`;
    `a:real`; `b:real`; `c:real`] SAI_LEVEL_MEASURABLE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC REAL_MEASURABLE_ON_ABS THEN
  MATCH_MP_TAC REAL_MEASURABLE_ON_SUB THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_MEASURABLE_ON_MUL THEN
    ASM_SIMP_TAC[SAI_COUNT_MEASURABLE; ETA_AX];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_CONTINUOUS_IMP_REAL_MEASURABLE_ON_CLOSED_SUBSET THEN
  REWRITE_TAC[REAL_CLOSED_REAL_INTERVAL; REAL_CONTINUOUS_ON_CONST] THEN
  MATCH_MP_TAC REAL_CONTINUOUS_ON_LOG THEN
  REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The sum of mangoldt over (x, x + h] against the number of the primes      *)
(* there.                                                                    *)
(*                                                                           *)
(* SAI_PSI_COUNT: for x >= 1 and h >= 0, with D the number of the primes in  *)
(* (x, x + h] and P the sum of mangoldt over the n in (x, x + h],            *)
(*     D log x <= P <= D log(x + h)                                          *)
(*                     + log(x + h) (log(x + h) / log 2) (h / sqrt x + 1).   *)
(* P is the sum of log p over the primes p of the interval, which lies       *)
(* between D log x and D log(x + h), and the sum of                          *)
(* mangoldt n - (log n if n is prime, 0 if not) over the n of the interval.  *)
(* That sum has no negative term (MANGOLDT_PRIMEPOW, MANGOLDT_POS_LE), and   *)
(* PRIME_POWER_SUM_INTERVAL of Extras/prime_gaps.ml bounds it: only the      *)
(* proper powers of primes contribute.                                       *)
(* SAI_PSI_PRIME_FREE: the case D = 0. If (x, x + h] contains no prime, then *)
(* P is at most log(x + h) (log(x + h) / log 2) (h / sqrt x + 1).            *)
(* ------------------------------------------------------------------------- *)

let SAI_PSI_COUNT = prove
 (`!x h. &1 <= x /\ &0 <= h
         ==> &(CARD {p | prime p /\ x < &p /\ &p <= x + h}) * log x
             <= sum {n | x < &n /\ &n <= x + h} mangoldt /\
             sum {n | x < &n /\ &n <= x + h} mangoldt
             <= &(CARD {p | prime p /\ x < &p /\ &p <= x + h}) * log(x + h) +
                log(x + h) * (log(x + h) / log(&2)) * (h / sqrt x + &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `Q = {n:num | x < &n /\ &n <= x + h}` THEN
  SUBGOAL_THEN `FINITE(Q:num->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN REWRITE_TAC[FINITE_NUM_INTERVAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{p | prime p /\ x < &p /\ &p <= x + h} = {n | n IN Q /\ prime n}`
  SUBST1_TAC THENL
   [EXPAND_TAC "Q" THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {n:num | n IN Q /\ prime n}` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `sum (Q:num->bool) mangoldt =
    sum Q (\n. mangoldt n - (if prime n then log(&n) else &0)) +
    sum {n | n IN Q /\ prime n} (\n. log(&n))`
  SUBST1_TAC THENL
   [REWRITE_TAC[SUM_RESTRICT_SET] THEN ASM_SIMP_TAC[GSYM SUM_ADD] THEN
    MATCH_MP_TAC SUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= sum (Q:num->bool)
            (\n. mangoldt n - (if prime n then log(&n) else &0)) /\
    sum (Q:num->bool) (\n. mangoldt n - (if prime n then log(&n) else &0))
    <= log(x + h) * (log(x + h) / log(&2)) * (h / sqrt x + &1)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SUM_POS_LE THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `n:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THEN REWRITE_TAC[REAL_SUB_RZERO; MANGOLDT_POS_LE] THEN
      MP_TAC(SPECL [`n:num`; `1`] MANGOLDT_PRIMEPOW) THEN
      ASM_REWRITE_TAC[EXP_1; ARITH] THEN REAL_ARITH_TAC;
      MP_TAC(SPECL [`x:real`; `x + h:real`] PRIME_POWER_SUM_INTERVAL) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[REAL_ARITH `(x + h) - x = h`]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&(CARD {n:num | n IN Q /\ prime n}) * log x
    <= sum {n | n IN Q /\ prime n} (\n. log(&n)) /\
    sum {n | n IN Q /\ prime n} (\n. log(&n))
    <= &(CARD {n:num | n IN Q /\ prime n}) * log(x + h)`
  MP_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
  ASM_SIMP_TAC[GSYM SUM_CONST] THEN CONJ_TAC THEN MATCH_MP_TAC SUM_LE THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN EXPAND_TAC "Q" THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC);;

let SAI_PSI_PRIME_FREE = prove
 (`!x h. &1 <= x /\ &0 <= h /\ ~(?p. prime p /\ x < &p /\ &p <= x + h)
         ==> sum {n | x < &n /\ &n <= x + h} mangoldt
             <= log(x + h) * (log(x + h) / log(&2)) * (h / sqrt x + &1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`x:real`; `h:real`] SAI_PSI_COUNT) THEN
  SUBGOAL_THEN `{p | prime p /\ x < &p /\ &p <= x + h} = {}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ASM_REWRITE_TAC[CARD_CLAUSES] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Inequalities. Let X >= 2 and write L = log X.                             *)
(*                                                                           *)
(* SAI_LOG_SQUARE_LOWER: L^2 >= 1/4, as L >= log 2 >= 1/2 (PG_SQRT_LOG_LOWER *)
(* of Extras/prime_gaps.ml).                                                 *)
(* SAI_POWERS_BOUND: for X <= x <= 2 X and 0 <= h <= X the bound of          *)
(* SAI_PSI_COUNT for the proper powers of primes is at most                  *)
(* 18 L^2 (h / sqrt X + 1). Here x + h <= 3 X <= X^3 gives                   *)
(* 0 <= log(x + h) <= 3 L (VK_LOG_LE of Extras/von_koch_contour.ml);         *)
(* log 2 >= 1/2 (LOG_2_BOUNDS) gives log(x + h) / log 2 <= 6 L; and          *)
(* sqrt x >= sqrt X gives h / sqrt x <= h / sqrt X (REAL_LE_DIV_BOTH of      *)
(* Sieve/nt.ml).                                                             *)
(* SAI_INTERVAL_BOUND: a measurable subset E of [X, 2 X] has measure at most *)
(* X, and X <= K X M / h as soon as 0 < h <= K M. (The bounds of the         *)
(* theorems say nothing when h is at most a multiple of L^2: this is the     *)
(* case M = L^2.)                                                            *)
(* ------------------------------------------------------------------------- *)

let SAI_LOG_SQUARE_LOWER = prove
 (`!X. &2 <= X ==> &1 / &4 <= log X pow 2`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `X:real` PG_SQRT_LOG_LOWER) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`log X - &1 / &2`; `log X + &1 / &2`] REAL_LE_MUL) THEN
  ASM_REAL_ARITH_TAC);;

let SAI_POWERS_BOUND = prove
 (`!X x h. &2 <= X /\ X <= x /\ x <= &2 * X /\ &0 <= h /\ h <= X
           ==> log(x + h) * (log(x + h) / log(&2)) * (h / sqrt x + &1)
               <= &18 * log X pow 2 * (h / sqrt X + &1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `X:real` PG_SQRT_LOG_LOWER) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN STRIP_ASSUME_TAC LOG_2_BOUNDS THEN
  SUBGOAL_THEN `&0 <= log(x + h) /\ log(x + h) <= &3 * log X`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC VK_LOG_LE THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`X - &2`; `(X + &1) pow 2`] REAL_LE_MUL) THEN
    REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= log(x + h) / log(&2) /\
                log(x + h) / log(&2) <= &6 * log X`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`&6 * log X`; `&1 / &2`; `log(&2)`] REAL_LE_LMUL) THEN
    ASM_SIMP_TAC[REAL_LE_DIV; REAL_LE_LDIV_EQ;
                 REAL_ARITH `&1 / &2 <= l ==> &0 < l /\ &0 <= l`] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= h / sqrt x /\ h / sqrt x <= h / sqrt X`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `sqrt X <= sqrt x` ASSUME_TAC THENL
     [MATCH_MP_TAC SQRT_MONO_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV; MATCH_MP_TAC REAL_LE_DIV_BOTH] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `(&3 * log X) * (&6 * log X) * (h / sqrt X + &1)` THEN
  CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  REPEAT(MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC) THEN
  ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_ADD; REAL_POS; REAL_LE_RADD]);;

let SAI_INTERVAL_BOUND = prove
 (`!E X M h K. real_measurable E /\ E SUBSET real_interval[X,&2 * X] /\
               &0 <= X /\ &0 < h /\ h <= K * M
               ==> real_measure E <= K * X * M / h`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `X:real` THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`E:real->bool`; `real_interval[X,&2 * X]`]
      REAL_MEASURE_SUBSET) THEN
    ASM_REWRITE_TAC[REAL_MEASURABLE_REAL_INTERVAL;
                    REAL_MEASURE_REAL_INTERVAL] THEN
    ASM_REAL_ARITH_TAC;
    REWRITE_TAC[REAL_ARITH `K * X * M / h = (X * K * M) / h`] THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* From the mean square to the measure of the set of large deviations.       *)
(*                                                                           *)
(* SAI_DEVIATION_MEASURE: there is a constant C >= 0 such that for X >= 2,   *)
(* log(X)^2 <= h <= X and c > 0 every measurable subset E of [X, 2 X] on     *)
(* which                                                                     *)
(*     abs(psi(x + h) - psi(x) - h) >= c h                                   *)
(* has measure at most C X log(X)^2 / (c^2 h). Here psi(x + h) - psi(x) is   *)
(* the sum of mangoldt over the n in (x, x + h].                             *)
(* Let C1 be a constant of SELBERG_MEAN_SQUARE of                            *)
(* Extras/selberg_mean_square.ml: for log(X)^2 <= h <= X the integral over   *)
(* [X, 2 X] of (psi(x + h) - psi(x) - h)^2 exists and is at most             *)
(*     C1 h X log(2 X / h)^2.                                                *)
(* With L = log X: L^2 >= 1/4, so h >= 1/4 and 2 <= 2 X / h <= 8 X <= X^4,   *)
(* which gives 0 <= log(2 X / h) <= 4 L (VK_LOG_LE). So the integral is at   *)
(* most 16 abs(C1) h X L^2. On E the integrand is at least (c h)^2, and the  *)
(* inequality of Chebyshev (SAI_MARKOV) gives                                *)
(*     (c h)^2 measure(E) <= 16 abs(C1) h X L^2.                             *)
(* ------------------------------------------------------------------------- *)

let SAI_DEVIATION_MEASURE = prove
 (`?C. &0 <= C /\
       !X h c E.
          &2 <= X /\ log X pow 2 <= h /\ h <= X /\ &0 < c /\
          real_measurable E /\ E SUBSET real_interval[X,&2 * X] /\
          (!x. x IN E
               ==> c * h <= abs(sum {n | x < &n /\ &n <= x + h} mangoldt - h))
          ==> real_measure E <= C * X * log X pow 2 / (c pow 2 * h)`,
  X_CHOOSE_TAC `C1:real` SELBERG_MEAN_SQUARE THEN
  EXISTS_TAC `&16 * abs C1` THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `X:real` SAI_LOG_SQUARE_LOWER) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `&0 < h /\ &0 < X` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `h:real`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\x. (sum {n | x < &n /\ &n <= x + h} mangoldt - h) pow 2`;
    `E:real->bool`; `X:real`; `&2 * X`; `(c * h) pow 2`] SAI_MARKOV) THEN
  ASM_REWRITE_TAC[REAL_LE_POW_2] THEN ANTS_TAC THENL
   [X_GEN_TAC `x:real` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM REAL_LE_SQUARE_ABS] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:real`) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`c:real`; `h:real`] REAL_LE_MUL) THEN ASM_REAL_ARITH_TAC;
    DISCH_TAC] THEN
  SUBGOAL_THEN `&0 <= log(&2 * X / h) /\ log(&2 * X / h) <= &4 * log X`
  MP_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC LOG_POS THEN
      MATCH_MP_TAC(REAL_ARITH `&1 <= y ==> &1 <= &2 * y`) THEN
      ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC VK_LOG_LE THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_ARITH `&2 * X / h = (&2 * X) / h`] THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_LE_LDIV_EQ;
                 REAL_ARITH `&0 < X ==> &0 < &2 * X`] THEN
    MP_TAC(SPECL [`3`; `&2`; `X:real`] REAL_POW_LE2) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN DISCH_TAC THEN
    MP_TAC(SPECL [`&8`; `X pow 3`; `&1 / &4`; `h:real`] REAL_LE_MUL2) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`X:real`; `&8 * &1 / &4`; `X pow 3 * h`] REAL_LE_LMUL) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `G = log(&2 * X / h)` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`2`; `G:real`; `&4 * log X`] REAL_POW_LE2) THEN
  ASM_REWRITE_TAC[REAL_ARITH `(&4 * l) pow 2 = &16 * l pow 2`] THEN
  DISCH_TAC THEN
  ABBREV_TAC `P = h * X * G pow 2` THEN
  SUBGOAL_THEN `&0 <= P /\ P <= h * X * &16 * log X pow 2`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`C1:real`; `abs C1`; `P:real`] REAL_LE_RMUL) THEN
  MP_TAC(SPECL [`abs C1`; `P:real`; `h * X * &16 * log X pow 2`]
    REAL_LE_LMUL) THEN
  ASM_REWRITE_TAC[REAL_ABS_POS; REAL_ARITH `x <= abs x`] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `h * (real_measure E * (c pow 2 * h))
    <= h * ((&16 * abs C1) * X * log X pow 2)`
  MP_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LMUL_EQ] THEN
  REWRITE_TAC[REAL_ARITH `C * X * M / d = (C * X * M) / d`] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_LT_MUL; REAL_POW_LT]);;

(* ------------------------------------------------------------------------- *)
(* The intervals without a prime.                                            *)
(*                                                                           *)
(* SELBERG_PRIME_FREE_MEASURE. Let C be a constant of SAI_DEVIATION_MEASURE  *)
(* and X0 a bound with 72 log(X)^2 <= sqrt X for X >= X0 (PG_LOG_SQRT_LARGE  *)
(* of Extras/prime_gaps.ml); the constant 4 C + 72 + 4 abs(X0) serves. Let   *)
(* X >= 2, 0 < h <= X, L = log X, and let E be the set of the x in [X, 2 X]  *)
(* for which (x, x + h] contains no prime: it is measurable                  *)
(* (SAI_PRIME_FREE_MEASURABLE). Three cases.                                 *)
(* - h <= 72 L^2: the bound is at least X (SAI_INTERVAL_BOUND).              *)
(* - X < X0: then h <= X < abs(X0) <= 4 abs(X0) L^2, and again the bound is  *)
(*   at least X.                                                             *)
(* - h > 72 L^2 and X >= X0, so that 72 L^2 <= sqrt X. For x in E the sum    *)
(*   of mangoldt over (x, x + h] is at most 18 L^2 (h / sqrt X + 1)          *)
(*   (SAI_PSI_PRIME_FREE, SAI_POWERS_BOUND), and that is at most             *)
(*   h / 4 + h / 4. So abs(psi(x + h) - psi(x) - h) >= h / 2 on E, and       *)
(*   SAI_DEVIATION_MEASURE with c = 1/2 gives the measure at most            *)
(*   4 C X L^2 / h.                                                          *)
(* ------------------------------------------------------------------------- *)

let SELBERG_PRIME_FREE_MEASURE = prove
 (`?C. !X h. &2 <= X /\ &0 < h /\ h <= X
             ==> real_measurable
                  {x | X <= x /\ x <= &2 * X /\
                       ~(?p. prime p /\ x < &p /\ &p <= x + h)} /\
                 real_measure
                  {x | X <= x /\ x <= &2 * X /\
                       ~(?p. prime p /\ x < &p /\ &p <= x + h)}
                 <= C * X * log X pow 2 / h`,
  X_CHOOSE_THEN `C:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dev"))
    SAI_DEVIATION_MEASURE THEN
  X_CHOOSE_THEN `X0:real` (LABEL_TAC "large")
    (SPEC `&72` PG_LOG_SQRT_LARGE) THEN
  EXISTS_TAC `&4 * C + &72 + &4 * abs X0` THEN
  MAP_EVERY X_GEN_TAC [`X:real`; `h:real`] THEN STRIP_TAC THEN
  REWRITE_TAC[SAI_PRIME_FREE_MEASURABLE] THEN
  ABBREV_TAC
   `E = {x | X <= x /\ x <= &2 * X /\
             ~(?p. prime p /\ x < &p /\ &p <= x + h)}` THEN
  SUBGOAL_THEN `real_measurable E /\ E SUBSET real_interval[X,&2 * X]`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN
    REWRITE_TAC[SAI_PRIME_FREE_MEASURABLE; SUBSET; IN_ELIM_THM;
                IN_REAL_INTERVAL] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC `X:real` PG_SQRT_LOG_LOWER) THEN
  MP_TAC(SPEC `X:real` SAI_LOG_SQUARE_LOWER) THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= X * log X pow 2 / h` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`C:real`; `X * log X pow 2 / h`] REAL_LE_MUL) THEN
  MP_TAC(SPECL [`abs X0`; `X * log X pow 2 / h`] REAL_LE_MUL) THEN
  ASM_REWRITE_TAC[REAL_ABS_POS] THEN REPEAT DISCH_TAC THEN
  ASM_CASES_TAC `h <= &72 * log X pow 2` THENL
   [MP_TAC(SPECL [`E:real->bool`; `X:real`; `log X pow 2`; `h:real`; `&72`]
      SAI_INTERVAL_BOUND) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_CASES_TAC `X0 <= X` THENL
   [ALL_TAC;
    MP_TAC(SPECL [`E:real->bool`; `X:real`; `log X pow 2`; `h:real`;
                  `&4 * abs X0`] SAI_INTERVAL_BOUND) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`abs X0`; `&1`; `&4 * log X pow 2`] REAL_LE_LMUL) THEN
      ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC]] THEN
  REMOVE_THEN "large" (MP_TAC o SPEC `X:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  USE_THEN "dev" (MP_TAC o SPECL
   [`X:real`; `h:real`; `&1 / &2`; `E:real->bool`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `x:real` THEN EXPAND_TAC "E" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`x:real`; `h:real`] SAI_PSI_PRIME_FREE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`X:real`; `x:real`; `h:real`] SAI_POWERS_BOUND) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(&18 * log X pow 2 * h) / sqrt X <= h / &4` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&1 <= s ==> &0 < s`] THEN
      MP_TAC(SPECL [`h:real`; `&72 * log X pow 2`; `sqrt X`]
        REAL_LE_LMUL) THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `X * log X pow 2 / ((&1 / &2) pow 2 * h) = &4 * X * log X pow 2 / h`
  SUBST1_TAC THENL
   [REWRITE_TAC[real_div; REAL_INV_MUL] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The number of the primes in (x, x + h].                                   *)
(*                                                                           *)
(* SAI_COUNT_DEVIATION: for X >= 2, X <= x <= 2 X and 0 <= h <= sqrt X, with *)
(* D the number of the primes in (x, x + h], P the sum of mangoldt over      *)
(* the n in (x, x + h] and L = log X,                                        *)
(*     abs(D log x - h) <= abs(P - h) + 44 L^2.                              *)
(* By SAI_PSI_COUNT, D log x <= P <= D log(x + h) + Q, where Q is at most    *)
(* 18 L^2 (h / sqrt X + 1) <= 36 L^2 (SAI_POWERS_BOUND; h <= sqrt X <= X by  *)
(* RH_DIGIT_SUM_SQRT_LE_SELF of RH/rh_digit_sum_estimates.ml). And           *)
(* log(x + h) = log x + log(1 + h / x) <= log x + h / x (LOG_LE), while      *)
(* D <= h + 1 (CARD_REAL_INTERVAL of Sieve/vaughan.ml counts the natural     *)
(* numbers in (x, x + h]), so that                                           *)
(*     D h / x <= (h + 1) h / x <= (X + sqrt X) / X <= 2 <= 8 L^2.           *)
(*                                                                           *)
(* SELBERG_SHORT_INTERVAL_COUNT. Let C be a constant of                      *)
(* SAI_DEVIATION_MEASURE; the constant 4 C + 88 serves. Let X >= 2,          *)
(* 0 < h <= sqrt X, 0 < e <= 1, L = log X, and let E be the set of the x in  *)
(* [X, 2 X] with abs(D log x - h) > e h: it is measurable                    *)
(* (SAI_COUNT_LEVEL_MEASURABLE). Two cases.                                  *)
(* - e h <= 88 L^2: then e^2 h <= e h <= 88 L^2, as e <= 1, and the bound    *)
(*   is at least X (SAI_INTERVAL_BOUND).                                     *)
(* - e h > 88 L^2: then h >= e h > L^2 and h <= sqrt X <= X. For x in E,     *)
(*   e h < abs(D log x - h) <= abs(P - h) + 44 L^2 < abs(P - h) + e h / 2,   *)
(*   so abs(P - h) >= (e / 2) h, and SAI_DEVIATION_MEASURE with c = e / 2    *)
(*   gives the measure at most 4 C X L^2 / (e^2 h).                          *)
(* ------------------------------------------------------------------------- *)

let SAI_COUNT_DEVIATION = prove
 (`!X x h. &2 <= X /\ X <= x /\ x <= &2 * X /\ &0 <= h /\ h <= sqrt X
           ==> abs(&(CARD {p | prime p /\ x < &p /\ &p <= x + h}) * log x - h)
               <= abs(sum {n | x < &n /\ &n <= x + h} mangoldt - h) +
                  &44 * log X pow 2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `X:real` PG_SQRT_LOG_LOWER) THEN
  MP_TAC(SPEC `X:real` SAI_LOG_SQUARE_LOWER) THEN
  MP_TAC(SPEC `X:real` RH_DIGIT_SUM_SQRT_LE_SELF) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REPEAT STRIP_TAC] THEN
  SUBGOAL_THEN `sqrt X pow 2 = X /\ &0 < x` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC SQRT_POW_2; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`x:real`; `h:real`] SAI_PSI_COUNT) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`X:real`; `x:real`; `h:real`] SAI_POWERS_BOUND) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `&(CARD {p | prime p /\ x < &p /\ &p <= x + h}) <= h + &1`
  MP_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `&(CARD {t | x < &t /\ &t <= x + h})` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LE] THEN MATCH_MP_TAC CARD_SUBSET THEN
      REWRITE_TAC[FINITE_NUM_INTERVAL; SUBSET; IN_ELIM_THM] THEN
      SIMP_TAC[];
      MP_TAC(SPECL [`x:real`; `x + h:real`] CARD_REAL_INTERVAL) THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPEC `CARD {p | prime p /\ x < &p /\ &p <= x + h}` REAL_POS) THEN
  ABBREV_TAC `d = &(CARD {p | prime p /\ x < &p /\ &p <= x + h})` THEN
  ABBREV_TAC `w = sum {n | x < &n /\ &n <= x + h} mangoldt` THEN
  ABBREV_TAC
   `q = log(x + h) * (log(x + h) / log(&2)) * (h / sqrt x + &1)` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `log(x + h) <= log x + h / x` ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= h / x` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `x + h = x * (&1 + h / x)` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < x` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    ASM_SIMP_TAC[LOG_MUL; REAL_ARITH `&0 <= y ==> &0 < &1 + y`;
                 REAL_LE_LADD; LOG_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `d * h / x <= &2` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `(h + &1) * h / x` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[REAL_ARITH `(h + &1) * h / x = ((h + &1) * h) / x`] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    MP_TAC(SPECL [`h:real`; `sqrt X`; `h:real`; `sqrt X`] REAL_LE_MUL2) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `h / sqrt X <= &1` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&1 <= s ==> &0 < s`] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`d:real`; `log(x + h)`; `log x + h / x`] REAL_LE_LMUL) THEN
  MP_TAC(SPECL [`&18 * log X pow 2`; `h / sqrt X`; `&1`] REAL_LE_LMUL) THEN
  ASM_REAL_ARITH_TAC);;

let SELBERG_SHORT_INTERVAL_COUNT = prove
 (`?C. !X h e. &2 <= X /\ &0 < h /\ h <= sqrt X /\ &0 < e /\ e <= &1
               ==> real_measurable
                    {x | X <= x /\ x <= &2 * X /\
                         e * h < abs(&(CARD {p | prime p /\ x < &p /\
                                                 &p <= x + h}) *
                                     log x - h)} /\
                   real_measure
                    {x | X <= x /\ x <= &2 * X /\
                         e * h < abs(&(CARD {p | prime p /\ x < &p /\
                                                 &p <= x + h}) *
                                     log x - h)}
                   <= C * X * log X pow 2 / (e pow 2 * h)`,
  X_CHOOSE_THEN `C:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dev"))
    SAI_DEVIATION_MEASURE THEN
  EXISTS_TAC `&4 * C + &88` THEN
  MAP_EVERY X_GEN_TAC [`X:real`; `h:real`; `e:real`] THEN STRIP_TAC THEN
  ABBREV_TAC
   `E = {x | X <= x /\ x <= &2 * X /\
             e * h < abs(&(CARD {p | prime p /\ x < &p /\ &p <= x + h}) *
                         log x - h)}` THEN
  SUBGOAL_THEN `real_measurable E /\ E SUBSET real_interval[X,&2 * X]`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN CONJ_TAC THENL
     [MATCH_MP_TAC SAI_COUNT_LEVEL_MEASURABLE THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_REAL_INTERVAL] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `X:real` SAI_LOG_SQUARE_LOWER) THEN
  MP_TAC(SPEC `X:real` RH_DIGIT_SUM_SQRT_LE_SELF) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REPEAT DISCH_TAC] THEN
  SUBGOAL_THEN `&0 < e pow 2 * h /\ e pow 2 * h <= e * h /\ e * h <= h`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`e:real`; `&1`; `h:real`] REAL_LE_RMUL) THEN
    MP_TAC(SPECL [`e:real`; `&1`; `e * h`] REAL_LE_RMUL) THEN
    MP_TAC(SPECL [`e:real`; `h:real`] REAL_LT_MUL) THEN
    MP_TAC(SPECL [`e:real`; `e * h`] REAL_LT_MUL) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= X * log X pow 2 / (e pow 2 * h)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`C:real`; `X * log X pow 2 / (e pow 2 * h)`]
    REAL_LE_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_CASES_TAC `e * h <= &88 * log X pow 2` THENL
   [MP_TAC(SPECL [`E:real->bool`; `X:real`; `log X pow 2`; `e pow 2 * h`;
                  `&88`] SAI_INTERVAL_BOUND) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  USE_THEN "dev" (MP_TAC o SPECL
   [`X:real`; `h:real`; `e / &2`; `E:real->bool`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `x:real` THEN EXPAND_TAC "E" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`X:real`; `x:real`; `h:real`] SAI_COUNT_DEVIATION) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH
     `e * h < b /\ ~(e * h <= &88 * l)
      ==> b <= c + &44 * l ==> e / &2 * h <= c`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `X * log X pow 2 / ((e / &2) pow 2 * h) =
    &4 * X * log X pow 2 / (e pow 2 * h)`
  SUBST1_TAC THENL
   [REWRITE_TAC[real_div; REAL_POW_MUL; REAL_INV_MUL] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The corollary for a function f that tends to infinity.                    *)
(*                                                                           *)
(* SELBERG_ALMOST_ALL_INTERVALS. Let f(x) >= B for all x beyond some x0,     *)
(* for every B, and let e > 0. Let C be a constant of                        *)
(* SELBERG_PRIME_FREE_MEASURE and B = (abs(C) + 1) / e, so that B > 0 and    *)
(* C <= e B; let x0 be such that f(x) >= B for x >= x0, and X1 such that     *)
(* X >= 2 and B log(X)^2 <= sqrt X for X >= X1 (PG_LOG_SQRT_LARGE). For      *)
(* X >= max x0 X1 put h = B log(X)^2, so that 0 < h <= sqrt X <= X, and let  *)
(* E be the set of the x in [X, 2 X] for which (x, x + h] contains no        *)
(* prime. Its measure is at most C X log(X)^2 / h = C X / B <= e X. For x    *)
(* in [X, 2 X] outside E there is a prime in (x, x + h], and                 *)
(* h = B log(X)^2 <= f(x) log(x)^2, as x >= X >= x0 and                      *)
(* 0 <= log X <= log x.                                                      *)
(* ------------------------------------------------------------------------- *)

let SELBERG_ALMOST_ALL_INTERVALS = prove
 (`!f. (!B. ?x0. !x. x0 <= x ==> B <= f x)
       ==> !e. &0 < e
               ==> ?X0. !X. X0 <= X
                            ==> ?E. real_measurable E /\
                                    real_measure E <= e * X /\
                                    !x. X <= x /\ x <= &2 * X /\ ~(x IN E)
                                        ==> ?p. prime p /\ x < &p /\
                                                &p <= x + f x * log x pow 2`,
  GEN_TAC THEN DISCH_THEN(LABEL_TAC "large") THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  X_CHOOSE_THEN `C:real` (LABEL_TAC "free") SELBERG_PRIME_FREE_MEASURE THEN
  ABBREV_TAC `B = (abs C + &1) / e` THEN
  SUBGOAL_THEN `&0 < B /\ C <= e * B` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_DIV_LMUL; REAL_LT_IMP_NZ] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  USE_THEN "large" (X_CHOOSE_THEN `x0:real` (LABEL_TAC "big") o
    SPEC `B:real`) THEN
  X_CHOOSE_THEN `X1:real` (LABEL_TAC "sqrt")
    (SPEC `B:real` PG_LOG_SQRT_LARGE) THEN
  EXISTS_TAC `max x0 X1` THEN X_GEN_TAC `X:real` THEN
  REWRITE_TAC[REAL_MAX_LE] THEN STRIP_TAC THEN
  REMOVE_THEN "sqrt" (MP_TAC o SPEC `X:real`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC `X:real` PG_SQRT_LOG_LOWER) THEN
  MP_TAC(SPEC `X:real` SAI_LOG_SQUARE_LOWER) THEN
  MP_TAC(SPEC `X:real` RH_DIGIT_SUM_SQRT_LE_SELF) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REPEAT STRIP_TAC] THEN
  SUBGOAL_THEN `&0 < B * log X pow 2 /\ B * log X pow 2 <= X`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC REAL_LT_MUL; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC
   `{x | X <= x /\ x <= &2 * X /\
         ~(?p. prime p /\ x < &p /\ &p <= x + B * log X pow 2)}` THEN
  REMOVE_THEN "free" (MP_TAC o SPECL [`X:real`; `B * log X pow 2`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
     (REAL_ARITH `m <= a ==> a <= b ==> m <= b`)) THEN
    REWRITE_TAC[REAL_ARITH `C * X * M / d = (C * X * M) / d`] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    MP_TAC(SPECL [`C:real`; `e * B`; `X * log X pow 2`] REAL_LE_RMUL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  X_GEN_TAC `x:real` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?p. prime p /\ x < &p /\ &p <= x + B * log X pow 2`
  MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
   (REAL_ARITH `p <= x + a ==> a <= b ==> p <= x + b`)) THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    USE_THEN "big" MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_POW_LE2 THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC]);;

prioritize_real();;
prioritize_num();;
