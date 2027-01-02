(* ========================================================================= *)
(* The gaps between consecutive primes after Selberg: by the Riemann         *)
(* hypothesis the gaps of length at least h that begin at the primes p <= x  *)
(* add up to O(x log(x)^2 / h), the squares of the gaps that begin there add *)
(* up to O(x log(x)^3), and there is a prime between n^2 and (n + 1)^2 for   *)
(* all n <= N but O(log(N)^3) of them.                                       *)
(*                                                                           *)
(*   SELBERG_LARGE_GAPS                                                      *)
(*     |- ?C. !x h. &2 <= x /\ &0 < h                                        *)
(*                  ==> sum {p | prime p /\ &p <= x /\                       *)
(*                               h <= &(minimal q. prime q /\ p < q) - &p}   *)
(*                          (\p. &(minimal q. prime q /\ p < q) - &p)        *)
(*                      <= C * x * log x pow 2 / h                           *)
(*   PRIME_GAPS_SQUARE_SUM                                                   *)
(*     |- ?C. !x. &2 <= x                                                    *)
(*                ==> sum {p | prime p /\ &p <= x}                           *)
(*                        (\p. (&(minimal q. prime q /\ p < q) - &p) pow 2)  *)
(*                    <= C * x * log x pow 3                                 *)
(*   LEGENDRE_ALMOST_ALL                                                     *)
(*     |- ?C. !N. 1 <= N                                                     *)
(*                ==> &(CARD {n | 1 <= n /\ n <= N /\                        *)
(*                                ~(?p. prime p /\ n EXP 2 < p /\            *)
(*                                      p < (n + 1) EXP 2)})                 *)
(*                    <= C * log(&N) pow 3                                   *)
(*                                                                           *)
(* In the usual notation, with p' the least prime above p. There are         *)
(* constants C such that                                                     *)
(*   for all real x >= 2 and h > 0 the gaps p' - p >= h that begin at a      *)
(*   prime p <= x add up to at most C x log(x)^2 / h;                        *)
(*   for all real x >= 2 the squares (p' - p)^2 of the gaps that begin at    *)
(*   the primes p <= x add up to at most C x log(x)^3;                       *)
(*   for every natural number N >= 1 at most C log(N)^3 of the n with        *)
(*   1 <= n <= N have no prime between n^2 and (n + 1)^2.                    *)
(* The first statement says that long gaps are rare: the gaps p' - p >= h    *)
(* with p <= x are at most C x log(x)^2 / h^2 in number. (For h up to a      *)
(* multiple of log(x)^2 it says nothing: all gaps that begin at the primes   *)
(* p <= x add up to less than 2 x.) The third is about the conjecture of     *)
(* Legendre, that there is a prime between n^2 and (n + 1)^2 for every       *)
(* n >= 1, which is not known: it holds for all n up to N but C log(N)^3 of  *)
(* them. (The bound C sqrt(p) log(p) for a single gap,                       *)
(* CRAMER_CONSECUTIVE_PRIMES of Extras/prime_gaps.ml, says nothing between   *)
(* consecutive squares.)                                                     *)
(*                                                                           *)
(* These are consequences of the theorem of A. Selberg (1943) on the         *)
(* intervals without a prime, SELBERG_PRIME_FREE_MEASURE of                  *)
(* Extras/primes_almost_all_intervals.ml: for X >= 2 and 0 < h <= X the x in *)
(* [X, 2 X] for which (x, x + h] contains no prime form a set of measure at  *)
(* most C X log(X)^2 / h. Selberg's own theorem on the gaps, which is not    *)
(* proved here, is for the sum of the (p' - p)^2 / p over the primes p <= x, *)
(* which is O(log(x)^3). What is proved here is the sum without the weight   *)
(* 1 / p, O(x log(x)^3), which is a little weaker: as p <= x, Selberg's      *)
(* bound gives it at once, and it gives the sum with the weight only as      *)
(* O(log(x)^4). (The argument of this file, block by block, would give the   *)
(* sum with the weight as O(log(x)^4) too.) For the squares of the gaps      *)
(* under the Riemann hypothesis see also H. Cramer, "On the order of         *)
(* magnitude of the difference between consecutive prime numbers", Acta      *)
(* Arithmetica 2 (1936), 23-46. For Legendre's conjecture the number         *)
(* C log(N)^3 of the exceptions is what this argument gives, with no claim   *)
(* that it is the best that is known. The Riemann hypothesis is a theorem of *)
(* this repository (RH_MAIN_RIEMANN_HYPOTHESIS, RH/riemann_hypothesis.ml),   *)
(* so the statements have no hypothesis; the proofs of this file use it      *)
(* through SELBERG_PRIME_FREE_MEASURE alone. The constants are only said to  *)
(* exist. In the statements:                                                 *)
(*                                                                           *)
(* - x and h are real numbers, N, n, p, q are natural numbers, & embeds the  *)
(*   natural numbers in the reals and log is the natural logarithm.          *)
(* - minimal q. prime q /\ p < q is the least prime above p: minimal is the  *)
(*   binder of HOL Light for the least natural number with a property, and   *)
(*   there is a prime above every p (PGS_NEXT_PRIME). The gap that begins at *)
(*   p is &(minimal q. prime q /\ p < q) - &p, a real number. (HOL Light has *)
(*   no constant for the n-th prime. CRAMER_CONSECUTIVE_PRIMES says          *)
(*   "consecutive" with two primes and no prime between them; a sum over the *)
(*   gaps needs the next prime as a function of p.)                          *)
(* - sum s f is the sum of f over the set s. The sets of the statements are  *)
(*   finite: the primes p <= x, and in the first statement those of them     *)
(*   whose gap is at least h. CARD is the number of the elements of a finite *)
(*   set.                                                                    *)
(* - "No prime between n^2 and (n + 1)^2" is written                         *)
(*     ~(?p. prime p /\ n EXP 2 < p /\ p < (n + 1) EXP 2),                   *)
(*   as in PRIMES_BETWEEN_CUBES of Extras/prime_gaps.ml. n = 0 is left out:  *)
(*   there is no prime between 0 and 1.                                      *)
(* - Small x and N are no special case of the statements: log x >= log 2 > 0 *)
(*   for x >= 2, and the constants are as large as they need. At N = 1,      *)
(*   where log N = 0, the third statement says that there is a prime between *)
(*   1 and 4.                                                                *)
(*                                                                           *)
(* The proofs, in the order of the file. Write d(p) = p' - p for the gap     *)
(* that begins at p.                                                         *)
(* - The least prime above p (PGS_NEXT_PRIME, PGS_GAP_BOUNDS): p' is a prime *)
(*   above p, and every prime above p is at least p'; 1 <= d(p) <= p for     *)
(*   p >= 1, by Bertrand's postulate.                                        *)
(* - Intervals that follow one another (PGS_INTERVALS_MEASURE): if the open  *)
(*   intervals (u(n), v(n)), n in a finite set t of natural numbers, lie in  *)
(*   a measurable set E and v(m) <= u(n) for m < n in t, then the sum of the *)
(*   v(n) - u(n) over t is at most the measure of E. The intervals are       *)
(*   disjoint, so the measure of their union is the sum of their lengths.    *)
(* - The scale of a number (PGS_DYADIC_SCALE): for real x >= 1 there is an n *)
(*   with 2^n <= x < 2^(n + 1), and then n <= 2 log x.                       *)
(* - Two blocks (PGS_PRIME_FREE_DOUBLE): for X >= 2 and 0 < h <= X the x in  *)
(*   [X, 4 X] for which (x, x + h] contains no prime form a set of measure   *)
(*   at most C X log(X)^2 / h, with a constant C >= 0: Selberg's theorem for *)
(*   [X, 2 X] and for [2 X, 4 X], and log(2 X) <= 2 log X.                   *)
(* - The gaps of one block (PGS_BLOCK_GAPS): for X >= 2 and h > 0 the gaps   *)
(*   d(p) >= h that begin at the primes p with X < p <= 2 X add up to at     *)
(*   most C X log(X)^2 / h. Such a gap is at most p <= 2 X, so that          *)
(*   h / 2 <= X if there is one. The intervals (p, p' - h / 2) for these p   *)
(*   follow one another, they lie in [X, 4 X] as p' <= 2 p, and for no x in  *)
(*   one of them does (x, x + h / 2] contain a prime. So the sum of the      *)
(*   d(p) - h / 2 is at most the measure that PGS_PRIME_FREE_DOUBLE bounds,  *)
(*   with h / 2 in the place of h, and d(p) <= 2 (d(p) - h / 2).             *)
(* - All blocks (PGS_GAPS_CRUDE, SELBERG_LARGE_GAPS): induction on n for     *)
(*   x <= 2^n. For x >= 4 the primes p <= x are those up to x / 2 and those  *)
(*   of the block (x / 2, x], and the two bounds add up to at most           *)
(*   C x log(x)^2 / h, as (x / 2) log(x / 2)^2 is at most half of            *)
(*   x log(x)^2. For 2 <= x < 4 there are at most four p, and d(p) <= x and  *)
(*   h <= x for each p of the sum.                                           *)
(* - The squares (PGS_SQUARES_SCALES, PRIME_GAPS_SQUARE_SUM). If             *)
(*   2^j <= d(p) < 2^(j + 1), then d(p)^2 <= 2^(j + 1) d(p); and 2^(j + 1)   *)
(*   times the sum of the gaps d(p) >= 2^j with p <= x is at most            *)
(*   K = 2 abs(C) x log(x)^2 for every j, with a constant C of               *)
(*   SELBERG_LARGE_GAPS. So the squares of the gaps d(p) < 2^n with p <= x   *)
(*   add up to at most n K, by induction on n (PGS_SQUARES_SCALES, for any   *)
(*   function d >= 1 on a finite set). For 2^k <= x < 2^(k + 1) all these    *)
(*   gaps are below 2^(k + 1), as d(p) <= p, and k + 1 <= 4 log x.           *)
(* - Legendre. One block (PGS_LEGENDRE_BLOCK): for a natural number M >= 2   *)
(*   at most C log(M)^2 of the n with M <= n < 2 M have no prime between n^2 *)
(*   and (n + 1)^2. For such an n and x in (n^2, n^2 + n) the interval       *)
(*   (x, x + M] contains no prime, as x + M < n^2 + 2 n < (n + 1)^2. These   *)
(*   intervals follow one another, each has a length n >= M, and they lie in *)
(*   [M^2, 4 M^2]: so M times their number is at most the measure that       *)
(*   PGS_PRIME_FREE_DOUBLE bounds for X = M^2 and h = M, by                  *)
(*   C M^2 log(M^2)^2 / M = 4 C M log(M)^2. All blocks                       *)
(*   (LEGENDRE_ALMOST_ALL): at most C k^3 of the n with 1 <= n < 2^(k + 1)   *)
(*   have no prime between n^2 and (n + 1)^2, by induction on k: n = 1 has   *)
(*   the prime 2, and the block M = 2^(k + 1) adds at most C log(M)^2, where *)
(*   log(M)^2 <= (k + 1)^2 <= (k + 1)^3 - k^3. And k <= 2 log N for          *)
(*   2^k <= N < 2^(k + 1).                                                   *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   PGS_NEXT_PRIME          the least prime above p                         *)
(*   PGS_GAP_BOUNDS          1 <= p' - p <= p for p >= 1                     *)
(*   PGS_INTERVALS_MEASURE   open intervals that follow one another in a     *)
(*                           measurable set                                  *)
(*   PGS_DYADIC_SCALE        2^n <= x < 2^(n + 1) with n <= 2 log x          *)
(*   PGS_PRIME_FREE_DOUBLE   the x in [X, 4 X] for which (x, x + h] contains *)
(*                           no prime                                        *)
(*   PGS_BLOCK_GAPS          the gaps >= h that begin at the primes of       *)
(*                           (X, 2 X]                                        *)
(*   PGS_GAPS_CRUDE          the gaps >= h that begin at the primes p <= x,  *)
(*                           for 2 <= x < 4                                  *)
(*   PGS_SQUARES_SCALES      the sum of the squares of numbers               *)
(*                           1 <= d(p) < 2^n from the sums of the            *)
(*                           d(p) >= 2^j                                     *)
(*   PGS_LEGENDRE_BLOCK      the n in [M, 2 M) without a prime between n^2   *)
(*                           and (n + 1)^2                                   *)
(*                                                                           *)
(* Needs: Extras/primes_almost_all_intervals.ml (SELBERG_PRIME_FREE_MEASURE, *)
(* SAI_PRIME_FREE_MEASURABLE, SAI_LOG_SQUARE_LOWER) and Extras/prime_gaps.ml *)
(* (PG_SQRT_LOG_LOWER). Of HOL Light, all in that load: 100/bertrand.ml      *)
(* (BERTRAND), Library/prime.ml (prime, EUCLID, PRIME_IMP_NZ, PRIME_2),      *)
(* Examples/mangoldt.ml (LOG_2_BOUNDS), Sieve/primes.ml                      *)
(* (FINITE_PRIMES_LE_REAL), Multivariate/misc.ml (IN_REAL_INTERVAL),         *)
(* Multivariate/transcendentals.ml (log with LOG_POS, LOG_MUL, LOG_POW,      *)
(* LOG_MONO_LE_IMP), Multivariate/realanalysis.ml (the measure on the real   *)
(* line: REAL_MEASURE_DISJOINT_UNIONS_IMAGE, REAL_MEASURE_SUBSET,            *)
(* REAL_MEASURE_UNION_LE, REAL_MEASURE_REAL_INTERVAL,                        *)
(* REAL_MEASURABLE_REAL_INTERVAL, REAL_MEASURABLE_UNION,                     *)
(* REAL_MEASURABLE_UNIONS) and the core (minimal with MINIMAL,               *)
(* REAL_ARCH_POW2, REAL_POW_LE2, SUM_RESTRICT_SET, SUM_UNION, SUM_BOUND,     *)
(* CARD_SUBSET, CARD_UNION_LE).                                              *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/primes_almost_all_intervals.ml";;
type_invention_error := false;;
needs "Extras/prime_gaps.ml";;
type_invention_error := false;;
needs "100/bertrand.ml";;
type_invention_error := false;;
needs "Library/prime.ml";;
type_invention_error := false;;
needs "Examples/mangoldt.ml";;
type_invention_error := false;;
needs "Sieve/primes.ml";;
type_invention_error := false;;
needs "Multivariate/transcendentals.ml";;
type_invention_error := false;;
needs "Multivariate/realanalysis.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The least prime above p.                                                  *)
(*                                                                           *)
(* PGS_NEXT_PRIME: the number minimal q. prime q /\ p < q is a prime, it is  *)
(* greater than p, and every prime greater than p is at least as large.      *)
(* There is a prime above p (EUCLID of Library/prime.ml), so the least       *)
(* natural number with the property has it, and no smaller number has it     *)
(* (MINIMAL).                                                                *)
(*                                                                           *)
(* PGS_GAP_BOUNDS: for p >= 1 the gap &(minimal q. prime q /\ p < q) - &p is *)
(* at least 1 and at most p. Bertrand's postulate (BERTRAND of               *)
(* 100/bertrand.ml) has a prime q with p < q <= 2 p, and the least prime     *)
(* above p is at most q.                                                     *)
(* ------------------------------------------------------------------------- *)

let PGS_NEXT_PRIME = prove
 (`!p. prime(minimal q. prime q /\ p < q) /\
       p < (minimal q. prime q /\ p < q) /\
       (!r. prime r /\ p < r ==> (minimal q. prime q /\ p < q) <= r)`,
  GEN_TAC THEN MP_TAC(ISPEC `\q. prime q /\ p < q` MINIMAL) THEN
  REWRITE_TAC[] THEN MESON_TAC[EUCLID; GT; NOT_LT]);;

let PGS_GAP_BOUNDS = prove
 (`!p. ~(p = 0)
       ==> &1 <= &(minimal q. prime q /\ p < q) - &p /\
           &(minimal q. prime q /\ p < q) - &p <= &p`,
  GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC o MATCH_MP BERTRAND) THEN
  MP_TAC(SPEC `p:num` PGS_NEXT_PRIME) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 MP_TAC (MP_TAC o SPEC `q:num`))) THEN
  ASM_REWRITE_TAC[] THEN UNDISCH_TAC `q <= 2 * p` THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_MUL; GSYM LE_SUC_LT;
              GSYM REAL_OF_NUM_SUC] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Intervals that follow one another in a measurable set.                    *)
(*                                                                           *)
(* PGS_INTERVALS_MEASURE: let t be a finite set of natural numbers, E a      *)
(* measurable set of real numbers and (u(n), v(n)), n in t, open intervals   *)
(* in E with v(m) <= u(n) for m < n in t. Then the sum of the v(n) - u(n)    *)
(* over t is at most the measure of E. Indeed the intervals are disjoint, so *)
(* the measure of their union is the sum of their measures                   *)
(* (REAL_MEASURE_DISJOINT_UNIONS_IMAGE); the measure of (u(n), v(n)) is      *)
(* max(v(n) - u(n), 0), at least v(n) - u(n) (REAL_MEASURE_REAL_INTERVAL);   *)
(* and the union is a measurable subset of E (REAL_MEASURABLE_UNIONS,        *)
(* REAL_MEASURE_SUBSET).                                                     *)
(* ------------------------------------------------------------------------- *)

let PGS_INTERVALS_MEASURE = prove
 (`!(u:num->real) v t E.
        FINITE t /\ real_measurable E /\
        (!n. n IN t ==> real_interval(u n,v n) SUBSET E) /\
        (!m n. m IN t /\ n IN t /\ m < n ==> v m <= u n)
        ==> sum t (\n. v n - u n) <= real_measure E`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `real_measure(UNIONS(IMAGE (\n:num. real_interval(u n:real,v n)) t))` THEN
  CONJ_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand)
      REAL_MEASURE_DISJOINT_UNIONS_IMAGE o rand o snd) THEN
    ASM_REWRITE_TAC[REAL_MEASURABLE_REAL_INTERVAL] THEN ANTS_TAC THENL
     [REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY;
                  IN_REAL_INTERVAL] THEN
      ASM_MESON_TAC[LT_CASES; REAL_LTE_TRANS; REAL_LT_TRANS; REAL_LT_REFL];
      DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC SUM_LE THEN
      ASM_REWRITE_TAC[REAL_MEASURE_REAL_INTERVAL] THEN REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_MEASURE_SUBSET THEN
    ASM_REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_IMAGE] THEN
    MATCH_MP_TAC REAL_MEASURABLE_UNIONS THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE;
                 REAL_MEASURABLE_REAL_INTERVAL]]);;

(* ------------------------------------------------------------------------- *)
(* The scale of a real number.                                               *)
(*                                                                           *)
(* PGS_DYADIC_SCALE: for real x >= 1 there is a natural number n with        *)
(* 2^n <= x < 2^(n + 1), and n <= 2 log x for it. There is an m with x < 2^m *)
(* (REAL_ARCH_POW2); the least such m is not 0, as x >= 1, and n = m - 1 has *)
(* 2^n <= x. Then n log 2 = log(2^n) <= log x, and log 2 >= 1/2              *)
(* (LOG_2_BOUNDS of Examples/mangoldt.ml).                                   *)
(* ------------------------------------------------------------------------- *)

let PGS_DYADIC_SCALE = prove
 (`!x. &1 <= x
       ==> ?n. &2 pow n <= x /\ x < &2 pow (n + 1) /\ &n <= &2 * log x`,
  GEN_TAC THEN DISCH_TAC THEN MP_TAC(SPEC `x:real` REAL_ARCH_POW2) THEN
  GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` MP_TAC) THEN
  STRUCT_CASES_TAC(SPEC `m:num` num_CASES) THENL
   [DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[real_pow] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `n:num`)) THEN
  REWRITE_TAC[LT; REAL_NOT_LT] THEN DISCH_TAC THEN EXISTS_TAC `n:num` THEN
  ASM_REWRITE_TAC[GSYM ADD1] THEN
  MP_TAC(SPECL [`&2 pow n`; `x:real`] LOG_MONO_LE_IMP) THEN
  ASM_SIMP_TAC[REAL_LT_POW2; LOG_POW; REAL_ARITH `&0 < &2`] THEN
  MP_TAC(SPECL [`&n`; `&1 / &2`; `log(&2)`] REAL_LE_LMUL) THEN
  REWRITE_TAC[REAL_POS; LOG_2_BOUNDS] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Selberg's theorem for two blocks.                                         *)
(*                                                                           *)
(* PGS_PRIME_FREE_DOUBLE: there is a C >= 0 such that for X >= 2 and         *)
(* 0 < h <= X the set of the x in [X, 4 X] for which (x, x + h] contains no  *)
(* prime has measure at most C X log(X)^2 / h. (The set is measurable:       *)
(* SAI_PRIME_FREE_MEASURABLE of Extras/primes_almost_all_intervals.ml.) It   *)
(* lies in the union of the sets for [X, 2 X] and for [2 X, 4 X], whose      *)
(* measures SELBERG_PRIME_FREE_MEASURE bounds, with its constant C0, by      *)
(* C0 X log(X)^2 / h and by C0 (2 X) log(2 X)^2 / h; here                    *)
(* log(2 X) = log 2 + log X <= 2 log X, and c u <= abs(c) v for 0 <= u <= v. *)
(* So C = 9 abs(C0) serves.                                                  *)
(* ------------------------------------------------------------------------- *)

let PGS_PRIME_FREE_DOUBLE = prove
 (`?C. &0 <= C /\
       !X h. &2 <= X /\ &0 < h /\ h <= X
             ==> real_measure
                  {x | X <= x /\ x <= &4 * X /\
                       ~(?p. prime p /\ x < &p /\ &p <= x + h)}
                 <= C * X * log X pow 2 / h`,
  let lemma = prove
   (`!c u v. &0 <= u /\ u <= v ==> c * u <= abs c * v`,
    REPEAT STRIP_TAC THEN TRANS_TAC REAL_LE_TRANS `abs c * u` THEN
    ASM_SIMP_TAC[REAL_LE_LMUL; REAL_LE_RMUL; REAL_ABS_POS; REAL_ABS_LE]) in
  X_CHOOSE_TAC `C:real` SELBERG_PRIME_FREE_MEASURE THEN
  EXISTS_TAC `&9 * abs C` THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`X:real`; `h:real`] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`X:real`; `h:real`]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`&2 * X`; `h:real`]) THEN
  ASM_REWRITE_TAC[SAI_PRIME_FREE_MEASURABLE] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `m <= m1 + m2 /\ c * t2 <= abs c * &8 * t1 /\ c * t1 <= abs c * t1
    ==> m2 <= c * t2 ==> m1 <= c * t1 ==> m <= (&9 * abs c) * t1`) THEN
  REPEAT CONJ_TAC THENL
   [W(MP_TAC o PART_MATCH (rand o rand) REAL_MEASURE_UNION_LE o
      rand o snd) THEN
    REWRITE_TAC[SAI_PRIME_FREE_MEASURABLE] THEN
    MATCH_MP_TAC(REAL_ARITH `a <= b ==> b <= c ==> a <= c`) THEN
    MATCH_MP_TAC REAL_MEASURE_SUBSET THEN
    SIMP_TAC[REAL_MEASURABLE_UNION; SAI_PRIME_FREE_MEASURABLE] THEN
    REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN X_GEN_TAC `x:real` THEN
    ASM_CASES_TAC `?p. prime p /\ x < &p /\ &p <= x + h` THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC lemma THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_DIV; REAL_LE_POW_2; REAL_LT_IMP_LE;
                   REAL_ARITH `&2 <= X ==> &0 <= &2 * X`];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_ARITH
     `&8 * X * l / h = (&2 * X) * (&4 * l) / h`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN
    SUBST1_TAC(REAL_ARITH `&4 * log X pow 2 = (&2 * log X) pow 2`) THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN
    ASM_SIMP_TAC[LOG_MUL; REAL_ARITH `&0 < &2`;
                 REAL_ARITH `&2 <= X ==> &0 < X`] THEN
    MP_TAC(SPECL [`&2`; `X:real`] LOG_MONO_LE_IMP) THEN
    MP_TAC LOG_2_BOUNDS THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC lemma THEN REWRITE_TAC[REAL_LE_REFL] THEN
    ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_DIV; REAL_LE_POW_2; REAL_LT_IMP_LE;
                 REAL_ARITH `&2 <= X ==> &0 <= X`]]);;

(* ------------------------------------------------------------------------- *)
(* The gaps that begin in one block.                                         *)
(*                                                                           *)
(* PGS_BLOCK_GAPS: there is a C >= 0 such that for X >= 2 and h > 0 the gaps *)
(* p' - p >= h that begin at the primes p with X < p <= 2 X add up to at     *)
(* most C X log(X)^2 / h. Let s be the set of these p. For p in s, p' <= 2 p *)
(* (PGS_GAP_BOUNDS), so that h <= p' - p <= p <= 2 X: if h > 2 X, then s is  *)
(* empty and the sum is 0. Let h <= 2 X, and let E be the set of the x in    *)
(* [X, 4 X] for which (x, x + h / 2] contains no prime. The intervals        *)
(* (p, p' - h / 2), p in s, lie in E: for x in one of them X < p < x and     *)
(* x < p' <= 4 X, and a prime r in (x, x + h / 2] would have p < r < p'.     *)
(* They follow one another: p' <= r for p < r in s. So the sum of the        *)
(* p' - p - h / 2 over s is at most the measure of E                         *)
(* (PGS_INTERVALS_MEASURE), which is at most C1 X log(X)^2 / (h / 2) with a  *)
(* constant C1 of PGS_PRIME_FREE_DOUBLE; and p' - p <= 2 (p' - p - h / 2)    *)
(* for p in s. So C = 4 C1 serves.                                           *)
(* ------------------------------------------------------------------------- *)

let PGS_BLOCK_GAPS = prove
 (`?C. &0 <= C /\
       !X h. &2 <= X /\ &0 < h
             ==> sum {p | prime p /\ X < &p /\ &p <= &2 * X /\
                          h <= &(minimal q. prime q /\ p < q) - &p}
                     (\p. &(minimal q. prime q /\ p < q) - &p)
                 <= C * X * log X pow 2 / h`,
  X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC PGS_PRIME_FREE_DOUBLE THEN
  EXISTS_TAC `&4 * C` THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`X:real`; `h:real`] THEN STRIP_TAC THEN
  ABBREV_TAC `s = {p | prime p /\ X < &p /\ &p <= &2 * X /\
                       h <= &(minimal q. prime q /\ p < q) - &p}` THEN
  SUBGOAL_THEN
   `!p. p IN s
        ==> prime p /\ X < &p /\ &p <= &2 * X /\
            h <= &(minimal q. prime q /\ p < q) - &p /\
            &(minimal q. prime q /\ p < q) <= &2 * &p`
  ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[IN_ELIM_THM] THEN GEN_TAC THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `p:num` PGS_GAP_BOUNDS) THEN ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(s:num->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{p | prime p /\ &p <= &2 * X}` THEN
    REWRITE_TAC[FINITE_PRIMES_LE_REAL] THEN EXPAND_TAC "s" THEN SET_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `h <= &2 * X` THENL
   [ALL_TAC;
    SUBGOAL_THEN `s:num->bool = {}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; NOT_IN_EMPTY] THEN X_GEN_TAC `p:num` THEN
      DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `p:num`) THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[SUM_CLAUSES] THEN MATCH_MP_TAC REAL_LE_MUL THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_DIV; REAL_LE_POW_2; REAL_LT_IMP_LE;
                   REAL_ARITH `&2 <= X ==> &0 <= X`]]] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `h / &2`]) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\p:num. &p`; `\p. &(minimal q. prime q /\ p < q) - h / &2`;
    `s:num->bool`;
    `{x | X <= x /\ x <= &4 * X /\
          ~(?p. prime p /\ x < &p /\ &p <= x + h / &2)}`]
   PGS_INTERVALS_MEASURE) THEN
  ASM_REWRITE_TAC[SAI_PRIME_FREE_MEASURABLE] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `p:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `p:num`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN
      REWRITE_TAC[SUBSET; IN_REAL_INTERVAL; IN_ELIM_THM] THEN
      X_GEN_TAC `x:real` THEN STRIP_TAC THEN
      REPEAT(CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
      DISCH_THEN(X_CHOOSE_THEN `r:num` STRIP_ASSUME_TAC) THEN
      MP_TAC(SPEC `p:num` PGS_NEXT_PRIME) THEN
      DISCH_THEN(MP_TAC o SPEC `r:num` o CONJUNCT2 o CONJUNCT2) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[GSYM REAL_OF_NUM_LT] THEN ASM_REAL_ARITH_TAC;
        REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN ASM_REAL_ARITH_TAC];
      MAP_EVERY X_GEN_TAC [`p:num`; `r:num`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `r:num`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN MP_TAC(SPEC `p:num` PGS_NEXT_PRIME) THEN
      DISCH_THEN(MP_TAC o SPEC `r:num` o CONJUNCT2 o CONJUNCT2) THEN
      ASM_REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[real_div; REAL_INV_MUL; REAL_INV_INV] THEN
  MATCH_MP_TAC(REAL_ARITH
   `s1 <= &2 * s2
    ==> s2 <= m ==> m <= c * x * l * i * &2
        ==> s1 <= (&4 * c) * x * l * i`) THEN
  REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_LE THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:num`) THEN ASM_REWRITE_TAC[] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The gaps of length at least h that begin at the primes p <= x.            *)
(*                                                                           *)
(* PGS_GAPS_CRUDE: for 2 <= x < 4 and h > 0 the gaps p' - p >= h that begin  *)
(* at the primes p <= x add up to at most 64 x log(x)^2 / h. The p of the    *)
(* sum are natural numbers below 4, at most four; for each of them           *)
(* h <= p' - p <= p <= x < 4 (PGS_GAP_BOUNDS), so that p' - p <= 4 x / h;    *)
(* and log(x)^2 >= 1/4 (SAI_LOG_SQUARE_LOWER of                              *)
(* Extras/primes_almost_all_intervals.ml).                                   *)
(*                                                                           *)
(* SELBERG_LARGE_GAPS: with a constant C >= 0 of PGS_BLOCK_GAPS, the         *)
(* constant C + 64 serves. This is proved for 2 <= x <= 2^n by induction on  *)
(* n (every x is below a power of 2: REAL_ARCH_POW2). For x < 4 it is        *)
(* PGS_GAPS_CRUDE. For x >= 4 the primes p <= x are those with p <= x / 2,   *)
(* to which the induction hypothesis applies, as 2 <= x / 2 <= 2^(n - 1),    *)
(* and those with x / 2 < p <= x, a block. With u = (x / 2) log(x / 2)^2 / h *)
(* the two sums are at most (C + 64) u and C u, and u is at most half of     *)
(* x log(x)^2 / h.                                                           *)
(* ------------------------------------------------------------------------- *)

let PGS_GAPS_CRUDE = prove
 (`!x h. &2 <= x /\ x < &4 /\ &0 < h
         ==> sum {p | prime p /\ &p <= x /\
                      h <= &(minimal q. prime q /\ p < q) - &p}
                 (\p. &(minimal q. prime q /\ p < q) - &p)
             <= &64 * x * log x pow 2 / h`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `s = {p | prime p /\ &p <= x /\
                       h <= &(minimal q. prime q /\ p < q) - &p}` THEN
  SUBGOAL_THEN `(s:num->bool) SUBSET 0..3` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_NUMSEG; LE_0] THEN
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `&p < &4` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_OF_NUM_LT] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&(CARD(s:num->bool)) <= &4 /\ &0 <= x / h`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`s:num->bool`; `0..3`] CARD_SUBSET) THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG; CARD_NUMSEG; REAL_OF_NUM_LE] THEN
      ARITH_TAC;
      MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `&(CARD(s:num->bool)) * &4 * x / h` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_BOUND THEN
    CONJ_TAC THENL [ASM_MESON_TAC[FINITE_SUBSET; FINITE_NUMSEG]; ALL_TAC] THEN
    EXPAND_TAC "s" THEN REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `p:num` THEN
    STRIP_TAC THEN MP_TAC(SPEC `p:num` PGS_GAP_BOUNDS) THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
    ABBREV_TAC `d = &(minimal q. prime q /\ p < q) - &p` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_ARITH `&4 * x / h = (&4 * x) / h`] THEN
    MP_TAC(SPECL [`d:real`; `x:real`; `h:real`; `x:real`] REAL_LE_MUL2) THEN
    MP_TAC(SPECL [`x:real`; `&4`; `x:real`] REAL_LE_RMUL) THEN
    ASM_REAL_ARITH_TAC;
    MP_TAC(SPECL [`&(CARD(s:num->bool))`; `&4`; `x / h`] REAL_LE_RMUL) THEN
    MP_TAC(SPECL [`&1 / &4`; `log x pow 2`; `x / h`] REAL_LE_RMUL) THEN
    ASM_SIMP_TAC[SAI_LOG_SQUARE_LOWER] THEN REAL_ARITH_TAC]);;

let SELBERG_LARGE_GAPS = prove
 (`?C. !x h. &2 <= x /\ &0 < h
             ==> sum {p | prime p /\ &p <= x /\
                          h <= &(minimal q. prime q /\ p < q) - &p}
                     (\p. &(minimal q. prime q /\ p < q) - &p)
                 <= C * x * log x pow 2 / h`,
  X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC PGS_BLOCK_GAPS THEN
  EXISTS_TAC `C + &64` THEN
  SUBGOAL_THEN
   `!n x h. &2 <= x /\ x <= &2 pow n /\ &0 < h
            ==> sum {p | prime p /\ &p <= x /\
                         h <= &(minimal q. prime q /\ p < q) - &p}
                    (\p. &(minimal q. prime q /\ p < q) - &p)
                <= (C + &64) * x * log x pow 2 / h`
  MP_TAC THENL
   [ALL_TAC;
    DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`x:real`; `h:real`] THEN
    STRIP_TAC THEN X_CHOOSE_TAC `n:num` (SPEC `x:real` REAL_ARCH_POW2) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `n:num` THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE]] THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[real_pow] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `h:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= x * log x pow 2 / h` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_DIV; REAL_LE_POW_2; REAL_LT_IMP_LE;
                 REAL_ARITH `&2 <= x ==> &0 <= x`];
    ALL_TAC] THEN
  ASM_CASES_TAC `x < &4` THENL
   [MP_TAC(SPECL [`x:real`; `h:real`] PGS_GAPS_CRUDE) THEN
    MP_TAC(SPECL [`C:real`; `x * log x pow 2 / h`] REAL_LE_MUL) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{p | prime p /\ &p <= x /\ h <= &(minimal q. prime q /\ p < q) - &p} =
    {p | prime p /\ &p <= x / &2 /\
         h <= &(minimal q. prime q /\ p < q) - &p} UNION
    {p | prime p /\ x / &2 < &p /\ &p <= &2 * x / &2 /\
         h <= &(minimal q. prime q /\ p < q) - &p}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; IN_ELIM_THM] THEN X_GEN_TAC `p:num` THEN
    ASM_CASES_TAC `prime p` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `h <= &(minimal q. prime q /\ p < q) - &p` THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_UNION o lhand o snd) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{p | prime p /\ &p <= x / &2}` THEN
      REWRITE_TAC[FINITE_PRIMES_LE_REAL] THEN SET_TAC[];
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{p | prime p /\ &p <= &2 * x / &2}` THEN
      REWRITE_TAC[FINITE_PRIMES_LE_REAL] THEN SET_TAC[];
      REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY;
                  IN_ELIM_THM] THEN
      REAL_ARITH_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x / &2`; `h:real`]) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `x <= &2 pow SUC n` THEN REWRITE_TAC[real_pow] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x / &2`; `h:real`]) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= x / &2 * log(x / &2) pow 2 / h /\
    x / &2 * log(x / &2) pow 2 / h <= (x * log x pow 2 / h) / &2`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= log(x / &2) /\ log(x / &2) <= log x`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC LOG_POS; MATCH_MP_TAC LOG_MONO_LE_IMP] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_DIV; REAL_LE_POW_2; REAL_LT_IMP_LE;
                   REAL_ARITH `&2 <= x ==> &0 <= x / &2`];
      REWRITE_TAC[REAL_ARITH `x / &2 * a / h <= (x * b / h) / &2 <=>
                              x * a / h <= x * b / h`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`C:real`; `x / &2 * log(x / &2) pow 2 / h`;
                `(x * log x pow 2 / h) / &2`] REAL_LE_LMUL) THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The squares of the gaps.                                                  *)
(*                                                                           *)
(* PGS_SQUARES_SCALES: let d be a real function on a finite set s with       *)
(* 1 <= d(p) < 2^n for the p in s, and K a number such that for every j,     *)
(* 2^(j + 1) times the sum of the d(p) over the p in s with d(p) >= 2^j is   *)
(* at most K. Then the sum of the d(p)^2 over s is at most n K. By induction *)
(* on m the sum of the d(p)^2 over the p in s with d(p) < 2^m is at most     *)
(* m K. There is no such p for m = 0. And with [A] = 1 if A holds and        *)
(* [A] = 0 if not,                                                           *)
(*     e^2 [e < 2^(m + 1)] <= e^2 [e < 2^m] + 2^(m + 1) e [e >= 2^m]         *)
(* for every number e >= 0, so that the sum for m + 1 is at most the sum for *)
(* m and 2^(m + 1) times the sum of the d(p) >= 2^m. (A sum over a part of s *)
(* is written as the sum over s of a function that is 0 off the part:        *)
(* SUM_RESTRICT_SET.)                                                        *)
(*                                                                           *)
(* PRIME_GAPS_SQUARE_SUM: with a constant C of SELBERG_LARGE_GAPS, the       *)
(* constant 8 abs(C) serves. Let x >= 2, and 2^k <= x < 2^(k + 1) with       *)
(* k <= 2 log x (PGS_DYADIC_SCALE). PGS_SQUARES_SCALES applies to the set of *)
(* the primes p <= x (it is finite: FINITE_PRIMES_LE_REAL of                 *)
(* Sieve/primes.ml), d(p) = p' - p, n = k + 1 and K = 2 abs(C) x log(x)^2:   *)
(* 1 <= p' - p <= p <= x < 2^(k + 1) (PGS_GAP_BOUNDS), and 2^(j + 1) times   *)
(* the sum of the gaps p' - p >= 2^j is at most                              *)
(* 2^(j + 1) C x log(x)^2 / 2^j <= K (SELBERG_LARGE_GAPS with h = 2^j). So   *)
(* the squares add up to at most (k + 1) K, and k + 1 <= 4 log x, as         *)
(* log x >= 1/2 (PG_SQRT_LOG_LOWER of Extras/prime_gaps.ml).                 *)
(* ------------------------------------------------------------------------- *)

let PGS_SQUARES_SCALES = prove
 (`!(d:A->real) s K n.
        FINITE s /\
        (!p. p IN s ==> &1 <= d p /\ d p < &2 pow n) /\
        (!j. &2 pow (j + 1) * sum {p | p IN s /\ &2 pow j <= d p} d <= K)
        ==> sum s (\p. d p pow 2) <= &n * K`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SUM_RESTRICT_SET] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!m. sum s (\p. if (d:A->real) p < &2 pow m then d p pow 2 else &0)
        <= &m * K`
  (MP_TAC o SPEC `n:num`) THENL
   [ALL_TAC;
    MATCH_MP_TAC(REAL_ARITH `a = b ==> a <= c ==> b <= c`) THEN
    MATCH_MP_TAC SUM_EQ THEN ASM_SIMP_TAC[]] THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[real_pow; REAL_MUL_LZERO] THEN
    MATCH_MP_TAC(REAL_ARITH `x = &0 ==> x <= &0`) THEN
    MATCH_MP_TAC SUM_EQ_0 THEN ASM_SIMP_TAC[GSYM REAL_NOT_LE];
    ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `m:num`) THEN
  REWRITE_TAC[GSYM SUM_LMUL; GSYM REAL_OF_NUM_SUC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `c <= a + b ==> b <= k ==> a <= m * k ==> c <= (m + &1) * k`) THEN
  ASM_SIMP_TAC[GSYM SUM_ADD] THEN MATCH_MP_TAC SUM_LE THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[GSYM ADD1; real_pow] THEN
  MP_TAC(SPEC `m:num` REAL_LT_POW2) THEN
  SPEC_TAC(`&2 pow m`,`a:real`) THEN SPEC_TAC(`(d:A->real) p`,`e:real`) THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`e:real`; `&2 * a`; `e:real`] REAL_LE_RMUL) THEN
  MP_TAC(SPECL [`&2 * a`; `e:real`] REAL_LE_MUL) THEN
  MP_TAC(SPEC `e:real` REAL_LE_POW_2) THEN REWRITE_TAC[REAL_POW_2] THEN
  REPEAT COND_CASES_TAC THEN ASM_REAL_ARITH_TAC);;

let PRIME_GAPS_SQUARE_SUM = prove
 (`?C. !x. &2 <= x
           ==> sum {p | prime p /\ &p <= x}
                   (\p. (&(minimal q. prime q /\ p < q) - &p) pow 2)
               <= C * x * log x pow 3`,
  X_CHOOSE_TAC `C:real` SELBERG_LARGE_GAPS THEN
  EXISTS_TAC `&8 * abs C` THEN X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  MP_TAC(SPEC `x:real` PGS_DYADIC_SCALE) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `&0 <= x * log x pow 2` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_POW_2;
                 REAL_ARITH `&2 <= x ==> &0 <= x`];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\p. &(minimal q. prime q /\ p < q) - &p`; `{p | prime p /\ &p <= x}`;
    `&2 * abs C * x * log x pow 2`; `k + 1`] PGS_SQUARES_SCALES) THEN
  REWRITE_TAC[FINITE_PRIMES_LE_REAL; IN_ELIM_THM; GSYM CONJ_ASSOC] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `p:num` THEN STRIP_TAC THEN
      MP_TAC(SPEC `p:num` PGS_GAP_BOUNDS) THEN ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `j:num` THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`x:real`; `&2 pow j`]) THEN
    ASM_REWRITE_TAC[REAL_LT_POW2;
                    REAL_ARITH `c * x * l / a = (c * x * l) / a`] THEN
    SIMP_TAC[REAL_LE_RDIV_EQ; REAL_LT_POW2; REAL_POW_ADD; REAL_POW_1] THEN
    MP_TAC(SPECL [`C:real`; `abs C`; `x * log x pow 2`] REAL_LE_RMUL) THEN
    ASM_REWRITE_TAC[REAL_ABS_LE] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  REWRITE_TAC[REAL_ARITH
   `(&8 * c) * x * l pow 3 = (&4 * l) * &2 * c * x * l pow 2`] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_SIMP_TAC[REAL_LE_MUL; REAL_ABS_POS; REAL_POS; GSYM REAL_OF_NUM_ADD] THEN
  MP_TAC(SPEC `x:real` PG_SQRT_LOG_LOWER) THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Legendre's conjecture for almost all n.                                   *)
(*                                                                           *)
(* PGS_LEGENDRE_BLOCK: there is a C >= 0 such that for every natural number  *)
(* M >= 2 at most C log(M)^2 of the n with M <= n < 2 M have no prime        *)
(* between n^2 and (n + 1)^2. Let t be the set of these n, and E the set of  *)
(* the x in [M^2, 4 M^2] for which (x, x + M] contains no prime. The         *)
(* intervals (n^2, n^2 + n), n in t, lie in E: for x in one of them          *)
(* M^2 <= n^2 < x and x < (n + 1)^2 <= 4 M^2, and a prime q in (x, x + M]    *)
(* would have n^2 < q <= x + M < n^2 + 2 n < (n + 1)^2. They follow one      *)
(* another: m^2 + m <= n^2 for m < n. So the sum of the n in t, which is at  *)
(* least M times the number of the elements of t, is at most the measure of  *)
(* E (PGS_INTERVALS_MEASURE), and that is at most                            *)
(* C1 M^2 log(M^2)^2 / M = 4 C1 M log(M)^2 with a constant C1 of             *)
(* PGS_PRIME_FREE_DOUBLE (X = M^2, h = M). So C = 4 C1 serves.               *)
(*                                                                           *)
(* LEGENDRE_ALMOST_ALL: with a constant C >= 0 of PGS_LEGENDRE_BLOCK, the    *)
(* constant 8 C serves. At most C k^3 of the n with 1 <= n < 2^(k + 1) have  *)
(* no prime between n^2 and (n + 1)^2, by induction on k: for k = 0 there is *)
(* n = 1 alone, and 2 is a prime between 1 and 4; and the n with             *)
(* 2^(k + 1) <= n < 2^(k + 2) add at most C log(2^(k + 1))^2 <= C (k + 1)^2, *)
(* while (k + 1)^3 - k^3 >= (k + 1)^2. For N >= 1 let 2^k <= N < 2^(k + 1)   *)
(* with k <= 2 log N (PGS_DYADIC_SCALE): the n <= N are below 2^(k + 1), and *)
(* C k^3 <= 8 C log(N)^3.                                                    *)
(* ------------------------------------------------------------------------- *)

let PGS_LEGENDRE_BLOCK = prove
 (`?C. &0 <= C /\
       !M. 2 <= M
           ==> &(CARD {n | M <= n /\ n < 2 * M /\
                           ~(?p. prime p /\ n EXP 2 < p /\
                                 p < (n + 1) EXP 2)})
               <= C * log(&M) pow 2`,
  X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC PGS_PRIME_FREE_DOUBLE THEN
  EXISTS_TAC `&4 * C` THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `M:num` THEN DISCH_TAC THEN
  ABBREV_TAC `t = {n | M <= n /\ n < 2 * M /\
                       ~(?p. prime p /\ n EXP 2 < p /\
                             p < (n + 1) EXP 2)}` THEN
  SUBGOAL_THEN `&2 <= &M` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(t:num->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `0..2 * M` THEN
    REWRITE_TAC[FINITE_NUMSEG] THEN EXPAND_TAC "t" THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_NUMSEG] THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`&M pow 2`; `&M:real`]) THEN
  ANTS_TAC THENL
   [MP_TAC(SPECL [`&M:real`; `&2`; `&M:real`] REAL_LE_LMUL) THEN
    REWRITE_TAC[REAL_POW_2] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\n:num. &n pow 2`; `\n:num. &n pow 2 + &n`; `t:num->bool`;
    `{x | &M pow 2 <= x /\ x <= &4 * &M pow 2 /\
          ~(?p. prime p /\ x < &p /\ &p <= x + &M)}`]
   PGS_INTERVALS_MEASURE) THEN
  ASM_REWRITE_TAC[SAI_PRIME_FREE_MEASURABLE;
                  REAL_ARITH `(a + n) - a:real = n`] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `n:num` THEN EXPAND_TAC "t" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      STRIP_TAC THEN REWRITE_TAC[SUBSET; IN_REAL_INTERVAL; IN_ELIM_THM] THEN
      X_GEN_TAC `x:real` THEN STRIP_TAC THEN
      SUBGOAL_THEN `&M <= &n /\ &n + &1 <= &2 * &M` STRIP_ASSUME_TAC THENL
       [REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_MUL; REAL_OF_NUM_LE] THEN
        ASM_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN
       `&M pow 2 <= &n pow 2 /\ (&n + &1) pow 2 <= (&2 * &M) pow 2`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      REPEAT(CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
      DISCH_THEN(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) THEN
      UNDISCH_TAC `~(?p. prime p /\ n EXP 2 < p /\ p < (n + 1) EXP 2)` THEN
      REWRITE_TAC[] THEN EXISTS_TAC `q:num` THEN
      ASM_REWRITE_TAC[GSYM REAL_OF_NUM_LT; GSYM REAL_OF_NUM_POW;
                      GSYM REAL_OF_NUM_ADD] THEN
      ASM_REAL_ARITH_TAC;
      MAP_EVERY X_GEN_TAC [`m:num`; `n:num`] THEN STRIP_TAC THEN
      MP_TAC(SPECL [`2`; `&m + &1`; `&n`] REAL_POW_LE2) THEN ANTS_TAC THENL
       [REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_LE] THEN ASM_ARITH_TAC;
        MP_TAC(SPEC `m:num` REAL_POS) THEN REAL_ARITH_TAC]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LOG_POW; REAL_ARITH `&2 <= m ==> &0 < m`] THEN
  SUBGOAL_THEN `&(CARD(t:num->bool)) * &M <= sum t (\n. &n)` MP_TAC THENL
   [ASM_SIMP_TAC[GSYM SUM_CONST] THEN MATCH_MP_TAC SUM_LE THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "t" THEN
    SIMP_TAC[IN_ELIM_THM; REAL_OF_NUM_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `C * &M pow 2 * (&2 * log(&M)) pow 2 / &M =
    ((&4 * C) * log(&M) pow 2) * &M`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&2 <= &M` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  REPEAT DISCH_TAC THEN MATCH_MP_TAC REAL_LE_RCANCEL_IMP THEN
  EXISTS_TAC `&M:real` THEN ASM_REAL_ARITH_TAC);;

let LEGENDRE_ALMOST_ALL = prove
 (`?C. !N. 1 <= N
           ==> &(CARD {n | 1 <= n /\ n <= N /\
                           ~(?p. prime p /\ n EXP 2 < p /\
                                 p < (n + 1) EXP 2)})
               <= C * log(&N) pow 3`,
  let fin = prove
   (`!P a b. FINITE {n:num | a <= n /\ n < b /\ P n}`,
    REPEAT GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{n:num | n < b}` THEN REWRITE_TAC[FINITE_NUMSEG_LT] THEN
    SET_TAC[]) in
  X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC PGS_LEGENDRE_BLOCK THEN
  EXISTS_TAC `&8 * C` THEN
  SUBGOAL_THEN
   `!k. &(CARD {n | 1 <= n /\ n < 2 EXP (k + 1) /\
                    ~(?p. prime p /\ n EXP 2 < p /\ p < (n + 1) EXP 2)})
        <= C * &k pow 3`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [SUBGOAL_THEN
       `{n | 1 <= n /\ n < 2 EXP (0 + 1) /\
             ~(?p. prime p /\ n EXP 2 < p /\ p < (n + 1) EXP 2)} = {}`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY; CONJ_ASSOC] THEN
        CONV_TAC NUM_REDUCE_CONV THEN
        REWRITE_TAC[ARITH_RULE `1 <= n /\ n < 2 <=> n = 1`;
                    TAUT `~(a /\ ~b) <=> a ==> b`; FORALL_UNWIND_THM2] THEN
        EXISTS_TAC `2` THEN REWRITE_TAC[PRIME_2] THEN
        CONV_TAC NUM_REDUCE_CONV;
        REWRITE_TAC[CARD_CLAUSES] THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `2 EXP (k + 1)`) THEN ANTS_TAC THENL
     [MP_TAC(SPEC `k + 1` LT_POW2_REFL) THEN ARITH_TAC; ALL_TAC] THEN
    POP_ASSUM MP_TAC THEN
    MATCH_MP_TAC(REAL_ARITH
     `s' <= s + b /\ c * k3 + c * l2 <= r
      ==> s <= c * k3 ==> b <= c * l2 ==> s' <= r`) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_LE] THEN
      W(MP_TAC o PART_MATCH (rand o rand) CARD_UNION_LE o rand o snd) THEN
      REWRITE_TAC[fin] THEN
      MATCH_MP_TAC(ARITH_RULE `a:num <= b ==> b <= c ==> a <= c`) THEN
      MATCH_MP_TAC CARD_SUBSET THEN REWRITE_TAC[FINITE_UNION; fin] THEN
      REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM;
                  ARITH_RULE `SUC k + 1 = SUC(k + 1)`; EXP] THEN
      GEN_TAC THEN MATCH_MP_TAC(TAUT
       `(a ==> b \/ c)
        ==> p /\ a /\ e ==> (p /\ b /\ e) \/ (c /\ a /\ e)`) THEN
      ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_ADD_LDISTRIB] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REWRITE_TAC[GSYM REAL_OF_NUM_POW; GSYM REAL_OF_NUM_SUC] THEN
    SIMP_TAC[LOG_POW; REAL_ARITH `&0 < &2`; GSYM REAL_OF_NUM_ADD] THEN
    MP_TAC(SPECL [`2`; `(&k + &1) * log(&2)`; `&k + &1`] REAL_POW_LE2) THEN
    MP_TAC(SPECL [`&k + &1`; `log(&2)`] REAL_LE_MUL) THEN
    MP_TAC(SPECL [`&k + &1`; `log(&2)`; `&1`] REAL_LE_LMUL) THEN
    MP_TAC(SPEC `&k` REAL_LE_POW_2) THEN MP_TAC(SPEC `k:num` REAL_POS) THEN
    MP_TAC LOG_2_BOUNDS THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `N:num` THEN DISCH_TAC THEN
  MP_TAC(SPEC `&N` PGS_DYADIC_SCALE) THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LE; REAL_OF_NUM_LT] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
  TRANS_TAC REAL_LE_TRANS `C * &k pow 3` THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `k:num`) THEN
    MATCH_MP_TAC(REAL_ARITH `a <= b ==> b <= c ==> a <= c`) THEN
    REWRITE_TAC[REAL_OF_NUM_LE] THEN MATCH_MP_TAC CARD_SUBSET THEN
    REWRITE_TAC[fin; SUBSET; IN_ELIM_THM] THEN GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LET_TRANS];
    REWRITE_TAC[REAL_ARITH `(&8 * c) * l pow 3 = c * (&2 * l) pow 3`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[REAL_POS]]);;

prioritize_real();;
prioritize_num();;
