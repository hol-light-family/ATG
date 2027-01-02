(* ========================================================================= *)
(* Primes that are not Wall-Sun-Sun primes, from the abc conjecture: the     *)
(* primes p <= x such that p^2 does not divide F(p - 1) F(p + 1), where F    *)
(* is the Fibonacci sequence, are at least c log x.                          *)
(*                                                                           *)
(*   ABC_APP_NON_WALL_SUN_SUN_COUNT                                          *)
(*     |- ?c X. &0 < c /\                                                    *)
(*              !x. X <= x                                                   *)
(*                  ==> c * log x                                            *)
(*                      <= &(CARD {p | prime p /\ &p <= x /\                 *)
(*                                     ~(p EXP 2 divides                     *)
(*                                       fib(p - 1) * fib(p + 1))})          *)
(*   ABC_APP_NON_WALL_SUN_SUN                                                *)
(*     |- INFINITE {p | prime p /\                                           *)
(*                      ~(p EXP 2 divides fib(p - 1) * fib(p + 1))}          *)
(*                                                                           *)
(* In words: write F(n) for the n-th Fibonacci number. A prime p is called a *)
(* Wall-Sun-Sun prime if p^2 divides F(p - (5/p)), where (5/p) is the        *)
(* Legendre symbol (1 for p = 1 or 4 modulo 5, -1 for p = 2 or 3 modulo 5,   *)
(* and 0 for p = 5). There are c > 0 and X such that for all x >= X at least *)
(* c log x primes p <= x are not Wall-Sun-Sun primes; in particular these    *)
(* primes are infinitely many. The statements have no hypothesis: the abc    *)
(* conjecture is a theorem of this repository (ABC_RATIONAL_REDUCTION of     *)
(* ABC/abc_rational_deduction.ml), cited here through                        *)
(* ABC_APP_POWERFUL_LUCAS_RADICAL of Extras/abc_app_powerful_terms.ml. The   *)
(* constants c and X are only said to exist (X comes from the constant of    *)
(* the abc theorem), and the count is c log x and no more. No Wall-Sun-Sun   *)
(* prime is known.                                                           *)
(*                                                                           *)
(* The primes are named after D. D. Wall (see "Fibonacci series modulo m",   *)
(* American Mathematical Monthly 67 (1960), 525-532) and Z.-H. Sun and       *)
(* Z.-W. Sun (1992). The argument is that of J. H. Silverman for the         *)
(* Wieferich primes (see "Wieferich's criterion and the abc-conjecture",     *)
(* Journal of Number Theory 30 (1988), 226-237; in this repository it is     *)
(* Extras/abc_app_silverman.ml), with the Fibonacci numbers in the place of  *)
(* the numbers a^n - 1 and the rank of p in the place of the order of a      *)
(* modulo p. For the abc conjecture and the Fibonacci sequence see also      *)
(* P. Ribenboim and P. G. Walsh (1999), cited at the head of                 *)
(* Extras/abc_app_powerful_terms.ml.                                         *)
(*                                                                           *)
(* Three steps are stated for themselves; the first two use no hypothesis,   *)
(* the third is from abc:                                                    *)
(*                                                                           *)
(*   FIB_RANK_LIFT                                                           *)
(*     |- !p n j. prime p /\ p divides fib n /\ ~(p divides j) /\            *)
(*                p EXP 2 divides fib(n * j)                                 *)
(*                ==> p EXP 2 divides fib n                                  *)
(*   ABC_APP_NON_WSS_PRIME                                                   *)
(*     |- !p n. prime p /\ 1 <= n /\ p divides fib n /\                      *)
(*              ~(p EXP 2 divides fib n) /\                                  *)
(*              (!i. 1 <= i /\ i < n ==> ~(p divides fib i))                 *)
(*              ==> ~(p EXP 2 divides fib(p - 1) * fib(p + 1))               *)
(*   ABC_APP_FIBONACCI_PRIMITIVE                                             *)
(*     |- ?N. !n. N <= n /\                                                  *)
(*                sum {q | prime q /\ q divides n} (\q. inv(&q)) <= &7 / &8  *)
(*                ==> ?p. prime p /\ p divides fib n /\                      *)
(*                        ~(p EXP 2 divides fib n) /\                        *)
(*                        (!i. 1 <= i /\ i < n ==> ~(p divides fib i))       *)
(*                                                                           *)
(* In words: call the least n >= 1 with p | F(n) the rank of p. If p         *)
(* divides F(n) but not j, and p^2 divides F(n j), then p^2 divides F(n).    *)
(* A prime that divides F(n) exactly once (p^2 does not divide it), where n  *)
(* is its rank, is not a Wall-Sun-Sun prime. Write s(n) for the sum of 1/q   *)
(* over the primes q that divide n: for every large n with s(n) <= 7/8 some  *)
(* prime of rank n divides F(n) exactly once.                                *)
(*                                                                           *)
(* In the statements:                                                        *)
(*                                                                           *)
(* - p, n, i, j and q are natural numbers, & embeds them in the real         *)
(*   numbers, c, X and x are real numbers, and log is the natural logarithm. *)
(*   The subtraction of natural numbers is cut off at 0; for a prime p the   *)
(*   index p - 1 is at least 1.                                              *)
(* - fib (Examples/gcdrecurrence.ml of HOL Light) is the Fibonacci           *)
(*   sequence: fib 0 = 0, fib 1 = 1 and fib(n + 2) = fib(n + 1) + fib n.     *)
(* - The condition that p^2 divides F(p - 1) F(p + 1) says that p is a       *)
(*   Wall-Sun-Sun prime, without the Legendre symbol: p divides              *)
(*   F(p - (5/p)) (the law of apparition, which is not proved here and not   *)
(*   used), and for a prime p other than 5 the other one of F(p - 1) and     *)
(*   F(p + 1) is prime to p, as the two numbers are coprime. The primes 2    *)
(*   and 5 are not Wall-Sun-Sun primes (F(3) = 2 and F(5) = 5), and they     *)
(*   are counted: 4 does not divide F(1) F(3) = 2, and 25 does not divide    *)
(*   F(4) F(6) = 24.                                                         *)
(* - abc_radical m (ABC/abc_basic.ml) is the radical of m, the product of    *)
(*   the primes that divide m, written rad(m) below.                         *)
(*                                                                           *)
(* The route.                                                                *)
(* - The addition formula (FIB_ADD), over the integers, by induction on n:   *)
(*     F(m + n) = F(m) (F(n + 1) - F(n)) + F(m + 1) F(n).                    *)
(* - The multiples (FIB_MULTIPLE_CONG). F(n (j + 1)) is                      *)
(*   (j + 1) F(n) F(n + 1)^j modulo F(n)^2, by induction on j together with  *)
(*   F(n (j + 1) + 1) = F(n + 1)^(j + 1) modulo F(n).                        *)
(* - The lift (FIB_RANK_LIFT). Let p divide F(n) but not j, and let p^2      *)
(*   divide F(n j). Then p^2 divides j F(n) F(n + 1)^(j - 1), and F(n + 1)   *)
(*   is prime to F(n) (GCD_FIB of Examples/gcdrecurrence.ml: the gcd of      *)
(*   F(m) and F(n) is F(gcd(m,n))). So p^2 divides F(n). This is the         *)
(*   analogue of ABC_APP_WIEFERICH_LIFT of Extras/abc_app_silverman.ml.      *)
(* - The rank (FIB_RANK_DIVIDES). If n is the rank of p and p divides F(m),  *)
(*   then p divides F(gcd(n,m)), so that gcd(n,m) = n: n divides m.          *)
(* - Not Wall-Sun-Sun (ABC_APP_NON_WSS_PRIME). Let n be the rank of p, and   *)
(*   let p^2 not divide F(n). If p^2 divides F(m), m >= 1, then m = n j by   *)
(*   the rank, and p divides j by the lift: p divides m. But p divides       *)
(*   neither p - 1 nor p + 1, and F(p - 1) and F(p + 1) are coprime (their   *)
(*   gcd is F(1) or F(2)): p^2 divides neither of them, and so not their     *)
(*   product (PRIME_DIVPROD_POW of Library/prime.ml).                        *)
(* - The growth (FIB_EXP_BOUNDS): (8/5)^n <= F(n + 2) and F(n) <= (13/8)^n,  *)
(*   by induction, as (8/5)^2 < 8/5 + 1 and (13/8)^2 > 13/8 + 1.             *)
(* - The primes of a smaller rank (FIB_PROPER_RANK, FIB_PROPER_RANKS). Let p *)
(*   divide F(n) and F(i) with 1 <= i < n. Then p divides F(g) for           *)
(*   g = gcd(i,n), a divisor of n other than n, which divides n/q for a      *)
(*   prime q that divides n (DIVIDES_EQ_PRIME_COFACTORS of                   *)
(*   Library/prime.ml); so p divides F(n/q) (DIVIDES_FIB). Hence a product   *)
(*   of distinct primes of this kind divides the product of the numbers      *)
(*   F(n/q) over the primes q that divide n, and is at most (13/8)^k, where  *)
(*   k is the sum of the n/q; and 8 k <= 7 n if s(n) <= 7/8.                 *)
(* - The radical, from abc (ABC_APP_POWERFUL_LUCAS_RADICAL of                *)
(*   Extras/abc_app_powerful_terms.ml). Let f >= 1, and let                  *)
(*   5 f^2 + 4 = m^2 or m^2 + 4 = 5 f^2; every F(n) is such an f, with the   *)
(*   Lucas number m = 2 F(n + 1) - F(n) (FIB_LUCAS_SQUARE of the same        *)
(*   file). Then for every e > 0 there is K, which does not depend on f,     *)
(*   with f^(1 - e) < K rad(f)^(1 + e).                                      *)
(* - A prime of rank n (ABC_APP_FIBONACCI_PRIMITIVE). Let s(n) <= 7/8, let   *)
(*   F = F(n), u the product of the primes that divide F exactly once, and   *)
(*   suppose that none of them has the rank n. Then u <= (13/8)^k with       *)
(*   8 k <= 7 n. Now rad(F)^2 <= u F (ABC_APP_SILVERMAN_RADICAL_EXACT of     *)
(*   Extras/abc_app_silverman.ml) and (8/5)^(n - 2) <= F. With e = 1/50,     *)
(*   in logarithms:                                                          *)
(*     49 log F < 50 log K + 51 log rad(F)                                   *)
(*              <= 50 log K + (51/2) (log u + log F),                        *)
(*   so that 47 log F < 100 log K + 51 log u, and                            *)
(*     376 (n - 2) log(8/5) < 800 log K + 408 k log(13/8)                    *)
(*                          <= 800 log K + 357 n log(13/8).                  *)
(*   As 2 (13/8)^357 <= (8/5)^376, this gives                                *)
(*     n log 2 < 800 log K + 752 log(8/5).                                   *)
(*   Beyond this bound there is a prime as claimed. (The exponent 1 + e      *)
(*   must be near 1 here: the equation of the Lucas numbers costs a factor   *)
(*   of about F^(4 e), and the argument needs (1 - 3 e)/(1 + e) > 7/8 at     *)
(*   the least.)                                                             *)
(* - The count (ABC_APP_NON_WALL_SUN_SUN_COUNT), by                          *)
(*   ABC_APP_SILVERMAN_COUNT of Extras/abc_app_silverman.ml, which rests on  *)
(*   the density of the n with s(n) <= 7/8: the prime p of the last step     *)
(*   for n is not a Wall-Sun-Sun prime, its rank is n, so that different n   *)
(*   have different primes, and p <= F(n) <= 2^n.                            *)
(* - The infinitude (ABC_APP_NON_WALL_SUN_SUN): a finite set of such primes  *)
(*   would bound c log x (ABC_APP_SILVERMAN_COUNT_INFINITE of the same       *)
(*   file).                                                                  *)
(*                                                                           *)
(* The lemmas with the prefix FIB_ and ABC_APP_NON_WSS_PRIME use HOL Light's *)
(* library alone; the theorems after them use the abc conjecture.            *)
(*                                                                           *)
(* The file needs the proof of the abc conjecture with the library for its   *)
(* applications (ABC/abc_basic.ml: the radical with ABC_RADICAL_POS;         *)
(* Extras/abc_app_silverman.ml: ABC_APP_SILVERMAN_RADICAL_EXACT,             *)
(* ABC_APP_SILVERMAN_COUNT and ABC_APP_SILVERMAN_COUNT_INFINITE;             *)
(* Extras/abc_app_powerful_terms.ml: FIB_LUCAS_SQUARE and                    *)
(* ABC_APP_POWERFUL_LUCAS_RADICAL). Of HOL Light it uses                     *)
(* Examples/gcdrecurrence.ml (fib with GCD_FIB, DIVIDES_FIB, FIB_EQ_0,       *)
(* FIB_EQ_1), Library/prime.ml (the two lemmas named in the route),          *)
(* Multivariate/transcendentals.ml (log and the powers x rpow t of real      *)
(* numbers) and, through Extras/abc_app_silverman.ml, Library/products.ml    *)
(* (EXP_NSUM, NPRODUCT_LE, NPRODUCT_MUL, NPRODUCT_POS_LT), 100/bertrand.ml   *)
(* (NPRODUCT_PRIMES_DIVIDES), Sieve/characters.ml                            *)
(* (DIVIDES_NPRODUCT_ELEMENT) and Sieve/nt.ml (FINITE_PRIME_DIVISORS).       *)
(* Priority: num. At its end the file hides the names fib, pellx and pelly   *)
(* of Examples/gcdrecurrence.ml again, as Extras/abc_app_powerful_terms.ml   *)
(* does; after its needs lines it makes fib visible.                         *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_basic.ml";;
type_invention_error := false;;
needs "Extras/abc_app_silverman.ml";;
type_invention_error := false;;
needs "Extras/abc_app_powerful_terms.ml";;
type_invention_error := false;;
needs "Library/prime.ml";;
type_invention_error := false;;
needs "Multivariate/transcendentals.ml";;
type_invention_error := false;;
needs "Examples/gcdrecurrence.ml";;

(* The name fib is made visible (the file hides it again at its end), so     *)
(* that the file can be read a second time in one session.                   *)
unhide_constant "fib";;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The Fibonacci numbers: the addition formula, the lift, the rank.          *)
(* ------------------------------------------------------------------------- *)

(* The addition formula F(m + n) = F(m) F(n - 1) + F(m + 1) F(n), with       *)
(* F(n + 1) - F(n) for F(n - 1), over the integers; by induction on n.       *)

let FIB_ADD = prove
 (`!m n. &(fib(m + n)):int =
         &(fib m) * (&(fib(n + 1)) - &(fib n)) + &(fib(m + 1)) * &(fib n)`,
  ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN INDUCT_TAC THEN GEN_TAC THENL
   [REWRITE_TAC[ADD_CLAUSES; fib] THEN INT_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m + 1`) THEN
  REWRITE_TAC[ARITH_RULE `(m + 1) + n = m + SUC n /\ (m + 1) + 1 = m + 2 /\
                          SUC n + 1 = n + 2`] THEN
  REWRITE_TAC[ADD1; fib; GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC);;

(* F(n (j + 1)) is (j + 1) F(n) F(n + 1)^j modulo F(n)^2; by induction on j  *)
(* together with F(n (j + 1) + 1) = F(n + 1)^(j + 1) modulo F(n).            *)

let FIB_MULTIPLE_CONG = prove
 (`!n j. ?e:int. &(fib(n * (j + 1))) =
                 &(j + 1) * &(fib n) * &(fib(n + 1)) pow j +
                 &(fib n) pow 2 * e`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `!j. (?e:int. &(fib(n * (j + 1))) =
                 &(j + 1) * &(fib n) * &(fib(n + 1)) pow j +
                 &(fib n) pow 2 * e) /\
        (?d:int. &(fib(n * (j + 1) + 1)) =
                 &(fib(n + 1)) pow (j + 1) + &(fib n) * d)`
   (fun th -> MESON_TAC[th]) THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[ADD_CLAUSES; MULT_CLAUSES; INT_POW; INT_POW_1] THEN
    CONJ_TAC THEN EXISTS_TAC `&0:int` THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  POP_ASSUM(CONJUNCTS_THEN2 (X_CHOOSE_TAC `e:int`) (X_CHOOSE_TAC `d:int`)) THEN
  REWRITE_TAC[ARITH_RULE `n * (SUC j + 1) = n * (j + 1) + n`;
              ARITH_RULE `(n * (j + 1) + n) + 1 = n * (j + 1) + n + 1`] THEN
  REWRITE_TAC[SPECL [`n * (j + 1)`; `n:num`] FIB_ADD;
              SPECL [`n * (j + 1)`; `n + 1`] FIB_ADD] THEN
  ASM_REWRITE_TAC[ARITH_RULE `(n + 1) + 1 = n + 2`; fib;
                  GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_SUC] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `--(&j + &1) * &(fib(n + 1)) pow j +
                e * (&(fib(n + 1)) - &(fib n)) + d:int`;
    EXISTS_TAC `(&j + &1) * &(fib n) * &(fib(n + 1)) pow j +
                &(fib n) pow 2 * e + d * &(fib(n + 1)):int`] THEN
  REWRITE_TAC[ADD1; INT_POW_ADD; INT_POW_1] THEN INT_ARITH_TAC);;

(* The lift: if p divides F(n), p does not divide j and p^2 divides F(n j),  *)
(* then p^2 divides F(n). For p^2 divides j F(n) F(n + 1)^(j - 1), and       *)
(* F(n + 1) is coprime to F(n).                                              *)

let FIB_RANK_LIFT = prove
 (`!p n j. prime p /\ p divides fib n /\ ~(p divides j) /\
           p EXP 2 divides fib(n * j)
           ==> p EXP 2 divides fib n`,
  REPEAT GEN_TAC THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `i:num` SUBST1_TAC)
   (SPEC `j:num` num_CASES) THEN
  REWRITE_TAC[DIVIDES_0; ADD1] THEN STRIP_TAC THEN
  X_CHOOSE_TAC `e:int` (SPECL [`n:num`; `i:num`] FIB_MULTIPLE_CONG) THEN
  SUBGOAL_THEN `coprime(p,fib(n + 1)) /\ coprime(p,i + 1)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[PRIME_COPRIME_EQ]] THEN
    MP_TAC(SPECL [`n:num`; `n + 1`] GCD_FIB) THEN
    SUBGOAL_THEN `gcd(n,n + 1) = 1` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM COPRIME_GCD] THEN CONV_TAC NUMBER_RULE; ALL_TAC] THEN
    REWRITE_TAC[fib; GSYM COPRIME_GCD] THEN
    UNDISCH_TAC `p divides fib n` THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `p EXP 2 divides (i + 1) * fib n * fib(n + 1) EXP i`
  MP_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`p EXP 2 divides fib(n * (i + 1))`; `p divides fib n`] THEN
    REWRITE_TAC[num_divides; GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_POW] THEN
    FIRST_X_ASSUM SUBST1_TAC THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(p EXP 2,(i + 1) * fib(n + 1) EXP i)` MP_TAC THENL
   [ASM_REWRITE_TAC[COPRIME_LEXP; COPRIME_RMUL; COPRIME_REXP];
    CONV_TAC NUMBER_RULE]);;

(* The rank: if n >= 1 is the least index with p | F(n), then n divides      *)
(* every m with p | F(m). For p divides F(gcd(n,m)) (GCD_FIB).               *)

let FIB_RANK_DIVIDES = prove
 (`!p n m. 1 <= n /\ p divides fib n /\
           (!i. 1 <= i /\ i < n ==> ~(p divides fib i)) /\
           p divides fib m
           ==> n divides m`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `p divides fib(gcd(n,m))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM GCD_FIB; DIVIDES_GCD]; ALL_TAC] THEN
  SUBGOAL_THEN `gcd(n,m) = n` (fun th -> MESON_TAC[th; GCD]) THEN
  MATCH_MP_TAC(ARITH_RULE `g <= n /\ ~(g < n) ==> g = n`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC DIVIDES_LE_IMP THEN REWRITE_TAC[GCD] THEN ASM_ARITH_TAC;
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `gcd(n:num,m)`) THEN
    ASM_REWRITE_TAC[ARITH_RULE `1 <= g <=> ~(g = 0)`; GCD_ZERO] THEN
    ASM_ARITH_TAC]);;

(* A prime p that divides F(n) exactly once, where n >= 1 is the least       *)
(* index with p | F(n), is not a Wall-Sun-Sun prime. For p^2 | F(m) with     *)
(* m >= 1 forces p | m, by the rank and the lift; p divides neither p - 1    *)
(* nor p + 1; and F(p - 1) and F(p + 1) are coprime.                         *)

let ABC_APP_NON_WSS_PRIME = prove
 (`!p n. prime p /\ 1 <= n /\ p divides fib n /\ ~(p EXP 2 divides fib n) /\
         (!i. 1 <= i /\ i < n ==> ~(p divides fib i))
         ==> ~(p EXP 2 divides fib(p - 1) * fib(p + 1))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  SUBGOAL_THEN
   `!m. 1 <= m /\ ~(p divides m) ==> ~(p EXP 2 divides fib m)`
  ASSUME_TAC THENL
   [X_GEN_TAC `m:num` THEN REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`p:num`; `n:num`; `m:num`] FIB_RANK_DIVIDES) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `p EXP 2 divides fib m` THEN CONV_TAC NUMBER_RULE;
      REWRITE_TAC[divides]] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` SUBST_ALL_TAC) THEN
    MP_TAC(SPECL [`p:num`; `n:num`; `j:num`] FIB_RANK_LIFT) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(p divides n * j)` THEN REWRITE_TAC[CONTRAPOS_THM] THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(fib(p - 1),fib(p + 1))` ASSUME_TAC THENL
   [REWRITE_TAC[COPRIME_GCD; GCD_FIB; FIB_EQ_1] THEN
    SUBGOAL_THEN `gcd(p - 1,p + 1) divides 2` MP_TAC THENL
     [SUBGOAL_THEN `p + 1 = (p - 1) + 2` SUBST1_TAC THENL
       [ASM_ARITH_TAC; CONV_TAC NUMBER_RULE];
      MESON_TAC[PRIME_2; prime]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`2`; `p:num`; `fib(p - 1)`; `fib(p + 1)`]
    PRIME_DIVPROD_POW) THEN
  ASM_REWRITE_TAC[DE_MORGAN_THM] THEN CONJ_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  (CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC]) THENL
   [DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE);
    REWRITE_TAC[NUMBER_RULE `p divides p + 1 <=> p divides 1`;
                DIVIDES_ONE]] THEN
  ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The growth, and the primes of a smaller rank.                             *)
(* ------------------------------------------------------------------------- *)

(* (8/5)^n <= F(n + 2) and F(n) <= (13/8)^n, by induction: (8/5)^2 is below  *)
(* 8/5 + 1 and (13/8)^2 is above 13/8 + 1.                                   *)

let FIB_EXP_BOUNDS = prove
 (`!n. 8 EXP n <= 5 EXP n * fib(n + 2) /\ 8 EXP n * fib n <= 13 EXP n`,
  SUBGOAL_THEN
   `!n. (5 * 8 EXP n <= 8 * 5 EXP n * fib(n + 1) /\
         8 EXP n <= 5 EXP n * fib(n + 2)) /\
        8 EXP n * fib n <= 13 EXP n /\
        8 EXP (n + 1) * fib(n + 1) <= 13 EXP (n + 1)`
   (fun th -> MESON_TAC[th]) THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[fib; ADD_CLAUSES; EXP] THEN CONV_TAC NUM_REDUCE_CONV;
    POP_ASSUM MP_TAC] THEN
  REWRITE_TAC[ARITH_RULE `SUC n + 1 = n + 2 /\ SUC n + 2 = (n + 1) + 2`] THEN
  REWRITE_TAC[ADD1; fib; ARITH_RULE `(n + 1) + 1 = n + 2`; EXP_ADD] THEN
  REWRITE_TAC[fib] THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

(* Let p divide F(n) and F(i) with 1 <= i < n. Then p divides F(n/q) for a   *)
(* prime q that divides n: p divides F(g) for g = gcd(i,n), a divisor of n   *)
(* other than n, which divides n/q for such a q.                             *)

let FIB_PROPER_RANK = prove
 (`!n p i. 1 <= i /\ i < n /\ p divides fib n /\ p divides fib i
           ==> p divides nproduct {q | prime q /\ q divides n}
                                  (\q. fib(n DIV q))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?q. prime q /\ q divides n /\ gcd(i,n) divides n DIV q`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`gcd(i:num,n)`; `n:num`] DIVIDES_EQ_PRIME_COFACTORS) THEN
    REWRITE_TAC[GCD] THEN
    MATCH_MP_TAC(TAUT `~q /\ (~p ==> r) ==> (p ==> q) ==> r`) THEN
    CONJ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
    MP_TAC(SPECL [`gcd(i:num,n)`; `i:num`] DIVIDES_LE) THEN
    REWRITE_TAC[GCD] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `fib(gcd(i,n))` THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[GSYM GCD_FIB; DIVIDES_GCD]; ALL_TAC] THEN
  MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `fib(n DIV q)` THEN
  ASM_REWRITE_TAC[DIVIDES_FIB] THEN
  MP_TAC(ISPECL
   [`{q | prime q /\ q divides n}`; `q:num`; `\q. fib(n DIV q)`]
   DIVIDES_NPRODUCT_ELEMENT) THEN
  ASM_SIMP_TAC[FINITE_PRIME_DIVISORS; IN_ELIM_THM;
               ARITH_RULE `i < n ==> ~(n = 0)`]);;

(* Let s(n) <= 7/8 for the sum s(n) of 1/q over the primes q that divide n.  *)
(* Then a product of distinct primes that divide F(n) and an F(i) with       *)
(* 1 <= i < n is at most (13/8)^k for a k with 8 k <= 7 n: it divides the    *)
(* product of the F(n/q), and k is the sum of the n/q.                       *)

let FIB_PROPER_RANKS = prove
 (`!n s. ~(n = 0) /\
         sum {q | prime q /\ q divides n} (\q. inv(&q)) <= &7 / &8 /\
         FINITE s /\
         (!p. p IN s
              ==> prime p /\ p divides fib n /\
                  ?i. 1 <= i /\ i < n /\ p divides fib i)
         ==> ?k. 8 * k <= 7 * n /\
                 8 EXP k * nproduct s (\p. p) <= 13 EXP k`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `nsum {q | prime q /\ q divides n} (\q. n DIV q)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_MUL] THEN
    ASM_SIMP_TAC[REAL_OF_NUM_SUM; FINITE_PRIME_DIVISORS] THEN
    TRANS_TAC REAL_LE_TRANS
     `&8 * &n * sum {q | prime q /\ q divides n} (\q. inv(&q))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_LE THEN
      ASM_SIMP_TAC[FINITE_PRIME_DIVISORS; IN_ELIM_THM] THEN
      X_GEN_TAC `q:num` THEN STRIP_TAC THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
      ASM_SIMP_TAC[GSYM real_div; REAL_LE_RDIV_EQ; REAL_OF_NUM_LT; LT_NZ;
                   PRIME_IMP_NZ] THEN
      REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_LE] THEN
      MESON_TAC[DIV_MUL_LE; MULT_SYM];
      MATCH_MP_TAC(REAL_ARITH
       `n * t <= n * &7 / &8 ==> &8 * n * t <= &7 * n`) THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_POS]];
    ALL_TAC] THEN
  TRANS_TAC LE_TRANS
   `8 EXP nsum {q | prime q /\ q divides n} (\q. n DIV q) *
    nproduct {q | prime q /\ q divides n} (\q. fib(n DIV q))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[LE_MULT_LCANCEL] THEN DISJ2_TAC THEN
    MATCH_MP_TAC DIVIDES_LE_IMP THEN CONJ_TAC THENL
     [MATCH_MP_TAC NPRODUCT_PRIMES_DIVIDES THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[FIB_PROPER_RANK];
      MATCH_MP_TAC(TAUT `~p ==> p ==> q`) THEN
      REWRITE_TAC[GSYM LT_NZ] THEN MATCH_MP_TAC NPRODUCT_POS_LT THEN
      ASM_SIMP_TAC[FINITE_PRIME_DIVISORS; IN_ELIM_THM; LT_NZ; FIB_EQ_0;
                   DIV_EQ_0; PRIME_IMP_NZ; NOT_LT] THEN
      ASM_MESON_TAC[DIVIDES_LE]];
    ASM_SIMP_TAC[EXP_NSUM; FINITE_PRIME_DIVISORS; GSYM NPRODUCT_MUL] THEN
    MATCH_MP_TAC NPRODUCT_LE THEN
    ASM_SIMP_TAC[FINITE_PRIME_DIVISORS; FIB_EXP_BOUNDS]]);;

(* ------------------------------------------------------------------------- *)
(* From abc: a prime of rank n that divides F(n) exactly once.               *)
(* ------------------------------------------------------------------------- *)

(* For all large n with s(n) <= 7/8 some prime p divides F(n) exactly once   *)
(* and no F(i) with 1 <= i < n. With F = F(n), r = rad(F) and u the product  *)
(* of the primes that divide F exactly once, in logarithms:                  *)
(*   49 log F < 50 log K + 51 log r        (from abc, with e = 1/50)         *)
(*   2 log r <= log u + log F              (rad(F)^2 <= u F)                 *)
(*   log u <= k log(13/8), 8 k <= 7 n      (if there is no such prime)       *)
(*   (n - 2) log(8/5) <= log F                                               *)
(*   357 log(13/8) + log 2 <= 376 log(8/5) (2 13^357 5^376 <= 8^733).        *)
(* So n log 2 < 800 log K + 752 log(8/5).                                    *)

let ABC_APP_FIBONACCI_PRIMITIVE = prove
 (`?N. !n. N <= n /\
           sum {q | prime q /\ q divides n} (\q. inv(&q)) <= &7 / &8
           ==> ?p. prime p /\ p divides fib n /\ ~(p EXP 2 divides fib n) /\
                   (!i. 1 <= i /\ i < n ==> ~(p divides fib i))`,
  X_CHOOSE_THEN `K:real` STRIP_ASSUME_TAC
   (CONV_RULE REAL_RAT_REDUCE_CONV
     (SPEC `&1 / &50` ABC_APP_POWERFUL_LUCAS_RADICAL)) THEN
  SUBGOAL_THEN
   `&0 < log(&2) /\ log(&8) <= log(&13) /\
    log(&2) + &357 * log(&13) + &376 * log(&5) <= &733 * log(&8)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LOG_POS_LT THEN REAL_ARITH_TAC;
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN REAL_ARITH_TAC;
      MP_TAC(SPECL [`&(2 * 13 EXP 357 * 5 EXP 376)`; `&(8 EXP 733)`]
        LOG_MONO_LE_IMP) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[REAL_OF_NUM_LT; REAL_OF_NUM_LE] THEN
        CONV_TAC NUM_REDUCE_CONV;
        SIMP_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW; LOG_MUL;
                 LOG_POW; REAL_LT_MUL; REAL_POW_LT; REAL_OF_NUM_LT; LT_NZ;
                 ARITH_EQ]]];
    ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_TAC `N:num` o
    SPEC `&800 * log K + &752 * (log(&8) - log(&5))` o
    MATCH_MP REAL_ARCH) THEN
  EXISTS_TAC `N + 2` THEN X_GEN_TAC `n:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  ABBREV_TAC
   `s = {p | prime p /\ p divides fib n /\ ~(p EXP 2 divides fib n)}` THEN
  SUBGOAL_THEN `~(n = 0) /\ 2 <= n /\ ~(fib n = 0)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[FIB_EQ_0] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(s:num->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{p | prime p /\ p divides fib n}` THEN
    ASM_SIMP_TAC[FINITE_PRIME_DIVISORS] THEN EXPAND_TAC "s" THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `s:num->bool`] FIB_PROPER_RANKS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "s" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_MESON_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC)] THEN
  MP_TAC(SPEC `fib n` ABC_APP_SILVERMAN_RADICAL_EXACT) THEN
  ASM_REWRITE_TAC[] THEN
  X_CHOOSE_TAC `m:num` (SPEC `n:num` FIB_LUCAS_SQUARE) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`fib n`; `m:num`]) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `u = nproduct s (\p. p)` THEN
  ABBREV_TAC `r = abc_radical(fib n)` THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `~(r = 0)` ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN REWRITE_TAC[REWRITE_RULE[LT_NZ] ABC_RADICAL_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(u = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `r EXP 2 <= 0 * fib n` THEN
    ASM_REWRITE_TAC[MULT_CLAUSES; LE; EXP_EQ_0];
    ALL_TAC] THEN
  MP_TAC(CONJUNCT1(SPEC `n - 2` FIB_EXP_BOUNDS)) THEN
  ASM_SIMP_TAC[SUB_ADD] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(&8 * &k) * (log(&13) - log(&8)) <= (&7 * &n) * (log(&13) - log(&8)) /\
    &N * log(&2) <= &n * log(&2) /\
    (log(&2) + &357 * log(&13) + &376 * log(&5)) * &n
    <= (&733 * log(&8)) * &n`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC[REAL_SUB_LE; REAL_LT_IMP_LE; REAL_POS; REAL_OF_NUM_MUL;
                 REAL_OF_NUM_LE] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `log(&(r EXP 2)) <= log(&(u * fib n)) /\
    log(&(8 EXP k * u)) <= log(&(13 EXP k)) /\
    log(&(8 EXP (n - 2))) <= log(&(5 EXP (n - 2) * fib n))`
  MP_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LE; REAL_OF_NUM_LT; LT_NZ; MULT_EQ_0;
                    EXP_EQ_0; ARITH_EQ];
    ALL_TAC] THEN
  MP_TAC(SPECL [`&(fib n) rpow (&49 / &50)`; `K * &r rpow (&51 / &50)`]
    LOG_MONO_LT_IMP) THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW;
               GSYM REAL_OF_NUM_SUB; LOG_MUL; LOG_POW; LOG_RPOW;
               RPOW_POS_LT; REAL_OF_NUM_LT; LT_NZ; REAL_LT_MUL; REAL_POW_LT;
               ARITH_EQ] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The primes that are not Wall-Sun-Sun primes: the count, and the           *)
(* infinitude.                                                               *)
(* ------------------------------------------------------------------------- *)

(* The count: the prime p of the step from abc for n is not a Wall-Sun-Sun   *)
(* prime, its rank (the least i >= 1 with p | F(i)) is n, and                *)
(* p <= F(n) <= 2^n.                                                         *)

let ABC_APP_NON_WALL_SUN_SUN_COUNT = prove
 (`?c X. &0 < c /\
         !x. X <= x
             ==> c * log x
                 <= &(CARD {p | prime p /\ &p <= x /\
                                ~(p EXP 2 divides fib(p - 1) * fib(p + 1))})`,
  MATCH_MP_TAC ABC_APP_SILVERMAN_COUNT THEN
  MAP_EVERY EXISTS_TAC [`\p. minimal i. 1 <= i /\ p divides fib i`; `2`] THEN
  REWRITE_TAC[LE_REFL] THEN
  X_CHOOSE_TAC `N:num` ABC_APP_FIBONACCI_PRIMITIVE THEN
  EXISTS_TAC `N + 1` THEN X_GEN_TAC `n:num` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ABC_APP_NON_WSS_PRIME THEN EXISTS_TAC `n:num` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    MATCH_MP_TAC MINIMAL_UNIQUE THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ASM_MESON_TAC[]];
    TRANS_TAC LE_TRANS `fib n` THEN CONJ_TAC THENL
     [MATCH_MP_TAC DIVIDES_LE_IMP THEN ASM_REWRITE_TAC[FIB_EQ_0] THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `8 EXP n * fib n <= 8 EXP n * 2 EXP n` MP_TAC THENL
     [TRANS_TAC LE_TRANS `13 EXP n` THEN
      REWRITE_TAC[FIB_EXP_BOUNDS; GSYM MULT_EXP] THEN
      MATCH_MP_TAC EXP_MONO_LE_IMP THEN ARITH_TAC;
      REWRITE_TAC[LE_MULT_LCANCEL; EXP_EQ_0; ARITH_EQ]]]);;

(* The infinitude: a finite set of such primes would bound c log x.          *)

let ABC_APP_NON_WALL_SUN_SUN = prove
 (`INFINITE {p | prime p /\ ~(p EXP 2 divides fib(p - 1) * fib(p + 1))}`,
  MATCH_MP_TAC ABC_APP_SILVERMAN_COUNT_INFINITE THEN
  REWRITE_TAC[ABC_APP_NON_WALL_SUN_SUN_COUNT]);;

(* ------------------------------------------------------------------------- *)
(* The names fib, pellx and pelly, which Examples/gcdrecurrence.ml defines,  *)
(* are hidden again, as at the end of Extras/abc_app_powerful_terms.ml: a    *)
(* file that is read after this one may have variables of these names, and   *)
(* they would be read as the constants. The theorems above are not touched   *)
(* and are printed as before.                                                *)
(* ------------------------------------------------------------------------- *)

do_list hide_constant ["fib"; "pellx"; "pelly"];;

prioritize_real();;
prioritize_num();;
