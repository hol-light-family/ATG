(* ========================================================================= *)
(* Artin's conjecture on primitive roots for every integer a other than -1   *)
(* and the squares, after Hooley: the number of the primes p <= x that have  *)
(* a as a primitive root is A(a) Li(x) + O(x log(log x) / log(x)^2) with a   *)
(* density A(a) > 0 that the theorems give, and a is a primitive root modulo *)
(* infinitely many primes exactly if it is not -1 and not a square.          *)
(*                                                                           *)
(*   ARTIN_PRIMITIVE_ROOT_HOOLEY                                             *)
(*     |- !a:int.                                                            *)
(*          ~(a = -- &1) /\ ~(?b. a = b pow 2)                               *)
(*          ==> ?A C.                                                        *)
(*                &0 < A /\                                                  *)
(*                !x. &3 <= x                                                *)
(*                    ==> abs(&(CARD {p | prime p /\ &p <= x /\              *)
(*                                        !n. (a pow n == &1) (mod &p) <=>   *)
(*                                            (p - 1) divides n}) -          *)
(*                            A * real_integral (real_interval[&2,x])        *)
(*                                              (\t. inv(log t)))            *)
(*                        <= C * x * log(log x) / log x pow 2                *)
(*   ARTIN_PRIMITIVE_ROOT                                                    *)
(*     |- !a:int.                                                            *)
(*          ~(a = -- &1) /\ ~(?b. a = b pow 2)                               *)
(*          ==> ?A. &0 < A /\                                                *)
(*                  ((\n. &(CARD {p | prime p /\ p <= n /\                   *)
(*                                    !m. (a pow m == &1) (mod &p) <=>       *)
(*                                        (p - 1) divides m}) *              *)
(*                        log(&n) / &n) ---> A) sequentially                 *)
(*   ARTIN_PRIMITIVE_ROOT_INFINITE                                           *)
(*     |- !a:int.                                                            *)
(*          INFINITE {p | prime p /\                                         *)
(*                        !n. (a pow n == &1) (mod &p) <=>                   *)
(*                            (p - 1) divides n} <=>                         *)
(*          ~(a = -- &1) /\ ~(?b. a = b pow 2)                               *)
(*   ARTIN_PRIMITIVE_ROOT_DENSITY                                            *)
(*     |- !a h s.                                                            *)
(*          (!q. prime q ==> ((?n. a = n pow q) <=> q divides h)) /\         *)
(*          ODD h /\                                                         *)
(*          squarefree(num_of_int(abs s)) /\ (?c. a = s * c pow 2)           *)
(*          ==> ?A C.                                                        *)
(*                &0 < A /\                                                  *)
(*                ((\N. (if (s == &1) (mod &4)                               *)
(*                       then &1 - mobius(num_of_int(abs s)) *               *)
(*                                 product {q | prime q /\ &q divides s}     *)
(*                                         (\q. &(gcd(h,q)) /                *)
(*                                              (&q * (&q - &1) -            *)
(*                                               &(gcd(h,q))))               *)
(*                       else &1) *                                          *)
(*                      product {q | prime q /\ q <= N}                      *)
(*                              (\q. &1 - &(gcd(h,q)) / (&q * (&q - &1))))   *)
(*                 ---> A) sequentially /\                                   *)
(*                ((\n. &(CARD {p | prime p /\ p <= n /\                     *)
(*                                  !m. (a pow m == &1) (mod &p) <=>         *)
(*                                      (p - 1) divides m}) *                *)
(*                      log(&n) / &n) ---> A) sequentially /\                *)
(*                !x. &3 <= x                                                *)
(*                    ==> abs(&(CARD {p | prime p /\ &p <= x /\              *)
(*                                        !n. (a pow n == &1) (mod &p) <=>   *)
(*                                            (p - 1) divides n}) -          *)
(*                            A * real_integral (real_interval[&2,x])        *)
(*                                              (\t. inv(log t)))            *)
(*                        <= C * x * log(log x) / log x pow 2                *)
(*   ARTIN_PRIMITIVE_ROOT_CONSTANT                                           *)
(*     |- ?A0. &0 < A0 /\                                                    *)
(*             ((\N. product {q | prime q /\ q <= N}                         *)
(*                           (\q. &1 - inv(&q * (&q - &1)))) ---> A0)        *)
(*             sequentially /\                                               *)
(*             !a h s.                                                       *)
(*                (the hypotheses of ARTIN_PRIMITIVE_ROOT_DENSITY)           *)
(*                ==> &0 < product {q | prime q /\ q divides h}              *)
(*                                 (\q. &q * (&q - &2) /                     *)
(*                                      (&q pow 2 - &q - &1)) *              *)
(*                         (the conditional of that theorem) /\              *)
(*                    ((\n. &(CARD {p | prime p /\ p <= n /\                 *)
(*                                      !m. (a pow m == &1) (mod &p) <=>     *)
(*                                          (p - 1) divides m}) *            *)
(*                          log(&n) / &n)                                    *)
(*                     ---> A0 *                                             *)
(*                          product {q | prime q /\ q divides h}             *)
(*                                  (\q. &q * (&q - &2) /                    *)
(*                                       (&q pow 2 - &q - &1)) *             *)
(*                          (the conditional of that theorem))               *)
(*                    sequentially                                           *)
(*                                                                           *)
(* In the usual notation. An integer a is a primitive root modulo a prime p  *)
(* if its powers give every residue modulo p that is prime to p, that is,    *)
(* if a^n == 1 (mod p) holds exactly for the n that p - 1 divides. Let       *)
(* N_a(x) be the number of the primes p <= x for which a is a primitive      *)
(* root. If a is not -1 and not a square (so not 0 or 1), there are numbers  *)
(* A > 0 and C with                                                          *)
(*                                                                           *)
(*   |N_a(x) - A Li(x)| <= C x log(log x) / log(x)^2   for all x >= 3,       *)
(*                                                                           *)
(* where Li(x) is the integral of 1 / log t from 2 to x; N_a(n) log(n) / n   *)
(* tends to A, so that by the prime number theorem a is a primitive root for *)
(* the proportion A of the primes; and a is a primitive root modulo          *)
(* infinitely many primes. Conversely -1 is a primitive root modulo 2 and 3  *)
(* only and a square modulo 2 at most. So a is a primitive root modulo       *)
(* infinitely many primes if and only if it is not -1 and not a square       *)
(* (ARTIN_PRIMITIVE_ROOT_INFINITE).                                          *)
(* The density A = A(a) is given by two numbers that belong to a: a natural  *)
(* number h whose prime divisors are exactly the primes q for which a is     *)
(* the q-th power of an integer (h is odd, as a is not a square), and the    *)
(* squarefree part s of a with its sign: a = s c^2 with |s| squarefree.      *)
(* With g(q) = gcd(h,q), which is q if q divides h and 1 if not,             *)
(*                                                                           *)
(*   A(a) = E * (the product over all primes q of 1 - g(q) / (q (q - 1))),   *)
(*                                                                           *)
(* where E = 1 if s is not 1 modulo 4, and if s == 1 (mod 4)                 *)
(*                                                                           *)
(*   E = 1 - mu(|s|) * (the product over the primes q that divide s of       *)
(*                      g(q) / (q (q - 1) - g(q)))                           *)
(*                                                                           *)
(* with the Moebius function mu (ARTIN_PRIMITIVE_ROOT_DENSITY). The factor   *)
(* at a prime q is 1 - 1/(q - 1) if q divides h and 1 - 1/(q (q - 1)) if     *)
(* not. In terms of Artin's constant A0, the product of the                  *)
(* 1 - 1/(q (q - 1)) over all primes q (A0 = 0.3739558...),                  *)
(*                                                                           *)
(*   A(a) = A0 * (the product over the primes q that divide h of             *)
(*                q (q - 2) / (q^2 - q - 1)) * E,                            *)
(*                                                                           *)
(* a positive rational multiple of A0 (ARTIN_PRIMITIVE_ROOT_CONSTANT). For   *)
(* a = 2, 3, 6, 7, 10 (h = 1, s = a not 1 modulo 4) the density is A0        *)
(* itself; for a = 5 it is (20/19) A0, for a = -3 it is (6/5) A0, for a = 8  *)
(* it is (3/5) A0. In the statements:                                        *)
(*                                                                           *)
(* - a is an integer (in a quotation the base must be annotated, a:int, or   *)
(*   it is read as a real number), a pow n its power,                        *)
(*   (a pow n == &1) (mod &p) a congruence of integers, and -- &1 is -1.     *)
(*   The set {p | prime p /\ &p <= x /\ !n. .. <=> (p - 1) divides n} is the *)
(*   set of the primes p <= x for which a is a primitive root. (For p = 2    *)
(*   these are the odd a.) ARTIN_PRIMITIVE_ROOT_ORDER of                     *)
(*   Extras/hooley_sieve.ml says that the condition is                       *)
(*   order p (num_of_int(a rem &p)) = p - 1, with the order of               *)
(*   Library/pocklington.ml of HOL Light.                                    *)
(* - A is given by its properties: it is positive, and it is the limit as N  *)
(*   grows of E times the product of the 1 - g(q) / (q (q - 1)) over the     *)
(*   primes q <= N. (f ---> l) sequentially is the convergence of a real     *)
(*   sequence (Multivariate/realanalysis.ml), product the product of real    *)
(*   numbers over a finite set, mobius the Moebius function of               *)
(*   Library/multiplicative.ml, & embeds the natural numbers in the real     *)
(*   numbers (in the integers where it stands beside a or s), inv is 1/x,    *)
(*   num_of_int(abs s) is the natural number |s|, and the real_integral is   *)
(*   Li(x).                                                                  *)
(* - h and s are variables with their properties as hypotheses; no           *)
(*   hypothesis is made on a apart from them. Such h and s exist if a is     *)
(*   not -1 and not a square (ARTIN_EXPONENT_EXISTS), and only then (the     *)
(*   squares are excluded as h is odd, -1 by ARTIN_EXPONENT_FACTS). Only     *)
(*   the prime divisors of h matter.                                         *)
(* - A0 is given by its properties too, as in ARTIN_PRIMITIVE_ROOT_2_HOOLEY  *)
(*   of Extras/artin_primitive_roots.ml; one A0 serves all a.                *)
(* - C is one constant for all x >= 3 (it depends on a). For x <= e the      *)
(*   logarithm of log x is not positive, so the statements begin at 3.       *)
(*                                                                           *)
(* E. Artin conjectured in 1927 that an integer a other than -1 and the      *)
(* squares is a primitive root modulo infinitely many primes, and that       *)
(* these primes have a density. C. Hooley proved this, with the error term   *)
(* above, from the Riemann hypothesis for the Dedekind zeta functions of     *)
(* the fields Q(zeta_k, a^(1/k)) ("On Artin's conjecture", Journal fuer die  *)
(* reine und angewandte Mathematik 225 (1967), 209-220). The extended        *)
(* Riemann hypothesis for Dedekind zeta functions is a theorem of this       *)
(* repository; it enters here through one statement only, the count of the   *)
(* primes that split completely in these fields (KUMMER_SPLIT_COUNT of       *)
(* Extras/kummer_split_primes.ml), so the statements have no hypothesis.     *)
(*                                                                           *)
(* The route. Let a, h and s be as above, e(k) = 2 if k is even,             *)
(* s == 1 (mod 4) and s divides k, e(k) = 1 if not, and                      *)
(* d(k) = gcd(h,k) e(k) / (k phi(k)), the inverse of the degree of           *)
(* Q(zeta_k, a^(1/k)) for squarefree k (KUMMER_DEGREE of                     *)
(* Extras/kummer_degree.ml).                                                 *)
(* - |a| >= 2, and s is not 1 (ARTIN_EXPONENT_FACTS): a is not a square, as  *)
(*   2 does not divide h; a is not -1, as -1 is the q-th power of -1 for     *)
(*   every odd prime q, and an odd h is not divisible by a prime q > h + 2   *)
(*   (EUCLID of Library/prime.ml); so |a| >= 2, as 0 and 1 are squares       *)
(*   (ARTIN_BASE_GE_2); and s = 1 would make a the square of c.              *)
(* - The sieve. ARTIN_HOOLEY_SIEVE of Extras/artin_primitive_roots.ml gives  *)
(*   the formula with a number A for a base a with |a| >= 2 and a function   *)
(*   d under three hypotheses:                                               *)
(*   (i) for squarefree k and x >= 2 the number of the primes p <= x with    *)
(*   p == 1 (mod k) and a^((p - 1)/k) == 1 (mod p) is d(k) Li(x) up to       *)
(*   C sqrt(x) log(k x). This is KUMMER_SPLIT_COUNT, whose error term        *)
(*   C sqrt(x) log(|a| k x) is at most |C| (1 + 2 log |a|) sqrt(x) log(k x), *)
(*   as 2 log(k x) >= 2 log 2 >= 1 (ARTIN_BASE_SPLIT_COUNT).                 *)
(*   (ii) d(q) <= B / q^2 for the primes q. Here gcd(h,q) <= h, e(q) <= 2    *)
(*   and q (q - 1) >= q^2 / 2, so B = 4 h serves (ARTIN_BASE_LOCAL_BOUND).   *)
(*   (iii) the sum of the mu(k) d(k) over the divisors k of the product of   *)
(*   the primes up to m is within B / m of A, for large m. This is           *)
(*   ARTIN_DENSITY_CONSTANT of Extras/artin_density.ml, from m = h + 2 |s|   *)
(*   on, which also says that A > 0 and that A is the limit of the           *)
(*   statement.                                                              *)
(* - N_a(n) log(n) / n tends to A (ARTIN_DENSITY_LIMIT of                    *)
(*   Extras/artin_primitive_roots.ml): ARTIN_PRIMITIVE_ROOT_DENSITY.         *)
(* - The products of the 1 - 1/(q (q - 1)) over the primes q <= N tend to    *)
(*   A0 > 0 (ARTIN_CONSTANT of Extras/hooley_sieve.ml), so the products of   *)
(*   the 1 - g(q) / (q (q - 1)) tend to R A0, where R is the product of the  *)
(*   q (q - 2) / (q^2 - q - 1) over the primes q that divide h               *)
(*   (ARTIN_LOCAL_LIMIT of Extras/artin_density.ml). So A = A0 R E, a limit  *)
(*   being unique, and R E > 0 as A > 0 and A0 > 0:                          *)
(*   ARTIN_PRIMITIVE_ROOT_CONSTANT.                                          *)
(* - The numbers h and s exist (ARTIN_EXPONENT_EXISTS). If a = n^q with      *)
(*   |a| >= 2 then |n| >= 2 and q < 2^q <= |a| (ARTIN_EXPONENT_BOUND), so    *)
(*   the numbers q for which a is a q-th power are finitely many, and some   *)
(*   number h has the primes among them as its prime divisors                *)
(*   (ARTIN_EXPONENT_PRIMES); 2 is not among them, so h is odd. s is the     *)
(*   squarefree part of a (INT_SQUAREFREE_DECOMPOSITION of                   *)
(*   Library/pocklington.ml). With them ARTIN_PRIMITIVE_ROOT_HOOLEY and      *)
(*   ARTIN_PRIMITIVE_ROOT are parts of ARTIN_PRIMITIVE_ROOT_DENSITY.         *)
(* - The converse cases. (-1)^2 = 1, so if -1 is a primitive root modulo p   *)
(*   then p - 1 divides 2 (ARTIN_MINUS_ONE_FINITE). Let a = b^2 be a         *)
(*   primitive root modulo an odd prime p = 2 m + 1. The order j of b        *)
(*   modulo p (ARTIN_ORDER_INT of Extras/hooley_sieve.ml) divides            *)
(*   2 (p - 1), as a^(p - 1) == 1; so it is not 0, b is prime to p           *)
(*   (ORDER_EQ_0), and j divides p - 1 = 2 m (ORDER_DIVIDES_PHI). Then       *)
(*   a^m = b^(2 m) == 1 and p - 1 would divide m (ARTIN_SQUARE_FINITE).      *)
(* - A sequence N_a(n) log(n) / n with a positive limit belongs to an        *)
(*   infinite set of primes (ARTIN_INFINITE of                               *)
(*   Extras/artin_primitive_roots.ml): ARTIN_PRIMITIVE_ROOT_INFINITE.        *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   ARTIN_BASE_GE_2           |a| >= 2 for a other than -1 and the squares  *)
(*   ARTIN_EXPONENT_FACTS      |a| >= 2 and s is not 1, for a, h and s as    *)
(*                             above                                         *)
(*   ARTIN_EXPONENT_PRIMES     the primes of a finite set of numbers are     *)
(*                             the prime divisors of a number                *)
(*   ARTIN_EXPONENT_BOUND      a = n^q with |a| >= 2 gives q < |a|           *)
(*   ARTIN_EXPONENT_EXISTS     h and s exist if a is not -1 and not a        *)
(*                             square                                        *)
(*   ARTIN_SQUARE_FINITE       a square is a primitive root modulo 2 at      *)
(*                             most                                          *)
(*   ARTIN_MINUS_ONE_FINITE    -1 is a primitive root modulo 2 and 3 only    *)
(*   ARTIN_BASE_SPLIT_COUNT    the count of KUMMER_SPLIT_COUNT with the      *)
(*                             error term C sqrt(x) log(k x), C for a        *)
(*   ARTIN_BASE_LOCAL_BOUND    d(q) <= 4 h / q^2 for a prime q               *)
(*                                                                           *)
(* Needs: Extras/kummer_split_primes.ml (KUMMER_SPLIT_COUNT),                *)
(* Extras/artin_primitive_roots.ml (ARTIN_HOOLEY_SIEVE, ARTIN_DENSITY_LIMIT, *)
(* ARTIN_INFINITE), Extras/hooley_sieve.ml (ARTIN_ORDER_INT, ARTIN_CONSTANT) *)
(* and Extras/artin_density.ml (ARTIN_DENSITY_CONSTANT, ARTIN_LOCAL_LIMIT).  *)
(* Of HOL Light: Library/prime.ml (EUCLID, PRIME_ODD, PRIME_2, PRIME_1,      *)
(* PRIME_GE_2, PRIME_IMP_NZ, PRIME_DIVPROD_EQ, DIVIDES_PRIME_PRIME,          *)
(* DIVIDES_2, DIVIDES_ZERO, DIVIDES_REFL, GCD_LE), Library/pocklington.ml    *)
(* (INT_SQUAREFREE_DECOMPOSITION, SQUAREFREE_0, PHI_PRIME, ORDER_EQ_0,       *)
(* ORDER_DIVIDES_PHI), Library/integer.ml (INT_CONG_REFL),                   *)
(* Library/multiplicative.ml (mobius),                                       *)
(* Multivariate/transcendentals.ml (LOG_MUL, LOG_POS, LOG_MONO_LE_IMP),      *)
(* Multivariate/metric.ml (TRIVIAL_LIMIT_SEQUENTIALLY),                      *)
(* Multivariate/realanalysis.ml (REALLIM_UNIQUE, REALLIM_LMUL) and           *)
(* Sieve/nt.ml (LOG_2_LOWER), with the files below them.                     *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/kummer_split_primes.ml";;
type_invention_error := false;;
needs "Extras/artin_primitive_roots.ml";;
type_invention_error := false;;
needs "Extras/hooley_sieve.ml";;
type_invention_error := false;;
needs "Extras/artin_density.ml";;
type_invention_error := false;;
needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/integer.ml";;
needs "Library/multiplicative.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Sieve/nt.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* An integer a other than -1 that is not a square has |a| >= 2: 0 and 1     *)
(* are squares.                                                              *)
(* ------------------------------------------------------------------------- *)

let ARTIN_BASE_GE_2 = prove
 (`!a:int. ~(a = -- &1) /\ ~(?b. a = b pow 2) ==> &2 <= abs a`,
  GEN_TAC THEN REWRITE_TAC[NOT_EXISTS_THM] THEN STRIP_TAC THEN
  MATCH_MP_TAC(INT_ARITH
   `~(a:int = &0) /\ ~(a = &1) /\ ~(a = -- &1) ==> &2 <= abs a`) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPEC `&0:int` th) THEN MP_TAC(SPEC `&1:int` th)) THEN
  CONV_TAC INT_REDUCE_CONV THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The base and the two numbers that belong to it. Let h be odd with the     *)
(* prime divisors that are the primes q for which a is a q-th power, and     *)
(* let a = s c^2. Then a is not a square, as 2 does not divide h; a is not   *)
(* -1, as -1 is the q-th power of -1 for a prime q > h + 2, which is odd     *)
(* and does not divide h; so |a| >= 2 (ARTIN_BASE_GE_2). And s is not 1, as  *)
(* a is not the square of c.                                                 *)
(* ------------------------------------------------------------------------- *)

let ARTIN_EXPONENT_FACTS = prove
 (`!a:int h s.
         (!q. prime q ==> ((?n. a = n pow q) <=> q divides h)) /\ ODD h /\
         (?c. a = s * c pow 2)
         ==> &2 <= abs a /\ ~(s = &1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    ASSUME_TAC)) THEN
  SUBGOAL_THEN `~(?b:int. a = b pow 2)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `2`) THEN UNDISCH_TAC `ODD h` THEN
    REWRITE_TAC[PRIME_2; DIVIDES_2; GSYM NOT_ODD] THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ARTIN_BASE_GE_2 THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC (SPEC `h + 2` EUCLID) THEN
    SUBGOAL_THEN `ODD q` ASSUME_TAC THENL
     [MP_TAC(SPEC `q:num` PRIME_ODD) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
      UNDISCH_TAC `q > h + 2` THEN ARITH_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC `!q. prime q ==> ((?n:int. a = n pow q) <=> q divides h)` THEN
    DISCH_THEN(MP_TAC o SPEC `q:num`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `p /\ ~q ==> ~(p <=> q)`) THEN CONJ_TAC THENL
     [EXISTS_TAC `-- &1:int` THEN
      ASM_REWRITE_TAC[INT_POW_NEG; INT_POW_ONE; GSYM NOT_ODD];
      DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
      UNDISCH_TAC `q > h + 2` THEN UNDISCH_TAC `ODD h` THEN
      ASM_CASES_TAC `h = 0` THEN ASM_REWRITE_TAC[ODD] THEN ARITH_TAC];
    DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `?c:int. a = &1 * c pow 2` THEN
    ASM_REWRITE_TAC[INT_MUL_LID]]);;

(* ------------------------------------------------------------------------- *)
(* For a finite set s of natural numbers there is a number h whose prime     *)
(* divisors are the primes in s: 1 for the empty set; and if h serves for    *)
(* s, then for s with a number q added q h serves if q is prime (a prime     *)
(* divides q h exactly if it is q or divides h), and h if not.               *)
(* ------------------------------------------------------------------------- *)

let ARTIN_EXPONENT_PRIMES = prove
 (`!s. FINITE s ==> ?h. !p. prime p ==> (p divides h <=> p IN s)`,
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[NOT_IN_EMPTY; IN_INSERT] THEN CONJ_TAC THENL
   [EXISTS_TAC `1` THEN REWRITE_TAC[DIVIDES_ONE] THEN MESON_TAC[PRIME_1];
    MAP_EVERY X_GEN_TAC [`q:num`; `s:num->bool`] THEN
    DISCH_THEN(X_CHOOSE_TAC `h:num` o CONJUNCT1) THEN
    ASM_CASES_TAC `prime q` THENL
     [EXISTS_TAC `q * h:num` THEN
      ASM_SIMP_TAC[PRIME_DIVPROD_EQ; DIVIDES_PRIME_PRIME];
      EXISTS_TAC `h:num` THEN ASM_MESON_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* If a = n^q and |a| >= 2 then q < |a|: |n| is not 0 or 1, as |a| would     *)
(* be at most 1, so |n| >= 2 and |a| = |n|^q >= 2^q > q (LT_POW2_REFL).      *)
(* ------------------------------------------------------------------------- *)

let ARTIN_EXPONENT_BOUND = prove
 (`!a:int n q. &2 <= abs a /\ a = n pow q ==> &q < abs a`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC SUBST1_TAC) THEN
  REWRITE_TAC[INT_ABS_POW] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`q:num`; `abs(n:int)`] INT_POW_1_LE) THEN
  MP_TAC(SPECL [`q:num`; `&2:int`; `abs(n:int)`] INT_POW_LE2) THEN
  MP_TAC(SPEC `q:num` LT_POW2_REFL) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_POW] THEN
  ASM_INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* ARTIN_EXPONENT_EXISTS: for a other than -1 and the squares the numbers h  *)
(* and s exist. |a| >= 2 (ARTIN_BASE_GE_2). The numbers q for which a is a   *)
(* q-th power are less than |a| (ARTIN_EXPONENT_BOUND), so they are          *)
(* finitely many, and a number h has the primes among them as its prime      *)
(* divisors (ARTIN_EXPONENT_PRIMES); 2 is not one of them, so h is odd. s    *)
(* and c are those of INT_SQUAREFREE_DECOMPOSITION.                          *)
(* ------------------------------------------------------------------------- *)

let ARTIN_EXPONENT_EXISTS = prove
 (`!a:int. ~(a = -- &1) /\ ~(?b. a = b pow 2)
           ==> ?h s. ((!q. prime q ==> ((?n. a = n pow q) <=> q divides h)) /\
                      ODD h) /\
                     squarefree(num_of_int(abs s)) /\ (?c. a = s * c pow 2)`,
  GEN_TAC THEN DISCH_THEN(fun th ->
    STRIP_ASSUME_TAC th THEN ASSUME_TAC(MATCH_MP ARTIN_BASE_GE_2 th)) THEN
  MP_TAC(ISPEC `{q | ?n:int. a = n pow q}` ARTIN_EXPONENT_PRIMES) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{q | q < num_of_int(abs(a:int))}` THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
    SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN
    ASM_MESON_TAC[ARTIN_EXPONENT_BOUND];
    DISCH_THEN(X_CHOOSE_TAC `h:num`)] THEN
  EXISTS_TAC `h:num` THEN REWRITE_TAC[RIGHT_EXISTS_AND_THM] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    REWRITE_TAC[GSYM NOT_EVEN; GSYM DIVIDES_2] THEN ASM_SIMP_TAC[PRIME_2];
    MP_TAC(SPEC `a:int` INT_SQUAREFREE_DECOMPOSITION) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `&2 <= abs(a:int)` THEN INT_ARITH_TAC; MESON_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* ARTIN_SQUARE_FINITE: a square a = b^2 is a primitive root modulo no odd   *)
(* prime p. Let p = 2 m + 1, so m is not 0, and let j be the order of b      *)
(* modulo p: b^n == 1 (mod p) exactly if j divides n (ARTIN_ORDER_INT). As   *)
(* a is a primitive root, j divides 2 n exactly if 2 m divides n. So j       *)
(* divides 4 m, hence j is not 0, b is prime to p (ORDER_EQ_0) and j         *)
(* divides p - 1 = 2 m (ORDER_DIVIDES_PHI, PHI_PRIME); but then 2 m divides  *)
(* m.                                                                        *)
(* ------------------------------------------------------------------------- *)

let ARTIN_SQUARE_FINITE = prove
 (`!a:int p. prime p /\ (?b. a = b pow 2) /\
             (!n. (a pow n == &1) (mod &p) <=> (p - 1) divides n)
             ==> p = 2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN
  DISCH_TAC THEN X_GEN_TAC `b:int` THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INT_POW_POW] THEN
  ASM_SIMP_TAC[ARTIN_ORDER_INT; PRIME_IMP_NZ] THEN
  ABBREV_TAC `r = num_of_int(b rem &p)` THEN
  FIRST_ASSUM(DISJ_CASES_THEN2 (fun th -> REWRITE_TAC[th]) MP_TAC o
    MATCH_MP PRIME_ODD) THEN
  REWRITE_TAC[ODD_EXISTS; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `m:num` THEN DISCH_THEN SUBST_ALL_TAC THEN
  REWRITE_TAC[SUC_SUB1] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(m = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `prime(SUC(2 * 0))` THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[PRIME_1];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `m:num`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `2 * m`) THEN
  REWRITE_TAC[DIVIDES_REFL] THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ ~q ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`r:num`; `SUC(2 * m)`] ORDER_DIVIDES_PHI) THEN
    ASM_SIMP_TAC[PHI_PRIME; SUC_SUB1] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC(MESON[ORDER_EQ_0]
     `~(order n a = 0) ==> coprime(n,a)`) THEN
    DISCH_TAC THEN UNDISCH_TAC `order (SUC (2 * m)) r divides 2 * 2 * m` THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO; MULT_EQ_0; ARITH_EQ];
    DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* ARTIN_MINUS_ONE_FINITE: if -1 is a primitive root modulo p then p - 1     *)
(* divides 2, as (-1)^2 = 1; so p is 2 or 3.                                 *)
(* ------------------------------------------------------------------------- *)

let ARTIN_MINUS_ONE_FINITE = prove
 (`!p. (!n. ((-- &1:int) pow n == &1) (mod &p) <=> (p - 1) divides n)
       ==> p = 2 \/ p = 3`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o SPEC `2`) THEN
  REWRITE_TAC[INT_POW_NEG; INT_POW_ONE; ARITH; INT_CONG_REFL] THEN
  ASM_CASES_TAC `p - 1 = 0` THEN ASM_REWRITE_TAC[DIVIDES_ZERO; ARITH_EQ] THEN
  DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The first hypothesis of the sieve for the base a: KUMMER_SPLIT_COUNT with *)
(* the error term C sqrt(x) log(k x), where C depends on a. With C0 the      *)
(* constant of KUMMER_SPLIT_COUNT and r = |a| >= 2 (ARTIN_EXPONENT_FACTS),   *)
(* C = |C0| (1 + 2 log r) serves: k x >= 2, so                               *)
(* 0 <= log(r k x) = log r + log(k x) <= (1 + 2 log r) log(k x), as          *)
(* log r >= 0 and 2 log(k x) >= 2 log 2 >= 1 (LOG_2_LOWER).                  *)
(* ------------------------------------------------------------------------- *)

let ARTIN_BASE_SPLIT_COUNT = prove
 (`!a h s.
         (!q. prime q ==> ((?n. a = n pow q) <=> q divides h)) /\ ODD h /\
         squarefree(num_of_int(abs s)) /\ (?c. a = s * c pow 2)
         ==> ?C. !k x.
                   squarefree k /\ &2 <= x
                   ==> abs(&(CARD {p | prime p /\ &p <= x /\
                                       (p == 1) (mod k) /\
                                       (a pow ((p - 1) DIV k) == &1)
                                       (mod &p)}) -
                           &(gcd(h,k) *
                             (if EVEN k /\ (s == &1) (mod &4) /\ s divides &k
                              then 2 else 1)) /
                           &(k * phi k) *
                           real_integral (real_interval[&2,x])
                                         (\t. inv(log t)))
                       <= C * sqrt x * log(&k * x)`,
  X_CHOOSE_TAC `C:real` KUMMER_SPLIT_COUNT THEN REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  EXISTS_TAC `abs C * (&1 + &2 * log(abs(real_of_int a)))` THEN
  MAP_EVERY X_GEN_TAC [`k:num`; `x:real`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o
    SPECL [`a:int`; `h:num`; `s:int`; `k:num`; `x:real`]) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  SUBGOAL_THEN `&2 <= abs(real_of_int a)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`a:int`; `h:num`; `s:int`] ARTIN_EXPONENT_FACTS) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[int_le; int_abs_th; int_of_num_th];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= &k` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LE; ARITH_RULE `1 <= k <=> ~(k = 0)`] THEN
    ASM_MESON_TAC[SQUAREFREE_0];
    ALL_TAC] THEN
  ABBREV_TAC `r = abs(real_of_int a)` THEN
  SUBGOAL_THEN `&2 <= &k * x` ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= log r /\ &1 <= &2 * log(&k * x) /\
    log(r * &k * x) = log r + log(&k * x)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC;
      MP_TAC(SPECL [`&2`; `&k * x`] LOG_MONO_LE_IMP) THEN
      MP_TAC LOG_2_LOWER THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC LOG_MUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= sqrt x` ASSUME_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  TRANS_TAC REAL_LE_TRANS `abs C * sqrt x * (log r + log(&k * x))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[REAL_ARITH
     `(c * (&1 + &2 * d)) * s * l = c * s * (d * &2 * l + l)`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_LE_RADD] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The second hypothesis of the sieve: for h not 0 and a prime q the main    *)
(* term gcd(h,q) e(q) / (q phi(q)) of the count is at most 4 h / q^2. Here   *)
(* phi(q) = q - 1, gcd(h,q) <= h, e(q) <= 2 and q^2 <= 2 q (q - 1), as       *)
(* q >= 2.                                                                   *)
(* ------------------------------------------------------------------------- *)

let ARTIN_BASE_LOCAL_BOUND = prove
 (`!h (s:int) q.
         ~(h = 0) /\ prime q
         ==> &(gcd(h,q) *
               (if EVEN q /\ (s == &1) (mod &4) /\ s divides &q
                then 2 else 1)) /
             &(q * phi q)
             <= &(4 * h) / &q pow 2`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  ASM_SIMP_TAC[PHI_PRIME] THEN
  SUBGOAL_THEN `&0 < &(q * (q - 1)) /\ &0 < &q pow 2` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LT; LT_NZ; MULT_EQ_0;
                EXP_EQ_0] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
  REWRITE_TAC[REAL_ARITH `a / b * c = (a * c) / b`] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
  REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_MUL; REAL_OF_NUM_LE] THEN
  REWRITE_TAC[ARITH_RULE `(4 * h) * q * r = (h * 2) * q * 2 * r`] THEN
  MATCH_MP_TAC LE_MULT2 THEN CONJ_TAC THENL
   [MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC[GCD_LE] THEN
    COND_CASES_TAC THEN ARITH_TAC;
    REWRITE_TAC[EXP_2; LE_MULT_LCANCEL] THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* ARTIN_PRIMITIVE_ROOT_DENSITY: the sieve for the base a and the function   *)
(* d(k) = gcd(h,k) e(k) / (k phi(k)). ARTIN_DENSITY_CONSTANT gives A > 0,    *)
(* the limit of the statement, and a number B such that the sums of the      *)
(* mu(k) d(k) over the divisors k of the product of the primes up to m are   *)
(* within B / m of A for m >= h and m >= 2 |s|, hence for m >= h + 2 |s|.    *)
(* With ARTIN_BASE_SPLIT_COUNT and ARTIN_BASE_LOCAL_BOUND (h is odd, so not  *)
(* 0) these are the hypotheses of ARTIN_HOOLEY_SIEVE, which gives the        *)
(* formula, and ARTIN_DENSITY_LIMIT gives the limit of N_a(n) log(n) / n.    *)
(* ------------------------------------------------------------------------- *)

let ARTIN_PRIMITIVE_ROOT_DENSITY = prove
 (`!a h s.
         (!q. prime q ==> ((?n. a = n pow q) <=> q divides h)) /\ ODD h /\
         squarefree(num_of_int(abs s)) /\ (?c. a = s * c pow 2)
         ==> ?A C. &0 < A /\
                   ((\N. (if (s == &1) (mod &4)
                          then &1 - mobius(num_of_int(abs s)) *
                                    product {q | prime q /\ &q divides s}
                                            (\q. &(gcd(h,q)) /
                                                 (&q * (&q - &1) -
                                                  &(gcd(h,q))))
                          else &1) *
                         product {q | prime q /\ q <= N}
                                 (\q. &1 - &(gcd(h,q)) / (&q * (&q - &1))))
                    ---> A) sequentially /\
                   ((\n. &(CARD {p | prime p /\ p <= n /\
                                     !m. (a pow m == &1) (mod &p) <=>
                                         (p - 1) divides m}) *
                         log(&n) / &n) ---> A) sequentially /\
                   !x. &3 <= x
                       ==> abs(&(CARD {p | prime p /\ &p <= x /\
                                           !n. (a pow n == &1) (mod &p) <=>
                                               (p - 1) divides n}) -
                               A * real_integral (real_interval[&2,x])
                                                 (\t. inv(log t)))
                           <= C * x * log(log x) / log x pow 2`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`a:int`; `h:num`; `s:int`] ARTIN_EXPONENT_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`h:num`; `s:int`] ARTIN_DENSITY_CONSTANT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `A:real` (X_CHOOSE_THEN `B:real`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL
   [`a:int`;
    `\k. &(gcd(h,k) *
           (if EVEN k /\ (s == &1) (mod &4) /\ s divides &k then 2 else 1)) /
         &(k * phi k)`;
    `A:real`] ARTIN_HOOLEY_SIEVE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC ARTIN_BASE_SPLIT_COUNT THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `&(4 * h)` THEN X_GEN_TAC `q:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC ARTIN_BASE_LOCAL_BOUND THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[ODD];
      MAP_EVERY EXISTS_TAC [`B:real`; `h + 2 * num_of_int(abs(s:int))`] THEN
      X_GEN_TAC `m:num` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_ARITH_TAC];
    DISCH_THEN(X_CHOOSE_TAC `C:real`)] THEN
  MAP_EVERY EXISTS_TAC [`A:real`; `C:real`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ARTIN_DENSITY_LIMIT THEN EXISTS_TAC `C:real` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* ARTIN_PRIMITIVE_ROOT_CONSTANT: the density as a multiple of Artin's       *)
(* constant A0 (ARTIN_CONSTANT). Let A be the density of                     *)
(* ARTIN_PRIMITIVE_ROOT_DENSITY, E the conditional of the statement and R    *)
(* the product of the q (q - 2) / (q^2 - q - 1) over the primes q that       *)
(* divide h. The products of the 1 - gcd(h,q) / (q (q - 1)) over the         *)
(* primes q <= N tend to R A0 (ARTIN_LOCAL_LIMIT; h is odd, so not 0), so    *)
(* E times them tends to E R A0, and to A. So A = A0 R E (REALLIM_UNIQUE),   *)
(* and R E > 0 as A0 R E > 0 and A0 > 0.                                     *)
(* ------------------------------------------------------------------------- *)

let ARTIN_PRIMITIVE_ROOT_CONSTANT = prove
 (`?A0. &0 < A0 /\
        ((\N. product {q | prime q /\ q <= N}
                      (\q. &1 - inv(&q * (&q - &1)))) ---> A0)
        sequentially /\
        !a h s.
           (!q. prime q ==> ((?n. a = n pow q) <=> q divides h)) /\ ODD h /\
           squarefree(num_of_int(abs s)) /\ (?c. a = s * c pow 2)
           ==> &0 < product {q | prime q /\ q divides h}
                            (\q. &q * (&q - &2) / (&q pow 2 - &q - &1)) *
                    (if (s == &1) (mod &4)
                     then &1 - mobius(num_of_int(abs s)) *
                               product {q | prime q /\ &q divides s}
                                       (\q. &(gcd(h,q)) /
                                            (&q * (&q - &1) - &(gcd(h,q))))
                     else &1) /\
               ((\n. &(CARD {p | prime p /\ p <= n /\
                                 !m. (a pow m == &1) (mod &p) <=>
                                     (p - 1) divides m}) *
                     log(&n) / &n)
                ---> A0 *
                     product {q | prime q /\ q divides h}
                             (\q. &q * (&q - &2) / (&q pow 2 - &q - &1)) *
                     (if (s == &1) (mod &4)
                      then &1 - mobius(num_of_int(abs s)) *
                                product {q | prime q /\ &q divides s}
                                        (\q. &(gcd(h,q)) /
                                             (&q * (&q - &1) - &(gcd(h,q))))
                      else &1)) sequentially`,
  X_CHOOSE_THEN `A0:real` STRIP_ASSUME_TAC ARTIN_CONSTANT THEN
  EXISTS_TAC `A0:real` THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ARTIN_PRIMITIVE_ROOT_DENSITY) THEN
  SUBGOAL_THEN `~(h = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ODD]; ALL_TAC] THEN
  ABBREV_TAC
   `E = if (s == &1) (mod &4)
        then &1 - mobius(num_of_int(abs s)) *
                  product {q | prime q /\ &q divides s}
                          (\q. &(gcd(h,q)) / (&q * (&q - &1) - &(gcd(h,q))))
        else &1` THEN
  ABBREV_TAC
   `R = product {q | prime q /\ q divides h}
                (\q. &q * (&q - &2) / (&q pow 2 - &q - &1))` THEN
  DISCH_THEN(X_CHOOSE_THEN `A:real` (X_CHOOSE_THEN `C:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (ASSUME_TAC o CONJUNCT1))))) THEN
  SUBGOAL_THEN `A = A0 * R * E` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UNIQUE) THEN
    EXISTS_TAC
     `\N. E * product {q | prime q /\ q <= N}
                      (\q. &1 - &(gcd(h,q)) / (&q * (&q - &1)))` THEN
    ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN
    SUBST1_TAC(REAL_ARITH `A0 * R * E = E * R * A0`) THEN
    MATCH_MP_TAC REALLIM_LMUL THEN EXPAND_TAC "R" THEN
    MATCH_MP_TAC ARTIN_LOCAL_LIMIT THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`&0`; `R * E:real`; `A0:real`] REAL_LT_LMUL_EQ) THEN
    ASM_REWRITE_TAC[REAL_MUL_RZERO] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* ARTIN_PRIMITIVE_ROOT_HOOLEY and ARTIN_PRIMITIVE_ROOT: for a other than -1 *)
(* and the squares, with the numbers h and s of ARTIN_EXPONENT_EXISTS, the   *)
(* formula and the density are parts of ARTIN_PRIMITIVE_ROOT_DENSITY.        *)
(* ------------------------------------------------------------------------- *)

let ARTIN_PRIMITIVE_ROOT_HOOLEY = prove
 (`!a:int. ~(a = -- &1) /\ ~(?b. a = b pow 2)
           ==> ?A C. &0 < A /\
                     !x. &3 <= x
                         ==> abs(&(CARD {p | prime p /\ &p <= x /\
                                             !n. (a pow n == &1) (mod &p) <=>
                                                 (p - 1) divides n}) -
                                 A * real_integral (real_interval[&2,x])
                                                   (\t. inv(log t)))
                             <= C * x * log(log x) / log x pow 2`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP ARTIN_EXPONENT_EXISTS) THEN
  REWRITE_TAC[GSYM CONJ_ASSOC; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`h:num`; `s:int`] THEN
  DISCH_THEN(MP_TAC o MATCH_MP ARTIN_PRIMITIVE_ROOT_DENSITY) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `A:real` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `C:real` THEN SIMP_TAC[]);;

let ARTIN_PRIMITIVE_ROOT = prove
 (`!a:int. ~(a = -- &1) /\ ~(?b. a = b pow 2)
           ==> ?A. &0 < A /\
                   ((\n. &(CARD {p | prime p /\ p <= n /\
                                     !m. (a pow m == &1) (mod &p) <=>
                                         (p - 1) divides m}) *
                         log(&n) / &n) ---> A) sequentially`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP ARTIN_EXPONENT_EXISTS) THEN
  REWRITE_TAC[GSYM CONJ_ASSOC; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`h:num`; `s:int`] THEN
  DISCH_THEN(MP_TAC o MATCH_MP ARTIN_PRIMITIVE_ROOT_DENSITY) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `A:real` THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* ARTIN_PRIMITIVE_ROOT_INFINITE: if a is -1 or a square, the primes for     *)
(* which a is a primitive root are among 2 and 3 (ARTIN_MINUS_ONE_FINITE,    *)
(* ARTIN_SQUARE_FINITE); if not, N_a(n) log(n) / n tends to a positive       *)
(* number (ARTIN_PRIMITIVE_ROOT) and the set is infinite (ARTIN_INFINITE).   *)
(* ------------------------------------------------------------------------- *)

let ARTIN_PRIMITIVE_ROOT_INFINITE = prove
 (`!a:int. INFINITE {p | prime p /\
                         !n. (a pow n == &1) (mod &p) <=>
                             (p - 1) divides n} <=>
           ~(a = -- &1) /\ ~(?b. a = b pow 2)`,
  GEN_TAC THEN EQ_TAC THENL
   [ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
    REWRITE_TAC[INFINITE; DE_MORGAN_THM] THEN STRIP_TAC THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{2,3}` THEN
    REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; SUBSET; IN_ELIM_THM; IN_INSERT;
                NOT_IN_EMPTY] THEN
    ASM_MESON_TAC[ARTIN_MINUS_ONE_FINITE; ARTIN_SQUARE_FINITE];
    DISCH_THEN(MP_TAC o MATCH_MP ARTIN_PRIMITIVE_ROOT) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM; ARTIN_INFINITE]]);;

prioritize_real();;
prioritize_num();;
