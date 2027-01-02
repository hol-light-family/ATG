(* ========================================================================= *)
(* A sieve by the squares of the primes, from HOL Light's library alone:     *)
(* for every prime p let S(p) be a set of natural numbers with the period    *)
(* p^2 that contains a bounded number of the residues modulo p^2. Then the   *)
(* natural numbers n that lie in no S(p) with p <= n^(3/4) have a density,   *)
(* which is the product over the primes p of the proportions of the          *)
(* residues modulo p^2 outside S(p). With it, a count of the sets that       *)
(* have no two elements at a small distance in one residue class.            *)
(*                                                                           *)
(*   PRIME_SQUARE_SIEVE                                                      *)
(*     |- !(S:num->num->bool) B.                                             *)
(*          (!p n. prime p ==> (S p (n + p EXP 2) <=> S p n)) /\             *)
(*          (?p0. !p. prime p /\ p0 <= p                                     *)
(*                    ==> CARD {r | r < p EXP 2 /\ S p r} <= B)              *)
(*          ==> ?c. ((\z. product {p | prime p /\ p <= z}                    *)
(*                          (\p. &1 - &(CARD {r | r < p EXP 2 /\ S p r}) /   *)
(*                                    &p pow 2))                             *)
(*                   ---> c) sequentially /\                                 *)
(*                  ((\N. &(CARD {n | n IN 1..N /\                           *)
(*                                   !p. prime p /\ p EXP 4 <= n EXP 3       *)
(*                                       ==> ~S p n}) / &N)                  *)
(*                   ---> c) sequentially /\                                 *)
(*                  (&0 < c <=> !p. prime p ==> ?n. ~S p n)                  *)
(*   THIN_SET_COUNT                                                          *)
(*     |- !(L:num->bool) M J n1 N.                                           *)
(*          ~(M = 0) /\ ~(J = 0) /\                                          *)
(*          (!n j. n1 <= n /\ n IN L /\ 1 <= j /\ j <= J                     *)
(*                 ==> ~(n + j * M IN L))                                    *)
(*          ==> CARD {n | n IN 1..N /\ n IN L}                               *)
(*              <= n1 + M * (N DIV (J * M) + 1)                              *)
(*                                                                           *)
(* In the usual notation: for every prime p let S(p) be a set of natural     *)
(* numbers that contains n + p^2 if and only if it contains n, and let       *)
(* w(p) be the number of the residues r < p^2 in S(p). Let the w(p) be       *)
(* bounded: w(p) <= B for the primes p >= p0. Let P(z) be the product of     *)
(* the 1 - w(p)/p^2 over the primes p <= z, and U the set of the n such      *)
(* that n is in no S(p) with p a prime and p^4 <= n^3. Then                  *)
(*   P(z) -> c                              as z -> infinity,                *)
(*   #{n <= N | n in U} / N -> c            as N -> infinity,                *)
(*   c > 0 if and only if no S(p) is the set of all natural numbers,         *)
(* for one real number c, the value of the infinite product of the           *)
(* 1 - w(p)/p^2 over all primes. The second theorem is a count of another    *)
(* kind: if no two elements n >= n1 of a set L differ by j M with            *)
(* 1 <= j <= J, then L has at most n1 + M ([N / (J M)] + 1) elements from    *)
(* 1 to N, which is N/J + n1 + M at most.                                    *)
(*                                                                           *)
(* The sieve is the elementary one with which the count of the squarefree    *)
(* numbers begins, for sets given modulo p^2 in the place of the multiples   *)
(* of p^2. Extras/squarefree_values_sieve.ml applies it to the sets          *)
(* S(p) = {n | p^2 divides f(n)} for a polynomial f with integer             *)
(* coefficients; Extras/abc_app_squarefree_values.ml treats the primes       *)
(* beyond n^(3/4) with the abc conjecture, which is a theorem of this        *)
(* repository, and so has the density of the squarefree values of a          *)
(* polynomial without multiple root (the theorem of A. Granville, "ABC       *)
(* allows us to count squarefrees", International Mathematics Research       *)
(* Notices 1998, no. 19, 991-1009, in the form that the head of that file    *)
(* gives); THIN_SET_COUNT is the count that it needs for those primes.       *)
(* Here no hypothesis is used, and this file needs HOL Light's library       *)
(* alone: its load reads no other proof of this repository. The cut at       *)
(* n^(3/4) is a choice made here: the primes below it are o(n) in number     *)
(* by a count that needs no prime number theory                              *)
(* (PRIME_FOURTH_POWERS_THIN). No rate is proved for the convergence. In     *)
(* the statements:                                                           *)
(*                                                                           *)
(* - p, n, r, z, N, B, p0, M, J, n1 and j are natural numbers, and &         *)
(*   embeds the natural numbers in the real numbers. p EXP 2 is the power    *)
(*   of natural numbers and &p pow 2 that of a real number with a natural    *)
(*   exponent.                                                               *)
(* - S is any function of two natural numbers with truth values: S p n       *)
(*   says that n lies in S(p). Only its values at the primes p occur, and    *)
(*   the first hypothesis says that S(p) has the period p^2.                 *)
(* - CARD s is the number of the elements of a finite set s, so that         *)
(*   CARD {r | r < p EXP 2 /\ S p r} is w(p), a number between 0 and p^2     *)
(*   (PERIODIC_COUNT_RESIDUES); so each factor of the products lies          *)
(*   between 0 and 1.                                                        *)
(* - product s f is the product of the real numbers f(x) over the x in the   *)
(*   finite set s, and {p | prime p /\ p <= z} is the set of the primes up   *)
(*   to z (for z = 0 and z = 1 it is empty, and the product is 1). The       *)
(*   infinite product is written as the limit c of these finite products:    *)
(*   (f ---> l) sequentially says that the sequence f of real numbers        *)
(*   tends to l. Limits are unique, so that c is the value of the infinite   *)
(*   product; it exists for every S (PRIME_SQUARE_SIEVE_CONVERGENT).         *)
(* - {n | n IN 1..N /\ !p. prime p /\ p EXP 4 <= n EXP 3 ==> ~S p n} is      *)
(*   the set of the n from 1 to N that lie in U; p EXP 4 <= n EXP 3 says     *)
(*   p <= n^(3/4) without real powers. (The term of the second sequence at   *)
(*   N = 0 is 0 / 0, which is 0 in HOL Light.)                               *)
(* - In the third clause, ?n. ~S p n says that S(p) is not everything,       *)
(*   which is w(p) < p^2. If some S(p) is everything, then c = 0.            *)
(* - In THIN_SET_COUNT, L is a set of natural numbers and N DIV (J * M) is   *)
(*   the integer part of N / (J M).                                          *)
(*                                                                           *)
(* The route. Write T(z) for the set of the n that lie in no S(p) with p a   *)
(* prime p <= z, Q(z) for the product of the p^2 over the primes p <= z,     *)
(* and Y(N) for the number of the primes p with p^4 <= N^3.                  *)
(* (a) A set with the period q >= 1 that contains A of the residues r < q    *)
(*     has between A [N/q] and A ([N/q] + 1) elements from 1 to N            *)
(*     (PERIODIC_COUNT): a number n is in it if and only if n MOD q is       *)
(*     (PERIODIC_RESIDUE), and the class of a residue has [N/q] or           *)
(*     [N/q] + 1 elements from 1 to N (CARD_RESIDUE_CLASS of                 *)
(*     Sieve/pairs_sieve.ml). So their number differs from N A / q by at     *)
(*     most A (PERIODIC_COUNT_REAL).                                         *)
(* (b) The Chinese remainder theorem: T(z) has the period Q(z), and the      *)
(*     residues r < Q(z) in it are as many as the product of the             *)
(*     p^2 - w(p) over the primes p <= z (PRIME_SQUARE_SIEVE_PERIOD, by      *)
(*     induction on z from CHINESE_REMAINDER_COUNT of                        *)
(*     Library/pocklington.ml).                                              *)
(* (c) The small primes. That product divided by Q(z) is P(z), so by (a)     *)
(*     and (b) the number of the n <= N in T(z) differs from N P(z) by at    *)
(*     most Q(z) (PRIME_SQUARE_SIEVE_SMALL).                                 *)
(* (d) The medium primes. Let z >= 1 and w(p) <= B for the primes p > z.     *)
(*     For such a prime the n <= N in S(p) are at most N w(p)/p^2 + B by     *)
(*     (a), and the sum of the w(p)/p^2 over finitely many primes p > z      *)
(*     is at most B/z (PRIME_SQUARE_SIEVE_TAIL, from SUM_INV_SQUARE_TAIL     *)
(*     of Sieve/nt.ml). So the n <= N that lie in S(p) for some prime p      *)
(*     with z < p and p^4 <= N^3 are at most B (N/z + Y(N)) in number        *)
(*     (PRIME_SQUARE_SIEVE_MEDIUM).                                          *)
(* (e) Y(N)/N tends to 0 (PRIME_FOURTH_POWERS_THIN): for e > 0 and           *)
(*     N >= 1/e^4, p^4 <= N^3 <= (e N)^4 gives p <= e N, and at most e N     *)
(*     natural numbers p >= 1 have p <= e N (CARD_NUM_LE_REAL of             *)
(*     Sieve/nt.ml).                                                         *)
(* (f) The products P(z) lie between 0 and 1 and do not increase with z,     *)
(*     as every factor lies between 0 and 1 (PRIME_SQUARE_SIEVE_FACTOR,      *)
(*     PRIME_SQUARE_SIEVE_SPLIT). So they tend to a limit c with             *)
(*     0 <= c <= 1 and c <= P(z) for all z                                   *)
(*     (PRIME_SQUARE_SIEVE_CONVERGENT, from                                  *)
(*     CONVERGENT_REAL_BOUNDED_MONOTONE).                                    *)
(* (g) c > 0 if and only if w(p) < p^2 for every prime p                     *)
(*     (PRIME_SQUARE_SIEVE_POSITIVE). If w(p) = p^2, the factor of p is 0    *)
(*     and P(z) = 0 from z = p on. If not, let z1 = p0 + 2 B + 1. For        *)
(*     z >= z1, P(z) is P(z1) times the product over the primes p with       *)
(*     z1 < p <= z, which is at least 1 minus the sum of the w(p)/p^2        *)
(*     over these primes (PRODUCT_ONE_MINUS of Sieve/waring_singular.ml),    *)
(*     so at least 1 - B/z1 >= 1/2 by (d). Hence c >= P(z1)/2 > 0.           *)
(* (h) For z >= 1 with w(p) <= B for the primes p > z, and N >= 1,           *)
(*       |#{n <= N | n in U} / N - P(z)|                                     *)
(*         <= B/z + (Q(z) + z^4)/N + B Y(N)/N                                *)
(*     (PRIME_SQUARE_SIEVE_COUNT). For an n in U that is not below z^4 is    *)
(*     in T(z), as p <= z gives p^4 <= z^4 <= n <= n^3; and an n <= N in     *)
(*     T(z) that is not in U lies in S(p) for a prime p with z < p and       *)
(*     p^4 <= n^3 <= N^3. So the two counts differ by at most z^4 and the    *)
(*     number of (d), and (c) compares the count of T(z) with N P(z).        *)
(* (i) The limit (PRIME_SQUARE_SIEVE). Given e > 0, first z >= p0, z >= 1    *)
(*     is taken with |P(z) - c| + B/z < e/2 (by (f); B/z tends to 0), and    *)
(*     then N0 with (Q(z) + z^4)/N + B Y(N)/N < e/2 for N >= N0 (by (e);     *)
(*     z is fixed). By (h) the proportion differs from c by less than e      *)
(*     for N >= N0. The two limits are taken in this order, and that is      *)
(*     possible because the bound B/z for the medium primes does not         *)
(*     depend on N. The third clause is (g) with (a).                        *)
(* (j) THIN_SET_COUNT: L has at most n1 elements below n1. On the others     *)
(*     up to N the map n |-> (n MOD M, n DIV (J M)) is injective: if         *)
(*     x < y have the same image, then y = x + j M with j >= 1 (CONG_LE      *)
(*     of Library/pocklington.ml) and j M = y - x < J M, against the         *)
(*     hypothesis. Its values are pairs (r,k) with r < M and                 *)
(*     k <= N DIV (J M).                                                     *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   PERIODIC_RESIDUE               a predicate with the period q is a       *)
(*                                  predicate of n MOD q                     *)
(*   PERIODIC_COUNT_RESIDUES        the r < q with a property are finitely   *)
(*                                  many, at most q                          *)
(*   PERIODIC_COUNT                 (a), with N DIV q                        *)
(*   PERIODIC_COUNT_REAL            (a), with N A / q                        *)
(*   PRIME_SQUARE_SIEVE_PERIOD      (b)                                      *)
(*   PRIME_SQUARE_SIEVE_FACTOR      0 <= w(p)/p^2 <= 1                       *)
(*   PRIME_SQUARE_SIEVE_SMALL       (c)                                      *)
(*   PRIME_SQUARE_SIEVE_TAIL        the sum of the w(p)/p^2 over finitely    *)
(*                                  many primes p > z is at most B/z         *)
(*   PRIME_SQUARE_SIEVE_MEDIUM      (d)                                      *)
(*   PRIME_FOURTH_POWERS_THIN       (e)                                      *)
(*   PRIME_SQUARE_SIEVE_SPLIT       the product over the primes p <= n is    *)
(*                                  that over p <= m times that over         *)
(*                                  m < p <= n                               *)
(*   PRIME_SQUARE_SIEVE_CONVERGENT  (f)                                      *)
(*   PRIME_SQUARE_SIEVE_POSITIVE    (g)                                      *)
(*   PRIME_SQUARE_SIEVE_COUNT       (h)                                      *)
(*                                                                           *)
(* Needs, of HOL Light only: Library/floor.ml (FLOOR, FLOOR_DIV_DIV),        *)
(* Library/prime.ml (COPRIME_EXP2, COPRIME_NPRODUCT_EQ,                      *)
(* DISTINCT_PRIME_COPRIME, PRIME_0, PRIME_IMP_NZ), Library/pocklington.ml    *)
(* (CHINESE_REMAINDER_COUNT, CONG_LE), Library/products.ml (NPRODUCT_EQ_0,   *)
(* PRODUCT_DIV, PRODUCT_EQ, PRODUCT_EQ_0, PRODUCT_LE_1, PRODUCT_POS_LE,      *)
(* PRODUCT_POS_LT, PRODUCT_UNION, REAL_OF_NUM_NPRODUCT),                     *)
(* Multivariate/realanalysis.ml (the limits of sequences of real numbers:    *)
(* CONVERGENT_REAL_BOUNDED_MONOTONE, REALLIM_1_OVER_N, REALLIM_LBOUND,       *)
(* REALLIM_NULL, REALLIM_NULL_ABS, REALLIM_NULL_ADD, REALLIM_NULL_LMUL,      *)
(* REALLIM_SEQUENTIALLY, REALLIM_UBOUND), 100/primerecip.ml                  *)
(* (CARD_UNIONS_IMAGE_LE_NSUM), Sieve/nt.ml (CARD_NUM_LE_REAL,               *)
(* FINITE_NUM_RANGE_LE, SUM_INV_SQUARE_TAIL), Sieve/pairs_sieve.ml           *)
(* (CARD_RESIDUE_CLASS), Sieve/characters.ml (DIVIDES_NPRODUCT_ELEMENT) and  *)
(* Sieve/waring_singular.ml (PRODUCT_ONE_MINUS), which is a file of the      *)
(* circle method and is read for this one inequality; and of the files that  *)
(* these read, 100/pnt.ml (FINITE_ATMOST), Multivariate/metric.ml            *)
(* (sequentially, real_bounded, EVENTUALLY_SEQUENTIALLY,                     *)
(* TRIVIAL_LIMIT_SEQUENTIALLY) and Multivariate/misc.ml (REAL_HALF).         *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

(* This file reads no file of the repository. A file that needs it beside    *)
(* files of the repository that read the proof of a Riemann hypothesis       *)
(* names those first: they read Multivariate/make_complex.ml of HOL Light,   *)
(* which must be read before the files that need parts of it.                *)

type_invention_error := false;;
needs "Library/floor.ml";;
type_invention_error := false;;
needs "Library/prime.ml";;
type_invention_error := false;;
needs "Library/pocklington.ml";;
type_invention_error := false;;
needs "Library/products.ml";;
type_invention_error := false;;
needs "Multivariate/realanalysis.ml";;
type_invention_error := false;;
needs "100/primerecip.ml";;
type_invention_error := false;;
needs "Sieve/nt.ml";;
type_invention_error := false;;
needs "Sieve/pairs_sieve.ml";;
type_invention_error := false;;
needs "Sieve/characters.ml";;
type_invention_error := false;;
needs "Sieve/waring_singular.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Sets of natural numbers with a period: step (a).                          *)
(*                                                                           *)
(* PERIODIC_RESIDUE: if P(n + q) <=> P(n) for all n, then                    *)
(* P(n) <=> P(n MOD q): by induction P(n + k q) <=> P(n) for all k, and      *)
(* n = (n DIV q) q + n MOD q (DIVISION_SIMP; for q = 0, n MOD q is n).       *)
(* HOL Light has this for q other than 0 as PERIODIC_MOD in                  *)
(* Sieve/hua_singular.ml, for a function f with f(x + L) = f(x) and values   *)
(* of any type; that file is one of the files of the circle method, whose    *)
(* load reads many files that this file does not need, so the statement      *)
(* for a predicate is proved here.                                           *)
(*                                                                           *)
(* PERIODIC_COUNT_RESIDUES: for any property P the r < q with P(r) are       *)
(* finitely many, at most q: they are among the q numbers r < q.             *)
(*                                                                           *)
(* PERIODIC_COUNT: let P have the period q and let A be the number of the    *)
(* r < q with P(r). The number of the n from 1 to N with P(n) lies between   *)
(* A (N DIV q) and A (N DIV q + 1). For these n are the n from 1 to N with   *)
(* n MOD q = r for one of the A residues r (PERIODIC_RESIDUE; the count is   *)
(* regrouped by NSUM_GROUP), and each residue r < q has between N DIV q and  *)
(* N DIV q + 1 numbers n from 1 to N with n MOD q = r (CARD_RESIDUE_CLASS    *)
(* of Sieve/pairs_sieve.ml).                                                 *)
(*                                                                           *)
(* PERIODIC_COUNT_REAL: so the number of the n from 1 to N with P(n)         *)
(* differs from N A / q by at most A: N DIV q is the largest integer         *)
(* <= N / q (FLOOR_DIV_DIV and FLOOR of Library/floor.ml), so that           *)
(* A (N DIV q) <= A N / q <= A (N DIV q + 1) as well.                        *)
(* ------------------------------------------------------------------------- *)

let PERIODIC_RESIDUE = prove
 (`!(P:num->bool) q. (!n. P(n + q) <=> P n) ==> !n. P n <=> P(n MOD q)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!k n. (P:num->bool)(n + k * q) <=> P n` ASSUME_TAC THENL
   [INDUCT_TAC THEN
    ASM_REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; ADD_ASSOC];
    ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
   [GSYM(SPECL [`n:num`; `q:num`] (CONJUNCT1 DIVISION_SIMP))] THEN
  ONCE_REWRITE_TAC[ADD_SYM] THEN ASM_REWRITE_TAC[]);;

let PERIODIC_COUNT_RESIDUES = prove
 (`!(P:num->bool) q.
        FINITE {r | r < q /\ P r} /\ CARD {r | r < q /\ P r} <= q`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `{r | r < q /\ (P:num->bool) r} SUBSET {r | r < q}`
  MP_TAC THENL
   [SET_TAC[]; ALL_TAC] THEN
  MESON_TAC[FINITE_SUBSET; CARD_SUBSET; FINITE_NUMSEG_LT; CARD_NUMSEG_LT]);;

let PERIODIC_COUNT = prove
 (`!(P:num->bool) q N.
        ~(q = 0) /\ (!n. P(n + q) <=> P n)
        ==> CARD {r | r < q /\ P r} * (N DIV q)
            <= CARD {n | n IN 1..N /\ P n} /\
            CARD {n | n IN 1..N /\ P n}
            <= CARD {r | r < q /\ P r} * (N DIV q + 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `CARD {n | n IN 1..N /\ P n} =
    nsum {r | r < q /\ P r} (\r. CARD {n | n IN 1..N /\ n MOD q = r})`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`P:num->bool`; `q:num`] PERIODIC_RESIDUE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`\n:num. n MOD q`; `\n:num. 1`; `{n | n IN 1..N /\ P n}`;
      `{r | r < q /\ (P:num->bool) r}`] NSUM_GROUP) THEN
    SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG; GSYM CARD_EQ_NSUM] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      ASM_MESON_TAC[MOD_LT_EQ];
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC NSUM_EQ THEN
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SIMP_TAC[GSYM NSUM_CONST; PERIODIC_COUNT_RESIDUES] THEN
  CONJ_TAC THEN MATCH_MP_TAC NSUM_LE THEN
  SIMP_TAC[PERIODIC_COUNT_RESIDUES; IN_ELIM_THM; CARD_RESIDUE_CLASS]);;

let PERIODIC_COUNT_REAL = prove
 (`!(P:num->bool) q N.
        ~(q = 0) /\ (!n. P(n + q) <=> P n)
        ==> abs(&(CARD {n | n IN 1..N /\ P n}) -
                &N * &(CARD {r | r < q /\ P r}) / &q)
            <= &(CARD {r | r < q /\ P r})`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
    MP_TAC(SPEC `N:num` (MATCH_MP PERIODIC_COUNT th))) THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_MUL;
              GSYM REAL_OF_NUM_ADD] THEN
  MP_TAC(SPEC `&N / &q` FLOOR) THEN ASM_SIMP_TAC[FLOOR_DIV_DIV] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `&(CARD {r | r < q /\ P r}) * &(N DIV q)
    <= &(CARD {r | r < q /\ P r}) * &N / &q /\
    &(CARD {r | r < q /\ P r}) * &N / &q
    <= &(CARD {r | r < q /\ P r}) * (&(N DIV q) + &1)`
  MP_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_POS; REAL_LT_IMP_LE];
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The Chinese remainder theorem for the sets S(p): step (b).                *)
(*                                                                           *)
(* PRIME_SQUARE_SIEVE_PERIOD: let every S(p), p a prime, have the period     *)
(* p^2, and let Q be the product of the p^2 over the primes p <= z. The      *)
(* property T(n), that n lies in no S(p) with p a prime p <= z, has the      *)
(* period Q, and the r < Q with T(r) are as many as the product of the       *)
(* p^2 - w(p) over the primes p <= z, where w(p) is the number of the        *)
(* r < p^2 in S(p).                                                          *)
(*                                                                           *)
(* The period: p^2 divides Q for a prime p <= z (DIVIDES_NPRODUCT_ELEMENT),  *)
(* and S(p) is a property of n MOD p^2 (PERIODIC_RESIDUE), which does not    *)
(* change when a multiple of p^2 is added (MOD_MULT_ADD). The count, by      *)
(* induction on z. For z = 0 there is no prime, Q = 1 and the only r < 1     *)
(* has T(r). From z to z + 1: if z + 1 is not a prime, nothing changes. If   *)
(* z + 1 = q is a prime, then q^2 is coprime to the Q of z                   *)
(* (DISTINCT_PRIME_COPRIME, COPRIME_NPRODUCT_EQ), the new property at x is   *)
(* "x MOD q^2 is not in S(q), and T(x MOD Q)" (PERIODIC_RESIDUE for both),   *)
(* and the residues r < q^2 outside S(q) are q^2 - w(q) in number; so the    *)
(* count of the pairs of residues is the count modulo q^2 Q                  *)
(* (CHINESE_REMAINDER_COUNT of Library/pocklington.ml).                      *)
(* ------------------------------------------------------------------------- *)

let PRIME_SQUARE_SIEVE_PERIOD = prove
 (`!(S:num->num->bool).
        (!p n. prime p ==> (S p (n + p EXP 2) <=> S p n))
        ==> !z. (!n. (!p. prime p /\ p <= z
                          ==> ~S p (n + nproduct {p | prime p /\ p <= z}
                                                 (\p. p EXP 2))) <=>
                     (!p. prime p /\ p <= z ==> ~S p n)) /\
                {r | r < nproduct {p | prime p /\ p <= z} (\p. p EXP 2) /\
                     !p. prime p /\ p <= z ==> ~S p r} HAS_SIZE
                nproduct {p | prime p /\ p <= z}
                         (\p. p EXP 2 - CARD {r | r < p EXP 2 /\ S p r})`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!z p n. prime p /\ p <= z
            ==> ((S:num->num->bool) p
                   (n + nproduct {p | prime p /\ p <= z} (\p. p EXP 2)) <=>
                 S p n)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`{p | prime p /\ p <= z}`; `p:num`; `\p:num. p EXP 2`]
      DIVIDES_NPRODUCT_ELEMENT) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; FINITE_ATMOST] THEN REWRITE_TAC[divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST1_TAC) THEN
    MP_TAC(ISPECL [`(S:num->num->bool) p`; `p EXP 2`] PERIODIC_RESIDUE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> ONCE_REWRITE_TAC[th]) THEN
    REWRITE_TAC[MOD_MULT_ADD];
    ALL_TAC] THEN
  X_GEN_TAC `z:num` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SPEC_TAC(`z:num`,`z:num`) THEN INDUCT_TAC THENL
   [SUBGOAL_THEN `!p. ~(prime p /\ p <= 0)` (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[LE] THEN MESON_TAC[PRIME_0]; ALL_TAC] THEN
    REWRITE_TAC[EMPTY_GSPEC; NPRODUCT_CLAUSES; HAS_SIZE_NUMSEG_LT];
    ALL_TAC] THEN
  ASM_CASES_TAC `prime(SUC z)` THENL
   [ALL_TAC;
    SUBGOAL_THEN `!p. prime p /\ p <= SUC z <=> prime p /\ p <= z`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    X_GEN_TAC `p:num` THEN REWRITE_TAC[LE] THEN ASM_MESON_TAC[]] THEN
  SUBGOAL_THEN
   `{p | prime p /\ p <= SUC z} = (SUC z) INSERT {p | prime p /\ p <= z}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; LE] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SIMP_TAC[NPRODUCT_CLAUSES; FINITE_ATMOST; IN_ELIM_THM;
           ARITH_RULE `~(SUC z <= z)`] THEN
  MATCH_MP_TAC CHINESE_REMAINDER_COUNT THEN
  MAP_EVERY EXISTS_TAC
   [`\x. ~(S:num->num->bool) (SUC z) x`;
    `\x. !p. prime p /\ p <= z ==> ~(S:num->num->bool) p x`] THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [SIMP_TAC[COPRIME_NPRODUCT_EQ; FINITE_ATMOST; IN_ELIM_THM;
             COPRIME_EXP2] THEN
    X_GEN_TAC `q:num` THEN STRIP_TAC THEN DISJ1_TAC THEN
    MATCH_MP_TAC DISTINCT_PRIME_COPRIME THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC;
    X_GEN_TAC `x:num` THEN DISCH_THEN(K ALL_TAC) THEN
    MP_TAC(ISPECL [`(S:num->num->bool) (SUC z)`; `SUC z EXP 2`]
      PERIODIC_RESIDUE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    MP_TAC(ISPECL
     [`\n. !p. prime p /\ p <= z ==> ~(S:num->num->bool) p n`;
      `nproduct {p | prime p /\ p <= z} (\p. p EXP 2)`] PERIODIC_RESIDUE) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    REWRITE_TAC[LE] THEN ASM_MESON_TAC[];
    SUBGOAL_THEN
     `{x | x < SUC z EXP 2 /\ ~(S:num->num->bool) (SUC z) x} =
      {x | x < SUC z EXP 2} DIFF {r | r < SUC z EXP 2 /\ S (SUC z) r}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_DIFF; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    SIMP_TAC[HAS_SIZE; FINITE_DIFF; FINITE_NUMSEG_LT; CARD_DIFF;
             CARD_NUMSEG_LT; SUBSET; IN_ELIM_THM];
    FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The small primes: step (c).                                               *)
(*                                                                           *)
(* PRIME_SQUARE_SIEVE_FACTOR: for every p the number w(p)/p^2 lies between   *)
(* 0 and 1, as w(p) <= p^2 (PERIODIC_COUNT_RESIDUES; for p = 0 it is 0/0,    *)
(* which is 0).                                                              *)
(*                                                                           *)
(* PRIME_SQUARE_SIEVE_SMALL: the number of the n from 1 to N that lie in no  *)
(* S(p) with p a prime p <= z differs from N P(z) by at most Q(z), where     *)
(* P(z) is the product of the 1 - w(p)/p^2 and Q(z) that of the p^2 over     *)
(* the primes p <= z. For 1 - w(p)/p^2 = (p^2 - w(p))/p^2, so that P(z) is   *)
(* A/Q(z) with A the product of the p^2 - w(p) (PRODUCT_DIV,                 *)
(* REAL_OF_NUM_NPRODUCT); the set has the period Q(z) and A residues         *)
(* (PRIME_SQUARE_SIEVE_PERIOD), so that the count differs from N A/Q(z) by   *)
(* at most A (PERIODIC_COUNT_REAL), and A <= Q(z)                            *)
(* (PERIODIC_COUNT_RESIDUES).                                                *)
(* ------------------------------------------------------------------------- *)

let PRIME_SQUARE_SIEVE_FACTOR = prove
 (`!(S:num->num->bool) p.
        &0 <= &(CARD {r | r < p EXP 2 /\ S p r}) / &p pow 2 /\
        &(CARD {r | r < p EXP 2 /\ S p r}) / &p pow 2 <= &1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[REAL_OF_NUM_POW] THEN
  SIMP_TAC[REAL_LE_DIV; REAL_POS] THEN ASM_CASES_TAC `p EXP 2 = 0` THENL
   [ASM_REWRITE_TAC[real_div; REAL_INV_0; REAL_MUL_RZERO; REAL_POS];
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_OF_NUM_LT; LE_1] THEN
    REWRITE_TAC[REAL_MUL_LID; REAL_OF_NUM_LE; PERIODIC_COUNT_RESIDUES]]);;

let PRIME_SQUARE_SIEVE_SMALL = prove
 (`!(S:num->num->bool) z N.
        (!p n. prime p ==> (S p (n + p EXP 2) <=> S p n))
        ==> abs(&(CARD {n | n IN 1..N /\ !p. prime p /\ p <= z ==> ~S p n}) -
                &N * product {p | prime p /\ p <= z}
                       (\p. &1 - &(CARD {r | r < p EXP 2 /\ S p r}) /
                                 &p pow 2))
            <= &(nproduct {p | prime p /\ p <= z} (\p. p EXP 2))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `z:num` o MATCH_MP PRIME_SQUARE_SIEVE_PERIOD) THEN
  SUBGOAL_THEN
   `product {p | prime p /\ p <= z}
      (\p. &1 - &(CARD {r | r < p EXP 2 /\ S p r}) / &p pow 2) =
    &(nproduct {p | prime p /\ p <= z}
        (\p. p EXP 2 - CARD {r | r < p EXP 2 /\ S p r})) /
    &(nproduct {p | prime p /\ p <= z} (\p. p EXP 2))`
  SUBST1_TAC THENL
   [SIMP_TAC[REAL_OF_NUM_NPRODUCT; FINITE_ATMOST; GSYM PRODUCT_DIV] THEN
    MATCH_MP_TAC PRODUCT_EQ THEN X_GEN_TAC `p:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    SIMP_TAC[GSYM REAL_OF_NUM_SUB; PERIODIC_COUNT_RESIDUES;
             GSYM REAL_OF_NUM_POW] THEN
    MATCH_MP_TAC(REAL_FIELD
     `~(p = &0) ==> &1 - w / p pow 2 = (p pow 2 - w) / p pow 2`) THEN
    ASM_SIMP_TAC[REAL_OF_NUM_EQ; PRIME_IMP_NZ];
    ALL_TAC] THEN
  ABBREV_TAC `Q = nproduct {p | prime p /\ p <= z} (\p. p EXP 2)` THEN
  REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(Q = 0)` ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN
    SIMP_TAC[NPRODUCT_EQ_0; FINITE_ATMOST; IN_ELIM_THM; EXP_EQ_0] THEN
    REWRITE_TAC[ARITH_EQ] THEN MESON_TAC[PRIME_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\n. !p. prime p /\ p <= z ==> ~(S:num->num->bool) p n`;
    `Q:num`; `N:num`] PERIODIC_COUNT_REAL) THEN
  MP_TAC(ISPECL
   [`\n. !p. prime p /\ p <= z ==> ~(S:num->num->bool) p n`; `Q:num`]
   PERIODIC_COUNT_RESIDUES) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The medium primes: steps (d) and (e).                                     *)
(*                                                                           *)
(* PRIME_SQUARE_SIEVE_TAIL: let z >= 1, let w(p) <= B for the primes p > z,  *)
(* and let t be a finite set of primes p > z. Then the sum of the w(p)/p^2   *)
(* over t is at most B/z. For each term is at most B/p^2; t lies in an       *)
(* interval from z + 1 to some b (num_FINITE), and the sum of the 1/k^2      *)
(* over z < k <= b is at most 1/z (SUM_INV_SQUARE_TAIL of Sieve/nt.ml).      *)
(* (Sieve/gt_majorant.ml of HOL Light has the last step for a finite set     *)
(* as SUM_INV_SQUARE_FINITE_TAIL; the load of that file reads many files     *)
(* that this file does not need.)                                            *)
(*                                                                           *)
(* PRIME_SQUARE_SIEVE_MEDIUM: under the same hypotheses on z and B, and      *)
(* with the period p^2 of every S(p), the n from 1 to N that lie in S(p)     *)
(* for some prime p with z < p and p^4 <= N^3 are at most B (N/z + Y) in     *)
(* number, Y the number of the primes p with p^4 <= N^3. These primes are    *)
(* finitely many (p <= p^4 <= N^3). The set is the union over them of the    *)
(* sets of the n from 1 to N in S(p), so its number is at most the sum of    *)
(* theirs (CARD_UNIONS_IMAGE_LE_NSUM of 100/primerecip.ml), and each of      *)
(* them has at most N w(p)/p^2 + w(p) <= N w(p)/p^2 + B elements             *)
(* (PERIODIC_COUNT_REAL). The sum of the first terms is at most N B/z        *)
(* (PRIME_SQUARE_SIEVE_TAIL), and that of the second is B times the number   *)
(* of these primes, which is at most B Y.                                    *)
(*                                                                           *)
(* PRIME_FOURTH_POWERS_THIN: the number Y(N) of the primes p with            *)
(* p^4 <= N^3, divided by N, tends to 0. Let e > 0, d = e/2 and N0 >= 1/d^4  *)
(* (REAL_ARCH_SIMPLE). For N > N0, 1 <= N d^4, so N^3 <= (d N)^4; a prime p  *)
(* with p^4 <= N^3 has therefore p <= d N (REAL_POW_LE2_REV), and the        *)
(* natural numbers p >= 1 with p <= d N are at most d N in number            *)
(* (CARD_NUM_LE_REAL of Sieve/nt.ml). So Y(N) <= d N < e N.                  *)
(* ------------------------------------------------------------------------- *)

let PRIME_SQUARE_SIEVE_TAIL = prove
 (`!(S:num->num->bool) B z t.
        (!p. prime p /\ z < p ==> CARD {r | r < p EXP 2 /\ S p r} <= B) /\
        1 <= z /\ FINITE t /\ (!p. p IN t ==> prime p /\ z < p)
        ==> sum t (\p. &(CARD {r | r < p EXP 2 /\ S p r}) / &p pow 2)
            <= &B / &z`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `b:num` o GEN_REWRITE_RULE I [num_FINITE]) THEN
  TRANS_TAC REAL_LE_TRANS `sum t (\p. &B * inv(&p pow 2))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[real_div] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_POW_LE; REAL_POS; REAL_OF_NUM_LE];
    ALL_TAC] THEN
  REWRITE_TAC[SUM_LMUL; real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  REWRITE_TAC[REAL_POS] THEN
  TRANS_TAC REAL_LE_TRANS `sum (z+1..b) (\p. inv(&p pow 2))` THEN
  ASM_SIMP_TAC[SUM_INV_SQUARE_TAIL] THEN MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
  SIMP_TAC[FINITE_NUMSEG; REAL_LE_INV_EQ; REAL_POW_LE; REAL_POS] THEN
  REWRITE_TAC[SUBSET; IN_NUMSEG] THEN
  ASM_MESON_TAC[ARITH_RULE `z + 1 <= p <=> z < p`]);;

let PRIME_SQUARE_SIEVE_MEDIUM = prove
 (`!(S:num->num->bool) B z N.
        (!p n. prime p ==> (S p (n + p EXP 2) <=> S p n)) /\
        (!p. prime p /\ z < p ==> CARD {r | r < p EXP 2 /\ S p r} <= B) /\
        1 <= z
        ==> &(CARD {n | n IN 1..N /\
                        ?p. prime p /\ z < p /\ p EXP 4 <= N EXP 3 /\ S p n})
            <= &B * (&N / &z + &(CARD {p | prime p /\ p EXP 4 <= N EXP 3}))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE {p | prime p /\ p EXP 4 <= N EXP 3}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `0..N EXP 3` THEN
    REWRITE_TAC[FINITE_NUMSEG; SUBSET; IN_ELIM_THM; IN_NUMSEG; LE_0] THEN
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    TRANS_TAC LE_TRANS `p EXP 4` THEN ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM EXP_1] THEN REWRITE_TAC[LE_EXP] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `t = {p | prime p /\ z < p /\ p EXP 4 <= N EXP 3}` THEN
  SUBGOAL_THEN
   `FINITE(t:num->bool) /\
    CARD t <= CARD {p | prime p /\ p EXP 4 <= N EXP 3}`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `t SUBSET {p | prime p /\ p EXP 4 <= N EXP 3}` MP_TAC THENL
     [EXPAND_TAC "t" THEN SET_TAC[];
      ASM_MESON_TAC[FINITE_SUBSET; CARD_SUBSET]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{n | n IN 1..N /\ ?p. prime p /\ z < p /\ p EXP 4 <= N EXP 3 /\ S p n} =
    UNIONS (IMAGE (\p. {n | n IN 1..N /\ (S:num->num->bool) p n}) t)`
  SUBST1_TAC THENL
   [EXPAND_TAC "t" THEN
    REWRITE_TAC[EXTENSION; IN_UNIONS; EXISTS_IN_IMAGE; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum t (\p. &N * &(CARD {r | r < p EXP 2 /\ S p r}) / &p pow 2 + &B)` THEN
  CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS
     `&(nsum t (\p. CARD {n | n IN 1..N /\ (S:num->num->bool) p n}))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LE] THEN
      MATCH_MP_TAC CARD_UNIONS_IMAGE_LE_NSUM THEN
      ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG];
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_OF_NUM_SUM] THEN MATCH_MP_TAC SUM_LE THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:num` THEN EXPAND_TAC "t" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`(S:num->num->bool) p`; `p EXP 2`; `N:num`]
      PERIODIC_COUNT_REAL) THEN
    ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:num`) THEN
    ASM_REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_POW] THEN
    REAL_ARITH_TAC;
    ASM_SIMP_TAC[SUM_ADD; SUM_LMUL; SUM_CONST] THEN
    MATCH_MP_TAC(REAL_ARITH
     `n * s <= n * b / z /\ c * b <= y * b
      ==> n * s + c * b <= b * (n / z + y)`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
      MATCH_MP_TAC PRIME_SQUARE_SIEVE_TAIL THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "t" THEN SIMP_TAC[IN_ELIM_THM];
      MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_REWRITE_TAC[REAL_POS; REAL_OF_NUM_LE]]]);;

let PRIME_FOURTH_POWERS_THIN = prove
 (`((\N. &(CARD {p | prime p /\ p EXP 4 <= N EXP 3}) / &N) ---> &0)
   sequentially`,
  REWRITE_TAC[REALLIM_SEQUENTIALLY; REAL_SUB_RZERO] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPEC `&1 / (e / &2) pow 4` REAL_ARCH_SIMPLE) THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_POW_LT; REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_TAC `N0:num`) THEN EXISTS_TAC `N0 + 1` THEN
  X_GEN_TAC `N:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < &N /\ &N0 <= &N` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT; REAL_OF_NUM_LE] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ABS_NUM; REAL_LT_LDIV_EQ] THEN
  MATCH_MP_TAC(REAL_ARITH
   `&0 < e * n /\ y <= e / &2 * n ==> y < e * n`) THEN
  ASM_SIMP_TAC[REAL_LT_MUL] THEN
  TRANS_TAC REAL_LE_TRANS `&(CARD {m | 1 <= m /\ &m <= e / &2 * &N})` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC CARD_NUM_LE_REAL THEN
    ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE; REAL_HALF; REAL_POS]] THEN
  REWRITE_TAC[REAL_OF_NUM_LE] THEN MATCH_MP_TAC CARD_SUBSET THEN
  REWRITE_TAC[FINITE_NUM_RANGE_LE; SUBSET; IN_ELIM_THM] THEN
  X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LE_1; PRIME_IMP_NZ] THEN
  MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `4` THEN
  ASM_SIMP_TAC[ARITH_EQ; REAL_LE_MUL; REAL_LT_IMP_LE; REAL_HALF; REAL_POS] THEN
  TRANS_TAC REAL_LE_TRANS `&N pow 3` THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LE]; ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_MUL] THEN
  ONCE_REWRITE_TAC[REAL_ARITH `d * n pow 4 = (n * d) * n pow 3`] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN SIMP_TAC[REAL_POW_LE; REAL_POS] THEN
  TRANS_TAC REAL_LE_TRANS `&N0 * (e / &2) pow 4` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE; REAL_HALF]);;

(* ------------------------------------------------------------------------- *)
(* The infinite product: steps (f) and (g).                                  *)
(*                                                                           *)
(* PRIME_SQUARE_SIEVE_SPLIT: for m <= n the product of any f over the        *)
(* primes p <= n is the product over the primes p <= m times the product     *)
(* over the primes p with m < p <= n (PRODUCT_UNION).                        *)
(*                                                                           *)
(* PRIME_SQUARE_SIEVE_CONVERGENT: for any S the products P(z) of the         *)
(* 1 - w(p)/p^2 over the primes p <= z tend to a limit c with 0 <= c <= 1    *)
(* and c <= P(z) for every z. Each factor lies between 0 and 1               *)
(* (PRIME_SQUARE_SIEVE_FACTOR), so 0 <= P(z) <= 1 (PRODUCT_POS_LE,           *)
(* PRODUCT_LE_1), and P(n) <= P(m) for m <= n: P(n) is P(m) times a          *)
(* product of such factors (PRIME_SQUARE_SIEVE_SPLIT). A bounded monotone    *)
(* sequence converges (CONVERGENT_REAL_BOUNDED_MONOTONE), and the limit      *)
(* inherits the bounds 0 <= P(n) and P(n) <= P(z) for n >= z                 *)
(* (REALLIM_LBOUND, REALLIM_UBOUND).                                         *)
(*                                                                           *)
(* PRIME_SQUARE_SIEVE_POSITIVE: let w(p) <= B for the primes p >= p0, and    *)
(* let P(z) tend to c. Then c > 0 if and only if w(p) < p^2 for every prime  *)
(* p. If w(q) >= q^2 for a prime q, then w(q) = q^2, the factor of q is 0,   *)
(* and P(z) = 0 for z >= q (PRODUCT_EQ_0); so c <= 0. If w(p) < p^2 for      *)
(* every prime p, every factor is positive. Let z1 = p0 + 2 B + 1, so that   *)
(* P(z1) > 0 (PRODUCT_POS_LT). For z >= z1, P(z) is P(z1) times the product  *)
(* of the 1 - w(p)/p^2 over the primes p with z1 < p <= z                    *)
(* (PRIME_SQUARE_SIEVE_SPLIT), and that product is at least 1 minus the sum  *)
(* of these w(p)/p^2 (PRODUCT_ONE_MINUS of Sieve/waring_singular.ml), which  *)
(* is at most B/z1 <= 1/2 (PRIME_SQUARE_SIEVE_TAIL). So P(z) >= P(z1)/2 for  *)
(* z >= z1, and c >= P(z1)/2 > 0.                                            *)
(* ------------------------------------------------------------------------- *)

let PRIME_SQUARE_SIEVE_SPLIT = prove
 (`!(f:num->real) m n.
        m <= n
        ==> product {p | prime p /\ p <= n} f =
            product {p | prime p /\ p <= m} f *
            product {p | prime p /\ m < p /\ p <= n} f`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (rand o rand) PRODUCT_UNION o rand o snd) THEN
  REWRITE_TAC[FINITE_ATMOST; CONJ_ASSOC] THEN
  REWRITE_TAC[GSYM CONJ_ASSOC] THEN ANTS_TAC THENL
   [REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_ELIM_THM; NOT_IN_EMPTY] THEN
    MESON_TAC[NOT_LE];
    DISCH_THEN(SUBST1_TAC o SYM) THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_UNION; IN_ELIM_THM] THEN X_GEN_TAC `p:num` THEN
    ASM_CASES_TAC `prime p` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

let PRIME_SQUARE_SIEVE_CONVERGENT = prove
 (`!(S:num->num->bool).
        ?c. &0 <= c /\ c <= &1 /\
            ((\z. product {p | prime p /\ p <= z}
                    (\p. &1 - &(CARD {r | r < p EXP 2 /\ S p r}) / &p pow 2))
             ---> c) sequentially /\
            !z. c <= product {p | prime p /\ p <= z}
                       (\p. &1 - &(CARD {r | r < p EXP 2 /\ S p r}) /
                                 &p pow 2)`,
  GEN_TAC THEN
  ABBREV_TAC
   `P = \z. product {p | prime p /\ p <= z}
              (\p. &1 - &(CARD {r | r < p EXP 2 /\ S p r}) / &p pow 2)` THEN
  SUBGOAL_THEN
   `!z. product {p | prime p /\ p <= z}
          (\p. &1 - &(CARD {r | r < p EXP 2 /\ S p r}) / &p pow 2) =
        (P:num->real) z`
   (fun th -> REWRITE_TAC[th])
  THENL [EXPAND_TAC "P" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!z. &0 <= (P:num->real) z /\ P z <= &1) /\
    (!m n. m <= n ==> P n <= P m)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[] THEN CONJ_TAC THENL
     [GEN_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC PRODUCT_POS_LE; MATCH_MP_TAC PRODUCT_LE_1] THEN
      SIMP_TAC[FINITE_ATMOST; IN_ELIM_THM; REAL_SUB_LE;
               PRIME_SQUARE_SIEVE_FACTOR;
               REAL_ARITH `&1 - u <= &1 <=> &0 <= u`];
      REPEAT STRIP_TAC THEN
      FIRST_ASSUM(fun th ->
        REWRITE_TAC[MATCH_MP PRIME_SQUARE_SIEVE_SPLIT th]) THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC PRODUCT_POS_LE; MATCH_MP_TAC PRODUCT_LE_1] THEN
      SIMP_TAC[FINITE_ATMOST; CONJ_ASSOC; IN_ELIM_THM; REAL_SUB_LE;
               PRIME_SQUARE_SIEVE_FACTOR;
               REAL_ARITH `&1 - u <= &1 <=> &0 <= u`]];
    ALL_TAC] THEN
  MP_TAC(ISPEC `P:num->real` CONVERGENT_REAL_BOUNDED_MONOTONE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[real_bounded; FORALL_IN_IMAGE; IN_UNIV] THEN
      EXISTS_TAC `&1` THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`];
      DISJ2_TAC THEN GEN_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:real` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!z. c <= (P:num->real) z` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UBOUND) THEN
    EXISTS_TAC `P:num->real` THEN
    ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; EVENTUALLY_SEQUENTIALLY] THEN
    EXISTS_TAC `z:num` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC(ISPEC `sequentially` REALLIM_LBOUND) THEN
    EXISTS_TAC `P:num->real` THEN
    ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; EVENTUALLY_SEQUENTIALLY];
    ASM_MESON_TAC[REAL_LE_TRANS]]);;

let PRIME_SQUARE_SIEVE_POSITIVE = prove
 (`!(S:num->num->bool) B p0 c.
        (!p. prime p /\ p0 <= p ==> CARD {r | r < p EXP 2 /\ S p r} <= B) /\
        ((\z. product {p | prime p /\ p <= z}
                (\p. &1 - &(CARD {r | r < p EXP 2 /\ S p r}) / &p pow 2))
         ---> c) sequentially
        ==> (&0 < c <=>
             !p. prime p ==> CARD {r | r < p EXP 2 /\ S p r} < p EXP 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN X_GEN_TAC `q:num` THEN DISCH_TAC THEN
    GEN_REWRITE_TAC I [GSYM NOT_LE] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`sequentially`;
      `\z. product {p | prime p /\ p <= z}
             (\p. &1 - &(CARD {r | r < p EXP 2 /\ S p r}) / &p pow 2)`;
      `c:real`; `&0`] REALLIM_UBOUND) THEN
    ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; EVENTUALLY_SEQUENTIALLY;
                    NOT_IMP; REAL_NOT_LE] THEN
    EXISTS_TAC `q:num` THEN X_GEN_TAC `z:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `x = &0 ==> x <= &0`) THEN
    SIMP_TAC[PRODUCT_EQ_0; FINITE_ATMOST] THEN EXISTS_TAC `q:num` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    SUBGOAL_THEN `CARD {r | r < q EXP 2 /\ S q r} = q EXP 2` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[GSYM LE_ANTISYM; PERIODIC_COUNT_RESIDUES]; ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_POW] THEN
    MATCH_MP_TAC(REAL_FIELD
     `~(q = &0) ==> &1 - q pow 2 / q pow 2 = &0`) THEN
    ASM_SIMP_TAC[REAL_OF_NUM_EQ; PRIME_IMP_NZ];
    ALL_TAC] THEN
  DISCH_TAC THEN ABBREV_TAC `z1 = p0 + 2 * B + 1` THEN
  MATCH_MP_TAC REAL_LTE_TRANS THEN
  EXISTS_TAC
   `product {p | prime p /\ p <= z1}
      (\p. &1 - &(CARD {r | r < p EXP 2 /\ S p r}) / &p pow 2) / &2` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[REAL_HALF] THEN MATCH_MP_TAC PRODUCT_POS_LT THEN
    REWRITE_TAC[FINITE_ATMOST; IN_ELIM_THM; REAL_SUB_LT] THEN
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN REWRITE_TAC[REAL_OF_NUM_POW] THEN
    ASM_SIMP_TAC[REAL_LT_LDIV_EQ; REAL_OF_NUM_LT; EXP_LT_0; PRIME_IMP_NZ;
                 REAL_MUL_LID];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPEC `sequentially` REALLIM_LBOUND) THEN
  EXISTS_TAC
   `\z. product {p | prime p /\ p <= z}
          (\p. &1 - &(CARD {r | r < p EXP 2 /\ S p r}) / &p pow 2)` THEN
  ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; EVENTUALLY_SEQUENTIALLY] THEN
  EXISTS_TAC `z1:num` THEN X_GEN_TAC `z:num` THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP PRIME_SQUARE_SIEVE_SPLIT th]) THEN
  GEN_REWRITE_TAC LAND_CONV [real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PRODUCT_POS_LE THEN
    SIMP_TAC[FINITE_ATMOST; IN_ELIM_THM; REAL_SUB_LE;
             PRIME_SQUARE_SIEVE_FACTOR];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {p | prime p /\ z1 < p /\ p <= z}` ASSUME_TAC THENL
   [REWRITE_TAC[CONJ_ASSOC; FINITE_ATMOST]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (rand o rand) PRODUCT_ONE_MINUS o rand o snd) THEN
  ASM_SIMP_TAC[IN_ELIM_THM; PRIME_SQUARE_SIEVE_FACTOR] THEN
  MP_TAC(ISPECL
   [`S:num->num->bool`; `B:num`; `z1:num`;
    `{p | prime p /\ z1 < p /\ p <= z}`] PRIME_SQUARE_SIEVE_TAIL) THEN
  ASM_SIMP_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `b <= inv(&2) ==> s <= b ==> &1 - s <= p ==> inv(&2) <= p`) THEN
  SUBGOAL_THEN `&0 < &z1` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN EXPAND_TAC "z1" THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL] THEN
  MP_TAC(SPEC `p0:num` REAL_POS) THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The sieve: steps (h) and (i).                                             *)
(*                                                                           *)
(* PRIME_SQUARE_SIEVE_COUNT: let every S(p) have the period p^2, let         *)
(* z >= 1 and w(p) <= B for the primes p > z, and let N >= 1. With U(N) the  *)
(* number of the n from 1 to N that lie in no S(p) with p a prime and        *)
(* p^4 <= n^3, and P, Q, Y as before,                                        *)
(*   |U(N)/N - P(z)| <= B/z + (Q(z) + z^4)/N + B Y(N)/N.                     *)
(* Let T(N) be the number of the n from 1 to N that lie in no S(p) with p a  *)
(* prime p <= z, and M(N) the number of those that lie in S(p) for some      *)
(* prime p with z < p and p^4 <= N^3. Then U(N) <= T(N) + z^4: an n that is  *)
(* counted by U and is not below z^4 is counted by T, as a prime p <= z has  *)
(* p^4 <= z^4 <= n <= n^3. And T(N) <= U(N) + M(N): an n that is counted by  *)
(* T and not by U lies in S(p) for a prime p with p^4 <= n^3 <= N^3, and     *)
(* p > z. With |T(N) - N P(z)| <= Q(z) (PRIME_SQUARE_SIEVE_SMALL) and        *)
(* M(N) <= B (N/z + Y(N)) (PRIME_SQUARE_SIEVE_MEDIUM) this is the claim,     *)
(* after division by N.                                                      *)
(*                                                                           *)
(* PRIME_SQUARE_SIEVE: the theorem. The limit c of the products is that of   *)
(* PRIME_SQUARE_SIEVE_CONVERGENT. For the proportions let e > 0. As          *)
(* |P(z) - c| + B/z tends to 0 (REALLIM_1_OVER_N), there is z1 with          *)
(* |P(z) - c| + B/z < e/2 for z >= z1; let z = z1 + p0 + 1. For this z the   *)
(* numbers (Q(z) + z^4)/N + B Y(N)/N tend to 0 as N grows                    *)
(* (PRIME_FOURTH_POWERS_THIN), so they are below e/2 from some N0 on. For    *)
(* N > N0, PRIME_SQUARE_SIEVE_COUNT gives |U(N)/N - c| < e. The clause on    *)
(* c > 0 is PRIME_SQUARE_SIEVE_POSITIVE: w(p) < p^2 says that some r < p^2   *)
(* is not in S(p) (CARD_PSUBSET), and if some n is not in S(p), then         *)
(* n MOD p^2 is not (PERIODIC_RESIDUE).                                      *)
(* ------------------------------------------------------------------------- *)

let PRIME_SQUARE_SIEVE_COUNT = prove
 (`!(S:num->num->bool) B z N.
        (!p n. prime p ==> (S p (n + p EXP 2) <=> S p n)) /\
        (!p. prime p /\ z < p ==> CARD {r | r < p EXP 2 /\ S p r} <= B) /\
        1 <= z /\ 1 <= N
        ==> abs(&(CARD {n | n IN 1..N /\
                            !p. prime p /\ p EXP 4 <= n EXP 3 ==> ~S p n}) /
                &N -
                product {p | prime p /\ p <= z}
                  (\p. &1 - &(CARD {r | r < p EXP 2 /\ S p r}) / &p pow 2))
            <= &B * inv(&z) +
               (&(nproduct {p | prime p /\ p <= z} (\p. p EXP 2)) +
                &z pow 4) * inv(&N) +
               &B * &(CARD {p | prime p /\ p EXP 4 <= N EXP 3}) / &N`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`S:num->num->bool`; `z:num`; `N:num`]
    PRIME_SQUARE_SIEVE_SMALL) THEN
  MP_TAC(SPECL [`S:num->num->bool`; `B:num`; `z:num`; `N:num`]
    PRIME_SQUARE_SIEVE_MEDIUM) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `&(CARD {n | n IN 1..N /\ !p. prime p /\ p EXP 4 <= n EXP 3 ==> ~S p n})
    <= &(CARD {n | n IN 1..N /\ !p. prime p /\ p <= z ==> ~S p n}) +
       &z pow 4 /\
    &(CARD {n | n IN 1..N /\ !p. prime p /\ p <= z ==> ~S p n})
    <= &(CARD {n | n IN 1..N /\
                   !p. prime p /\ p EXP 4 <= n EXP 3 ==> ~S p n}) +
       &(CARD {n | n IN 1..N /\
                   ?p. prime p /\ z < p /\ p EXP 4 <= N EXP 3 /\ S p n})`
  MP_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_ADD; REAL_OF_NUM_LE] THEN
    CONJ_TAC THENL
     [TRANS_TAC LE_TRANS
       `CARD({n | n IN 1..N /\ !p. prime p /\ p <= z ==> ~S p n} UNION
             {n | n < z EXP 4})` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC CARD_SUBSET THEN
        SIMP_TAC[FINITE_UNION; FINITE_RESTRICT; FINITE_NUMSEG;
                 FINITE_NUMSEG_LT] THEN
        REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN
        X_GEN_TAC `n:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        ASM_CASES_TAC `n < z EXP 4` THEN ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `p:num` THEN STRIP_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        TRANS_TAC LE_TRANS `z EXP 4` THEN ASM_REWRITE_TAC[EXP_MONO_LE] THEN
        TRANS_TAC LE_TRANS `n:num` THEN
        CONJ_TAC THENL [ASM_REWRITE_TAC[GSYM NOT_LT]; ALL_TAC] THEN
        GEN_REWRITE_TAC LAND_CONV [GSYM EXP_1] THEN
        REWRITE_TAC[LE_EXP] THEN ARITH_TAC;
        W(MP_TAC o PART_MATCH (lhand o rand) CARD_UNION_LE o lhand o snd) THEN
        SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG; FINITE_NUMSEG_LT;
                 CARD_NUMSEG_LT]];
      TRANS_TAC LE_TRANS
       `CARD({n | n IN 1..N /\
                  !p. prime p /\ p EXP 4 <= n EXP 3 ==> ~S p n} UNION
             {n | n IN 1..N /\
                  ?p. prime p /\ z < p /\ p EXP 4 <= N EXP 3 /\ S p n})` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC CARD_SUBSET THEN
        SIMP_TAC[FINITE_UNION; FINITE_RESTRICT; FINITE_NUMSEG] THEN
        REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM; IN_NUMSEG] THEN
        X_GEN_TAC `n:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[TAUT `p \/ q <=> ~p ==> q`; NOT_FORALL_THM; NOT_IMP] THEN
        MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[GSYM NOT_LE] THEN CONJ_TAC THENL
         [ASM_MESON_TAC[]; ALL_TAC] THEN
        TRANS_TAC LE_TRANS `n EXP 3` THEN ASM_REWRITE_TAC[EXP_MONO_LE];
        MATCH_MP_TAC CARD_UNION_LE THEN
        SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG]]];
    SUBGOAL_THEN `&0 < &N /\ &0 < &z` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_FIELD `&0 < n ==> u / n - p = (u - n * p) / n`;
                 REAL_ABS_DIV; REAL_ARITH `&0 < n ==> abs n = n`;
                 REAL_LE_LDIV_EQ; REAL_FIELD
      `&0 < n /\ &0 < z
       ==> (b * inv z + q * inv n + b * y / n) * n = b * (n / z + y) + q`] THEN
    MATCH_MP_TAC(REAL_ARITH
     `&0 <= z4 /\ &0 <= m
      ==> u <= t + z4 /\ t <= u + m
          ==> m <= b ==> abs(t - x) <= q ==> abs(u - x) <= b + q + z4`) THEN
    SIMP_TAC[REAL_POW_LE; REAL_POS]]);;

let PRIME_SQUARE_SIEVE = prove
 (`!(S:num->num->bool) B.
        (!p n. prime p ==> (S p (n + p EXP 2) <=> S p n)) /\
        (?p0. !p. prime p /\ p0 <= p
                  ==> CARD {r | r < p EXP 2 /\ S p r} <= B)
        ==> ?c. ((\z. product {p | prime p /\ p <= z}
                        (\p. &1 - &(CARD {r | r < p EXP 2 /\ S p r}) /
                                  &p pow 2))
                 ---> c) sequentially /\
                ((\N. &(CARD {n | n IN 1..N /\
                                 !p. prime p /\ p EXP 4 <= n EXP 3
                                     ==> ~S p n}) / &N)
                 ---> c) sequentially /\
                (&0 < c <=> !p. prime p ==> ?n. ~S p n)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `p0:num`)) THEN
  X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC
   (SPEC `S:num->num->bool` PRIME_SQUARE_SIEVE_CONVERGENT) THEN
  EXISTS_TAC `c:real` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[REALLIM_SEQUENTIALLY] THEN X_GEN_TAC `e:real` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `((\z. abs(product {p | prime p /\ p <= z}
                 (\p. &1 - &(CARD {r | r < p EXP 2 /\ S p r}) / &p pow 2) -
                c) + &B * inv(&z)) ---> &0) sequentially`
    MP_TAC THENL
     [MATCH_MP_TAC REALLIM_NULL_ADD THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[REALLIM_NULL_ABS; GSYM REALLIM_NULL];
        MATCH_MP_TAC REALLIM_NULL_LMUL THEN REWRITE_TAC[REALLIM_1_OVER_N]];
      ALL_TAC] THEN
    REWRITE_TAC[REALLIM_SEQUENTIALLY; REAL_SUB_RZERO] THEN
    DISCH_THEN(MP_TAC o SPEC `e / &2`) THEN ASM_REWRITE_TAC[REAL_HALF] THEN
    DISCH_THEN(X_CHOOSE_THEN `z1:num`
     (MP_TAC o SPEC `z1 + p0 + 1`)) THEN
    REWRITE_TAC[LE_ADD] THEN ABBREV_TAC `z = z1 + p0 + 1` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `((\N. (&(nproduct {p | prime p /\ p <= z} (\p. p EXP 2)) + &z pow 4) *
            inv(&N) +
            &B * &(CARD {p | prime p /\ p EXP 4 <= N EXP 3}) / &N) ---> &0)
      sequentially`
    MP_TAC THENL
     [MATCH_MP_TAC REALLIM_NULL_ADD THEN CONJ_TAC THEN
      MATCH_MP_TAC REALLIM_NULL_LMUL THEN
      REWRITE_TAC[REALLIM_1_OVER_N; PRIME_FOURTH_POWERS_THIN];
      ALL_TAC] THEN
    REWRITE_TAC[REALLIM_SEQUENTIALLY; REAL_SUB_RZERO] THEN
    DISCH_THEN(MP_TAC o SPEC `e / &2`) THEN ASM_REWRITE_TAC[REAL_HALF] THEN
    DISCH_THEN(X_CHOOSE_TAC `N0:num`) THEN EXISTS_TAC `N0 + 1` THEN
    X_GEN_TAC `N:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `N:num`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`S:num->num->bool`; `B:num`; `z:num`; `N:num`]
      PRIME_SQUARE_SIEVE_COUNT) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
      X_GEN_TAC `p:num` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH
       `abs(abs(p - c) + b) < e / &2
        ==> abs(u - p) <= b + h ==> abs h < e / &2 ==> abs(u - c) < e`) THEN
      FIRST_X_ASSUM ACCEPT_TAC];
    MP_TAC(SPECL [`S:num->num->bool`; `B:num`; `p0:num`; `c:real`]
      PRIME_SQUARE_SIEVE_POSITIVE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC(MESON[]
     `(!p:num. P p ==> (A p <=> B p))
      ==> ((!p. P p ==> A p) <=> (!p. P p ==> B p))`) THEN
    X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(p EXP 2 = 0)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ]; ALL_TAC] THEN
    EQ_TAC THENL
     [ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
      REWRITE_TAC[NOT_EXISTS_THM; NOT_LT] THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[CARD_NUMSEG_LT; LE_REFL];
      DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM CARD_NUMSEG_LT] THEN
      MATCH_MP_TAC CARD_PSUBSET THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; PSUBSET_ALT; SUBSET; IN_ELIM_THM] THEN
      CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
      EXISTS_TAC `n MOD p EXP 2` THEN ASM_REWRITE_TAC[MOD_LT_EQ] THEN
      MP_TAC(ISPECL [`(S:num->num->bool) p`; `p EXP 2`] PERIODIC_RESIDUE) THEN
      ASM_MESON_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* A set without two elements at a small distance in one class: step (j).    *)
(*                                                                           *)
(* THIN_SET_COUNT: let M and J be other than 0, and let L be a set of        *)
(* natural numbers such that for n >= n1 in L none of the numbers n + j M    *)
(* with 1 <= j <= J is in L. Then L has at most n1 + M (N DIV (J M) + 1)     *)
(* elements from 1 to N. The elements below n1 are at most n1. On the set s  *)
(* of the others the map n |-> (n MOD M, n DIV (J M)) is injective: let      *)
(* x < y in s have the same image. Then y = x + j M for some j (CONG_LE of   *)
(* Library/pocklington.ml), j M = y - x is positive and less than J M, as    *)
(* x and y have the same quotient by J M (DIVISION), so 1 <= j <= J,         *)
(* against the hypothesis. The image lies in the set of the pairs (r,k)      *)
(* with r < M and k < N DIV (J M) + 1, which has M (N DIV (J M) + 1)         *)
(* elements (CARD_CROSS).                                                    *)
(* ------------------------------------------------------------------------- *)

let THIN_SET_COUNT = prove
 (`!(L:num->bool) M J n1 N.
        ~(M = 0) /\ ~(J = 0) /\
        (!n j. n1 <= n /\ n IN L /\ 1 <= j /\ j <= J ==> ~(n + j * M IN L))
        ==> CARD {n | n IN 1..N /\ n IN L} <= n1 + M * (N DIV (J * M) + 1)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `s = {n | n IN 1..N /\ n IN (L:num->bool) /\ n1 <= n}` THEN
  SUBGOAL_THEN `FINITE(s:num->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG]; ALL_TAC] THEN
  TRANS_TAC LE_TRANS `CARD({n:num | n < n1} UNION s)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET THEN
    ASM_REWRITE_TAC[FINITE_UNION; FINITE_NUMSEG_LT] THEN EXPAND_TAC "s" THEN
    REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN MESON_TAC[NOT_LT];
    ALL_TAC] THEN
  TRANS_TAC LE_TRANS `CARD {n:num | n < n1} + CARD(s:num->bool)` THEN
  ASM_SIMP_TAC[CARD_UNION_LE; FINITE_NUMSEG_LT] THEN
  REWRITE_TAC[CARD_NUMSEG_LT; LE_ADD_LCANCEL] THEN
  TRANS_TAC LE_TRANS
   `CARD(IMAGE (\n. n MOD M,n DIV (J * M)) (s:num->bool))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC EQ_IMP_LE THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[PAIR_EQ] THEN
    MATCH_MP_TAC WLOG_LT THEN REWRITE_TAC[] THEN CONJ_TAC THENL
     [MESON_TAC[]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:num`; `y:num`] THEN DISCH_TAC THEN
    EXPAND_TAC "s" THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`y:num`; `x:num`; `M:num`] CONG_LE) THEN
    ASM_SIMP_TAC[LT_IMP_LE; CONG] THEN
    DISCH_THEN(X_CHOOSE_TAC `j:num`) THEN
    SUBGOAL_THEN `j * M < J * M /\ 0 < j * M` MP_TAC THENL
     [MP_TAC(SPECL [`x:num`; `J * M:num`] DIVISION) THEN
      MP_TAC(SPECL [`y:num`; `J * M:num`] DIVISION) THEN
      ASM_REWRITE_TAC[MULT_EQ_0] THEN ASM_ARITH_TAC;
      REWRITE_TAC[LT_MULT_RCANCEL; LT_MULT] THEN STRIP_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`x:num`; `j:num`]) THEN
    ASM_SIMP_TAC[LT_IMP_LE; ARITH_RULE `1 <= j <=> 0 < j`] THEN
    ASM_MESON_TAC[ADD_SYM];
    ALL_TAC] THEN
  TRANS_TAC LE_TRANS
   `CARD({r | r < M} CROSS {k | k < N DIV (J * M) + 1})` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET THEN
    SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LT] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_CROSS; IN_ELIM_THM] THEN
    EXPAND_TAC "s" THEN REWRITE_TAC[IN_ELIM_THM; IN_NUMSEG] THEN
    ASM_SIMP_TAC[MOD_LT_EQ; ARITH_RULE `a < b + 1 <=> a <= b`; DIV_MONO];
    SIMP_TAC[CARD_CROSS; FINITE_NUMSEG_LT; CARD_NUMSEG_LT; LE_REFL]]);;

prioritize_real();;
prioritize_num();;
