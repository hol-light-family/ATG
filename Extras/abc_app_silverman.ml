(* ========================================================================= *)
(* Silverman's theorem from the abc conjecture: for every base a >= 2 the    *)
(* primes p <= x with a^(p-1) not congruent to 1 modulo p^2 are at least     *)
(* c log x.                                                                  *)
(*                                                                           *)
(*   ABC_APP_NON_WIEFERICH_COUNT                                             *)
(*     |- !a. 2 <= a                                                         *)
(*            ==> ?c X. &0 < c /\                                            *)
(*                      !x. X <= x                                           *)
(*                          ==> c * log x                                    *)
(*                              <= &(CARD {p | prime p /\ &p <= x /\         *)
(*                                             ~((a EXP (p - 1) == 1)        *)
(*                                               (mod (p EXP 2)))})          *)
(*   ABC_APP_NON_WIEFERICH                                                   *)
(*     |- !a. 2 <= a                                                         *)
(*            ==> INFINITE {p | prime p /\                                   *)
(*                              ~((a EXP (p - 1) == 1) (mod (p EXP 2)))}     *)
(*                                                                           *)
(* In words: a prime p with a^(p-1) = 1 (mod p^2) is called a Wieferich      *)
(* prime to the base a (1093 and 3511 are such primes for a = 2). For every  *)
(* a >= 2 there are c > 0 and X such that for all x >= X at least c log x    *)
(* primes p <= x are not Wieferich primes to the base a; in particular       *)
(* these primes are infinitely many. The statements have no hypothesis: the  *)
(* abc conjecture is a theorem of this repository (ABC_RATIONAL_REDUCTION of *)
(* ABC/abc_rational_deduction.ml), cited here in the form ABC_APP_COPRIME of *)
(* ABC/abc_app_lib.ml. The constants c and X are only said to exist (X comes *)
(* from the constant of the abc theorem), and the count is c log x and no    *)
(* more. The primes that divide a are counted: for them a^(p-1) is 0         *)
(* modulo p.                                                                 *)
(*                                                                           *)
(* The source is J. H. Silverman, "Wieferich's criterion and the             *)
(* abc-conjecture", Journal of Number Theory 30 (1988), 226-237.             *)
(*                                                                           *)
(* Five steps are stated for themselves; the first two and the last use no   *)
(* hypothesis, the third and the fourth are from abc:                        *)
(*                                                                           *)
(*   ABC_APP_WIEFERICH_LIFT                                                  *)
(*     |- !a n p. prime p /\ ~(p divides a) /\                               *)
(*                (a EXP (p - 1) == 1) (mod (p EXP 2)) /\                    *)
(*                (a EXP n == 1) (mod p)                                     *)
(*                ==> (a EXP n == 1) (mod (p EXP 2))                         *)
(*   ABC_APP_SILVERMAN_DENSITY                                               *)
(*     |- !N. &N / &7                                                        *)
(*            <= &(CARD {n | 1 <= n /\ n <= N /\                             *)
(*                           sum {q | prime q /\ q divides n} (\q. inv(&q))  *)
(*                           <= &7 / &8})                                    *)
(*   ABC_APP_SILVERMAN_EXACT_PART                                            *)
(*     |- !a j. 2 <= a                                                       *)
(*              ==> ?N. !n. N <= n                                           *)
(*                          ==> a EXP (j * n)                                *)
(*                              < nproduct                                   *)
(*                                 {p | prime p /\ p divides a EXP n - 1 /\  *)
(*                                      ~(p EXP 2 divides a EXP n - 1)}      *)
(*                                 (\p. p) EXP (j + 1)                       *)
(*   ABC_APP_SILVERMAN_PRIMITIVE                                             *)
(*     |- !a. 2 <= a                                                         *)
(*            ==> ?N. !n. N <= n /\                                          *)
(*                        sum {q | prime q /\ q divides n} (\q. inv(&q))     *)
(*                        <= &7 / &8                                         *)
(*                        ==> ?p. prime p /\ order p a = n /\                *)
(*                                p divides a EXP n - 1 /\                   *)
(*                                ~(p EXP 2 divides a EXP n - 1)             *)
(*   ABC_APP_SILVERMAN_COUNT                                                 *)
(*     |- !P f b.                                                            *)
(*          2 <= b /\                                                        *)
(*          (?N. !n. N <= n /\                                               *)
(*                   sum {q | prime q /\ q divides n} (\q. inv(&q))          *)
(*                   <= &7 / &8                                              *)
(*                   ==> ?p. prime p /\ P p /\ f p = n /\ p <= b EXP n)      *)
(*          ==> ?c X. &0 < c /\                                              *)
(*                    !x. X <= x                                             *)
(*                        ==> c * log x                                      *)
(*                            <= &(CARD {p | prime p /\ &p <= x /\ P p})     *)
(*                                                                           *)
(* In words: if p is a Wieferich prime to the base a and a^n is 1 modulo p,  *)
(* then a^n is 1 modulo p^2. Write s(n) for the sum of 1/q over the primes q *)
(* that divide n: at least one seventh of the numbers n <= N have            *)
(* s(n) <= 7/8. Write u for the product of the primes that divide a^n - 1    *)
(* exactly once (p divides it and p^2 does not): for every exponent j and    *)
(* all large n, u^(j+1) exceeds a^(j n). For every large n with s(n) <= 7/8  *)
(* some prime p divides a^n - 1 exactly once and a has the order n           *)
(* modulo p. The last statement is the counting argument by itself, for a    *)
(* property P of primes and a function f on them: if for every large n with  *)
(* s(n) <= 7/8 some prime p <= b^n with the property P has f(p) = n, then    *)
(* at least c log x primes p <= x have the property P, for all large x; and  *)
(* a count of this kind makes the set of the primes with the property P      *)
(* infinite (ABC_APP_SILVERMAN_COUNT_INFINITE).                              *)
(*                                                                           *)
(* In the statements:                                                        *)
(*                                                                           *)
(* - a, b, j, n, N, p and q are natural numbers, & embeds them in the real   *)
(*   numbers, c, X and x are real numbers, and log is the natural logarithm. *)
(*   The subtraction of natural numbers is cut off at 0; for a >= 2 and      *)
(*   n >= 1 the term a EXP n - 1 is the number a^n - 1 >= 1.                 *)
(* - order p a (Library/pocklington.ml of HOL Light) is the order of a       *)
(*   modulo p: the number d with a^k = 1 (mod p) exactly for the multiples k *)
(*   of d. For a prime p that does not divide a it is the least d >= 1 with  *)
(*   p | a^d - 1.                                                            *)
(* - nproduct s (\p. p) is the product of the members of the set s.          *)
(* - abc_radical m (ABC/abc_basic.ml) is the radical of m, the product of    *)
(*   the primes that divide m, written rad(m) below.                         *)
(*                                                                           *)
(* The route.                                                                *)
(* - The lift (ABC_APP_WIEFERICH_LIFT, with ABC_APP_SILVERMAN_BINOMIAL_CONG  *)
(*   and ABC_APP_SILVERMAN_CONG_LIFT). With k the order of a modulo p and    *)
(*   p - 1 = k j, x = a^k is 1 + t p, and x^j is 1 + j t p modulo p^2; so p  *)
(*   divides j t, hence t, as j < p. So a^k is 1 modulo p^2, and k divides   *)
(*   n. As it is used (ABC_APP_SILVERMAN_EXACT_PRIME): a prime that divides  *)
(*   a^n - 1 exactly once is not a Wieferich prime to the base a.            *)
(* - The density (ABC_APP_SILVERMAN_DENSITY). The sum of s(n) over n <= N is *)
(*   the sum over the primes q of 1/q times the number of the multiples of q *)
(*   up to N, which is at most N/q (CARD_MULTIPLES_LE of Sieve/nt.ml of HOL  *)
(*   Light); and the sum of 1/q^2 over q >= 2 is at most 1/4 + 1/2           *)
(*   (SUM_INV_SQUARE_TAIL of the same file). So the sum of s(n) is at most   *)
(*   3N/4. As 1 - (8/7) s(n) is at most 1 if s(n) <= 7/8 and at most 0       *)
(*   otherwise, the n <= N with s(n) <= 7/8 are at least                     *)
(*   N - (8/7)(3/4)N = N/7.                                                  *)
(* - The primes that divide exactly once (ABC_APP_SILVERMAN_RADICAL_EXACT).  *)
(*   For m >= 1 let u be the product of the primes p such that p divides m   *)
(*   and p^2 does not. Then rad(m)^2 divides u m, so that rad(m)^2 <= u m.   *)
(* - The orders (ABC_APP_SILVERMAN_ORDER_DIVISOR,                            *)
(*   ABC_APP_SILVERMAN_PROPER_ORDERS). Let p divide a^n - 1, n >= 1, and let *)
(*   the order d of a modulo p be different from n. Then n = d j with j > 1, *)
(*   and for a prime q that divides j the order d divides n/q, so that p     *)
(*   divides a^(n/q) - 1. Hence a product of distinct primes of this kind    *)
(*   divides the product of the numbers a^(n/q) - 1 over the primes q that   *)
(*   divide n, and is at most a^k, where k is the sum of n/q, that is,       *)
(*   n s(n).                                                                 *)
(* - The exact part (ABC_APP_SILVERMAN_EXACT_PART). Let m = a^n - 1 and u as *)
(*   above. The abc theorem with the exponent (4j + 4)/(4j + 3), for         *)
(*   1 + m = a^n, gives a^n < C r^((4j + 4)/(4j + 3)) with                   *)
(*   r = rad(m a^n) <= a rad(m) (ABC_APP_RADICAL_MUL_LE,                     *)
(*   ABC_APP_RADICAL_POW, ABC_APP_RADICAL_LE of Extras/abc_app_restored.ml), *)
(*   and r^2 <= a^2 u m <= a^2 u a^n. In powers (ABC_APP_SILVERMAN_RPOW_POW: *)
(*   x <= c r^s with s q = p gives x^q <= c^q r^p):                          *)
(*   a^((4j + 3) n) <= C^(4j + 3) r^(4j + 4)                                 *)
(*   <= C^(4j + 3) (a^2 u a^n)^(2j + 2). If u^(j+1) <= a^(j n), the right    *)
(*   side is at most C^(4j + 3) a^(4j + 4) a^((4j + 2) n), that is,          *)
(*   a^n <= C^(4j + 3) a^(4j + 4). As n < a^n (ABC_APP_SILVERMAN_LT_EXP), n  *)
(*   is below this bound. Beyond it u^(j+1) exceeds a^(j n).                 *)
(* - A prime of order n (ABC_APP_SILVERMAN_PRIMITIVE). Let s(n) <= 7/8, so   *)
(*   that 8 k <= 7 n for k = n s(n), and suppose that no prime that divides  *)
(*   a^n - 1 exactly once has the order n. Then u <= a^k by the orders, and  *)
(*   u^8 <= a^(8 k) <= a^(7 n), which the exact part with j = 7 excludes for *)
(*   large n.                                                                *)
(* - The count (ABC_APP_SILVERMAN_COUNT, ABC_APP_NON_WIEFERICH_COUNT). Let N *)
(*   be the bound of the hypothesis, x >= b^(14 N + 2), and M the integer    *)
(*   part of log x / log b, so that b^M <= x. For every n with N <= n <= M   *)
(*   and s(n) <= 7/8 take a prime p as in the hypothesis: p <= b^n <= x and  *)
(*   f(p) = n. These n are values of f on the primes that are counted, and   *)
(*   so their number, at least M/7 - N by the density, is at most the count. *)
(*   And M/7 - N >= log x / (14 log b), as log x / log b >= 14 N + 2. For    *)
(*   Silverman's theorem b = a, f(p) is the order of a modulo p, and the     *)
(*   prime of the last step serves: it is at most a^n - 1, and it is not a   *)
(*   Wieferich prime, as it divides a^n - 1 exactly once.                    *)
(* - The infinitude (ABC_APP_SILVERMAN_COUNT_INFINITE,                       *)
(*   ABC_APP_NON_WIEFERICH): a finite set of such primes would bound c log x *)
(*   for all large x.                                                        *)
(*                                                                           *)
(* Two more lemmas treat the case of finitely many such primes with the      *)
(* product P, which the theorem excludes: then (a^n - 1) P^2 is powerful by  *)
(* the lift, and rad(a^n - 1)^2 <= P^2 (a^n - 1)                             *)
(* (ABC_APP_SILVERMAN_RADICAL_BOUND, with ABC_APP_RADICAL_POWERFUL and       *)
(* ABC_APP_RADICAL_MONO); and x <= c r^(3/2) with r^2 <= b x gives           *)
(* x <= c^4 b^3 (ABC_APP_SILVERMAN_REAL_BOUND), so that the abc theorem with *)
(* the exponent 3/2 would bound a^n by C^4 (P a)^6 for all n. The theorems   *)
(* above do not use them.                                                    *)
(*                                                                           *)
(* The file needs the proof of the abc conjecture with the library for its   *)
(* applications (ABC/abc_basic.ml: the radical; ABC/abc_app_lib.ml:          *)
(* ABC_APP_COPRIME, ABC_APP_NPRODUCT_PRIMES_EXP_DIVIDES and                  *)
(* ABC_APP_RADICAL_MONO; Extras/abc_app_restored.ml: the radical lemmas      *)
(* named above). Of HOL Light it uses, through Tensor/lib_prelude.ml,        *)
(* Library/pocklington.ml (the order with ORDER_DIVIDES and ORDER_WORKS;     *)
(* FERMAT_LITTLE_PRIME), Library/floor.ml, Library/products.ml (EXP_NSUM,    *)
(* NPRODUCT_LE), 100/bertrand.ml (NPRODUCT_PRIMES_DIVIDES),                  *)
(* Sieve/characters.ml (DIVIDES_NPRODUCT_ELEMENT), Sieve/nt.ml (the two      *)
(* lemmas named in the route, FINITE_PRIME_DIVISORS, FINITE_NUM_RANGE_LE)    *)
(* and Multivariate/transcendentals.ml (log and rpow).                       *)
(* Priority: num.                                                            *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "ABC/abc_basic.ml";;
needs "ABC/abc_rational_deduction.ml";;
needs "ABC/abc_app_lib.ml";;
needs "Extras/abc_app_restored.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The Wieferich lift.                                                       *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_SILVERMAN_BINOMIAL_CONG = prove
 (`!t p j:num. ((1 + t * p) EXP j == 1 + j * t * p) (mod (p EXP 2))`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[EXP; MULT_CLAUSES; ADD_CLAUSES; CONG_REFL] THEN
  MATCH_MP_TAC CONG_TRANS THEN
  EXISTS_TAC `(1 + t * p) * (1 + j * t * p):num` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONG_MULT THEN ASM_REWRITE_TAC[CONG_REFL];
    REWRITE_TAC[EXP_2] THEN NUMBER_TAC]);;

let ABC_APP_SILVERMAN_CONG_LIFT = prove
 (`!x j p:num. prime p /\ ~(p divides j) /\ (x == 1) (mod p) /\
               (x EXP j == 1) (mod (p EXP 2))
               ==> (x == 1) (mod (p EXP 2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?m. x = 1 + m * p` (X_CHOOSE_THEN `m:num` SUBST_ALL_TAC) THENL
   [ASM_MESON_TAC[CONG_TO_1; PRIME_1]; ALL_TAC] THEN
  MP_TAC(SPECL [`m:num`; `p:num`; `j:num`]
    ABC_APP_SILVERMAN_BINOMIAL_CONG) THEN
  UNDISCH_TAC `((1 + m * p) EXP j == 1) (mod (p EXP 2))` THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (NUMBER_RULE
   `(x == 1) (mod n) /\ (x == 1 + y) (mod n) ==> n divides y`)) THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  REWRITE_TAC[EXP_2; ARITH_RULE `j * m * p = (j * m) * p:num`] THEN
  ASM_SIMP_TAC[DIVIDES_RMUL2_EQ] THEN
  ASM_SIMP_TAC[PRIME_DIVPROD_EQ] THEN
  REWRITE_TAC[divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num` SUBST1_TAC) THEN
  MATCH_ACCEPT_TAC(NUMBER_RULE
   `!p r:num. (1 + (p * r) * p == 1) (mod (p * p))`));;

let ABC_APP_WIEFERICH_LIFT = prove
 (`!a n p. prime p /\ ~(p divides a) /\
          (a EXP (p - 1) == 1) (mod (p EXP 2)) /\ (a EXP n == 1) (mod p)
          ==> (a EXP n == 1) (mod (p EXP 2))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `order p a divides n /\ order p a divides p - 1`
   STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM ORDER_DIVIDES] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FERMAT_LITTLE_PRIME THEN
    ASM_MESON_TAC[PRIME_COPRIME_EQ; COPRIME_SYM];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `j:num` o REWRITE_RULE[divides]) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `q:num` SUBST1_TAC o REWRITE_RULE[divides]) THEN
  SUBGOAL_THEN `~(p divides j)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `j divides p - 1` MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN MESON_TAC[DIVIDES_LMUL; DIVIDES_REFL];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP DIVIDES_LE) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
    UNDISCH_TAC `p - 1 = order p a * j` THEN
    ASM_CASES_TAC `j = 0` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM EXP_EXP] THEN
  SUBGOAL_THEN `(a EXP order p a == 1) (mod (p EXP 2))` MP_TAC THENL
   [MATCH_MP_TAC ABC_APP_SILVERMAN_CONG_LIFT THEN EXISTS_TAC `j:num` THEN
    ASM_REWRITE_TAC[ORDER_WORKS; EXP_EXP] THEN
    UNDISCH_TAC `p - 1 = order p a * j` THEN
    DISCH_THEN(fun th -> ASM_REWRITE_TAC[GSYM th]);
    DISCH_THEN(MP_TAC o SPEC `q:num` o MATCH_MP CONG_EXP) THEN
    REWRITE_TAC[EXP_ONE]]);;

(* ------------------------------------------------------------------------- *)
(* The lift as it is used: a prime that divides a^n - 1 exactly once is not  *)
(* a Wieferich prime to the base a.                                          *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_SILVERMAN_EXACT_PRIME = prove
 (`!a n p. prime p /\ p divides a EXP n - 1 /\
           ~(p EXP 2 divides a EXP n - 1)
           ==> ~((a EXP (p - 1) == 1) (mod (p EXP 2)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `1 < a EXP n` ASSUME_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `~(x - 1 = 0) ==> 1 < x`) THEN
    ASM_MESON_TAC[DIVIDES_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p divides a)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `p divides a EXP n - (a EXP n - 1)` MP_TAC THENL
     [MATCH_MP_TAC DIVIDES_SUB THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC DIVIDES_REXP THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `1 < a EXP 0` THEN REWRITE_TAC[EXP; LT_REFL];
      ASM_SIMP_TAC[ARITH_RULE `1 < x ==> x - (x - 1) = 1`; DIVIDES_ONE] THEN
      ASM_MESON_TAC[PRIME_1]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`a:num`; `n:num`; `p:num`] ABC_APP_WIEFERICH_LIFT) THEN
  ASM_REWRITE_TAC[CONG_1_DIVIDES_EQ] THEN
  UNDISCH_TAC `1 < a EXP n` THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The radical of a^n - 1 when the non-Wieferich primes are finitely many.   *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_SILVERMAN_LT_EXP = prove
 (`!a n. 2 <= a ==> n < a EXP n`,
  REPEAT STRIP_TAC THEN TRANS_TAC LTE_TRANS `2 EXP n` THEN
  ASM_SIMP_TAC[LT_POW2_REFL; EXP_MONO_LE_IMP]);;

let ABC_APP_SILVERMAN_RADICAL_BOUND = prove
 (`!a n. 2 <= a /\ ~(n = 0) /\
         FINITE {p | prime p /\ ~((a EXP (p - 1) == 1) (mod (p EXP 2)))}
         ==> abc_radical(a EXP n - 1) EXP 2 <=
             nproduct {p | prime p /\ ~((a EXP (p - 1) == 1) (mod (p EXP 2)))}
                      (\p. p) EXP 2 * (a EXP n - 1)`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `s = {p | prime p /\ ~((a EXP (p - 1) == 1) (mod (p EXP 2)))}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!p. p IN s <=> prime p /\ ~((a EXP (p - 1) == 1) (mod (p EXP 2)))`
   ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  ABBREV_TAC `P = nproduct s (\p:num. p)` THEN
  SUBGOAL_THEN `~(P = 0)` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[GSYM LT_NZ] THEN
    MATCH_MP_TAC NPRODUCT_POS_LT THEN ASM_MESON_TAC[PRIME_IMP_NZ; LT_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN `1 < a EXP n` ASSUME_TAC THENL
   [MP_TAC(SPECL [`a:num`; `n:num`] ABC_APP_SILVERMAN_LT_EXP) THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `N = a EXP n - 1` THEN
  SUBGOAL_THEN `~(N = 0)` ASSUME_TAC THENL
   [EXPAND_TAC "N" THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `abc_radical(N * P EXP 2) EXP 2 <= N * P EXP 2` ASSUME_TAC THENL
   [MATCH_MP_TAC ABC_APP_RADICAL_POWERFUL THEN
    ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0] THEN
    X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    ASM_CASES_TAC `q divides P` THENL
     [MATCH_MP_TAC DIVIDES_LMUL THEN ASM_SIMP_TAC[DIVIDES_EXP]; ALL_TAC] THEN
    MATCH_MP_TAC DIVIDES_RMUL THEN
    SUBGOAL_THEN `q divides N` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_DIVPROD; PRIME_DIVEXP]; ALL_TAC] THEN
    SUBGOAL_THEN `~((q:num) IN s)` MP_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(ISPECL [`s:num->bool`; `q:num`; `\p:num. p`]
        DIVIDES_NPRODUCT_ELEMENT) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`a:num`; `n:num`; `q:num`]
      ABC_APP_SILVERMAN_EXACT_PRIME) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  SUBGOAL_THEN `abc_radical N <= abc_radical(N * P EXP 2)` ASSUME_TAC THENL
   [MATCH_MP_TAC DIVIDES_LE_IMP THEN
    REWRITE_TAC[MESON[ABC_RADICAL_POS; LT_NZ] `!m. ~(abc_radical m = 0)`] THEN
    MATCH_MP_TAC ABC_APP_RADICAL_MONO THEN
    ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0] THEN
    MESON_TAC[DIVIDES_RMUL; DIVIDES_REFL];
    ALL_TAC] THEN
  TRANS_TAC LE_TRANS `abc_radical(N * P EXP 2) EXP 2` THEN
  ASM_SIMP_TAC[EXP_MONO_LE_IMP] THEN
  ASM_MESON_TAC[MULT_SYM]);;

(* ------------------------------------------------------------------------- *)
(* Real powers: from the abc inequality to a polynomial one.                 *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_SILVERMAN_RPOW_POW = prove
 (`!x k r s:real p q:num.
        &0 <= x /\ &0 <= k /\ &0 <= r /\ s * &q = &p /\ x <= k * r rpow s
        ==> x pow q <= k pow q * r pow p`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `(k * r rpow s) pow q` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[REAL_POW_MUL; GSYM RPOW_POW] THEN
    ASM_SIMP_TAC[RPOW_RPOW; REAL_LE_REFL]]);;

let ABC_APP_SILVERMAN_REAL_BOUND = prove
 (`!x r b c:real. &0 < x /\ &0 <= r /\ &0 <= b /\ &0 <= c /\
                  x <= c * r rpow (&1 + &1 / &2) /\ r pow 2 <= b * x
                  ==> x <= c pow 4 * b pow 3`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`x:real`; `c:real`; `r:real`; `&1 + &1 / &2`; `6`; `4`]
    ABC_APP_SILVERMAN_RPOW_POW) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(r:real) pow 6 <= (b * x) pow 3` ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `6 = 2 * 3`; GSYM REAL_POW_POW] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC[REAL_POW_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:real) * x pow 3 <= (c pow 4 * b pow 3) * x pow 3` MP_TAC
  THENL
   [REWRITE_TAC[REAL_RING `(x:real) * x pow 3 = x pow 4`;
                REAL_RING `((c:real) pow 4 * b pow 3) * x pow 3 =
                           c pow 4 * (b * x) pow 3`] THEN
    TRANS_TAC REAL_LE_TRANS `(c:real) pow 4 * (r:real) pow 6` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_POW_LE];
    ASM_SIMP_TAC[REAL_LE_RMUL_EQ; REAL_POW_LT]]);;

(* ------------------------------------------------------------------------- *)
(* The numbers n for which the sum of 1/q over the primes q that divide n is *)
(* at most 7/8 are at least one seventh of the numbers up to N: the sum of   *)
(* these sums over all n <= N is at most 3N/4.                               *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_SILVERMAN_DENSITY = prove
 (`!N. &N / &7
       <= &(CARD {n | 1 <= n /\ n <= N /\
                      sum {q | prime q /\ q divides n} (\q. inv(&q))
                      <= &7 / &8})`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `sum (1..N) (\n. sum {q | prime q /\ q divides n} (\q. inv(&q)))
    <= &3 / &4 * &N`
  ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS
     `sum (1..N)
          (\n. sum {q | q IN 2..N /\ prime q /\ q divides n}
                   (\q. inv(&q)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_EQ_IMP_LE THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN
      X_GEN_TAC `n:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_NUMSEG] THEN
      ASM_MESON_TAC[PRIME_GE_2; DIVIDES_LE; LE_TRANS;
                    ARITH_RULE `1 <= n ==> ~(n = 0)`];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\n q. prime q /\ q divides n`; `\(n:num) (q:num). inv(&q)`;
      `1..N`; `2..N`] SUM_SUM_RESTRICT) THEN
    REWRITE_TAC[FINITE_NUMSEG] THEN DISCH_THEN SUBST1_TAC THEN
    TRANS_TAC REAL_LE_TRANS `sum (2..N) (\q. &N * inv(&q pow 2))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC `q:num` THEN STRIP_TAC THEN
      SIMP_TAC[SUM_CONST; FINITE_RESTRICT; FINITE_NUMSEG] THEN
      REWRITE_TAC[REAL_POW_2; REAL_INV_MUL; REAL_MUL_ASSOC] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN
      REWRITE_TAC[REAL_LE_INV_EQ; REAL_POS; GSYM real_div] THEN
      TRANS_TAC REAL_LE_TRANS `&(CARD {n | n IN 1..N /\ q divides n})` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[REAL_OF_NUM_LE] THEN MATCH_MP_TAC CARD_SUBSET THEN
        SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG] THEN SET_TAC[];
        MATCH_MP_TAC CARD_MULTIPLES_LE THEN ASM_ARITH_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[SUM_LMUL] THEN GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
    ASM_CASES_TAC `2 <= N` THENL
     [ASM_SIMP_TAC[SUM_CLAUSES_LEFT] THEN
      MATCH_MP_TAC(REAL_ARITH
       `x = &1 / &4 /\ s <= inv(&2) ==> x + s <= &3 / &4`) THEN
      CONJ_TAC THENL
       [CONV_TAC REAL_RAT_REDUCE_CONV;
        MATCH_MP_TAC SUM_INV_SQUARE_TAIL THEN ARITH_TAC];
      ASM_SIMP_TAC[SUM_TRIV_NUMSEG; ARITH_RULE `~(2 <= N) ==> N < 2`] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM IN_NUMSEG; CONJ_ASSOC] THEN
  SIMP_TAC[CARD_EQ_SUM; FINITE_RESTRICT; FINITE_NUMSEG] THEN
  REWRITE_TAC[SUM_RESTRICT_SET] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum (1..N)
        (\n. &1 - &8 / &7 *
                  sum {q | prime q /\ q divides n} (\q. inv(&q)))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SUM_SUB_NUMSEG; SUM_CONST_NUMSEG; SUM_LMUL; ADD_SUB] THEN
    ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC `n:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH
     `&0 <= t
      ==> &1 - &8 / &7 * t <= (if t <= &7 / &8 then &1 else &0)`) THEN
    MATCH_MP_TAC SUM_POS_LE THEN REWRITE_TAC[REAL_LE_INV_EQ; REAL_POS]]);;

(* ------------------------------------------------------------------------- *)
(* The primes that divide m exactly once: with their product u, the square   *)
(* of the radical of m divides u m.                                          *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_SILVERMAN_RADICAL_EXACT = prove
 (`!m. ~(m = 0)
       ==> abc_radical m EXP 2 <=
           nproduct {p | prime p /\ p divides m /\ ~(p EXP 2 divides m)}
                    (\p. p) * m`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `s = {p | prime p /\ p divides m /\ ~(p EXP 2 divides m)}` THEN
  SUBGOAL_THEN
   `FINITE(s:num->bool) /\
    !p. p IN s <=> prime p /\ p divides m /\ ~(p EXP 2 divides m)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{p | prime p /\ p divides m}` THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_PRIME_DIVISORS THEN FIRST_ASSUM ACCEPT_TAC;
      SET_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC DIVIDES_LE_IMP THEN CONJ_TAC THENL
   [REWRITE_TAC[abc_radical] THEN
    MATCH_MP_TAC ABC_APP_NPRODUCT_PRIMES_EXP_DIVIDES THEN
    REWRITE_TAC[FINITE_ABC_PRIME_FACTORS; IN_ABC_PRIME_FACTORS] THEN
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `p EXP 2 divides m` THEN ASM_SIMP_TAC[DIVIDES_LMUL] THEN
    REWRITE_TAC[EXP_2] THEN MATCH_MP_TAC DIVIDES_MUL2 THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`s:num->bool`; `p:num`; `\p:num. p`]
      DIVIDES_NPRODUCT_ELEMENT) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC(TAUT `~p ==> p ==> q`) THEN
    ASM_REWRITE_TAC[MULT_EQ_0] THEN REWRITE_TAC[GSYM LT_NZ] THEN
    MATCH_MP_TAC NPRODUCT_POS_LT THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[PRIME_IMP_NZ; LT_NZ]]);;

(* ------------------------------------------------------------------------- *)
(* The order of a modulo a divisor p of a^n - 1: if it is not n, then p      *)
(* divides a^(n/q) - 1 for a prime q that divides n. So a product of         *)
(* distinct primes of this kind is at most a^k, where k is the sum of n/q    *)
(* over the primes q that divide n.                                          *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_SILVERMAN_ORDER_DIVISOR = prove
 (`!a n p. ~(a = 0) /\ ~(n = 0) /\ p divides a EXP n - 1 /\
           ~(order p a = n)
           ==> p divides nproduct {q | prime q /\ q divides n}
                                  (\q. a EXP (n DIV q) - 1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `order p a divides n` MP_TAC THENL
   [ASM_REWRITE_TAC[GSYM ORDER_DIVIDES; CONG_1_DIVIDES_EQ; EXP_EQ_0];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `j:num` o REWRITE_RULE[divides]) THEN
  ASM_CASES_TAC `j = 1` THENL [ASM_MESON_TAC[MULT_CLAUSES]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_FACTOR) THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_TAC `i:num` o REWRITE_RULE[divides]))) THEN
  SUBGOAL_THEN `q divides n /\ n DIV q = order p a * i` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `n = q * order p a * i` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[] THEN REWRITE_TAC[MULT_AC]; ALL_TAC] THEN
    ASM_SIMP_TAC[DIV_MULT; PRIME_IMP_NZ] THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `a EXP (n DIV q) - 1` THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONG_1_DIVIDES THEN
    REWRITE_TAC[ORDER_DIVIDES] THEN CONV_TAC NUMBER_RULE;
    MP_TAC(ISPECL
     [`{q | prime q /\ q divides n}`; `q:num`; `\q. a EXP (n DIV q) - 1`]
     DIVIDES_NPRODUCT_ELEMENT) THEN
    ASM_SIMP_TAC[FINITE_PRIME_DIVISORS; IN_ELIM_THM]]);;

let ABC_APP_SILVERMAN_PROPER_ORDERS = prove
 (`!a n. 2 <= a /\ ~(n = 0)
         ==> ?k. &k = &n * sum {q | prime q /\ q divides n} (\q. inv(&q)) /\
                 !s. FINITE s /\
                     (!p. p IN s
                          ==> prime p /\ p divides a EXP n - 1 /\
                              ~(order p a = n))
                     ==> nproduct s (\p. p) <= a EXP k`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `nsum {q | prime q /\ q divides n} (\q. n DIV q)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_SUM; FINITE_PRIME_DIVISORS; GSYM SUM_LMUL] THEN
    MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `i:num` SUBST1_TAC o
      REWRITE_RULE[divides]) THEN
    ASM_SIMP_TAC[DIV_MULT; PRIME_IMP_NZ; GSYM REAL_OF_NUM_MUL] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_IMP_NZ) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  X_GEN_TAC `s:num->bool` THEN STRIP_TAC THEN
  TRANS_TAC LE_TRANS
   `nproduct {q | prime q /\ q divides n} (\q. a EXP (n DIV q) - 1)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC DIVIDES_LE_IMP THEN CONJ_TAC THENL
     [MATCH_MP_TAC NPRODUCT_PRIMES_DIVIDES THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `p:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC ABC_APP_SILVERMAN_ORDER_DIVISOR THEN ASM_SIMP_TAC[] THEN
      UNDISCH_TAC `2 <= a` THEN ARITH_TAC;
      MATCH_MP_TAC(TAUT `~p ==> p ==> q`) THEN
      REWRITE_TAC[GSYM LT_NZ] THEN MATCH_MP_TAC NPRODUCT_POS_LT THEN
      ASM_SIMP_TAC[FINITE_PRIME_DIVISORS; IN_ELIM_THM] THEN
      X_GEN_TAC `q:num` THEN STRIP_TAC THEN
      MP_TAC(SPECL [`a:num`; `n DIV q`] ABC_APP_SILVERMAN_LT_EXP) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(ARITH_RULE `~(i = 0) ==> i < x ==> 0 < x - 1`) THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN `i:num` SUBST_ALL_TAC o
        REWRITE_RULE[divides]) THEN
      ASM_SIMP_TAC[DIV_MULT; PRIME_IMP_NZ] THEN
      ASM_MESON_TAC[MULT_CLAUSES]];
    ASM_SIMP_TAC[EXP_NSUM; FINITE_PRIME_DIVISORS] THEN
    MATCH_MP_TAC NPRODUCT_LE THEN
    ASM_SIMP_TAC[FINITE_PRIME_DIVISORS] THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* From abc: for every exponent j and all large n the product u of the       *)
(* primes that divide a^n - 1 exactly once has u^(j+1) > a^(j n).            *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_SILVERMAN_EXACT_PART = prove
 (`!a j. 2 <= a
         ==> ?N. !n. N <= n
                     ==> a EXP (j * n)
                         < nproduct {p | prime p /\ p divides a EXP n - 1 /\
                                         ~(p EXP 2 divides a EXP n - 1)}
                                    (\p. p) EXP (j + 1)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `inv(&(4 * j + 3))` ABC_APP_COPRIME) THEN
  REWRITE_TAC[REAL_LT_INV_EQ; REAL_OF_NUM_LT; ARITH_RULE `0 < 4 * j + 3`] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `C pow (4 * j + 3) * &a pow (4 * j + 4)` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `N + 1` THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(n = 0) /\ 1 < a EXP n` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`a:num`; `n:num`] ABC_APP_SILVERMAN_LT_EXP) THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `N + 1 <= n` THEN ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `m = a EXP n - 1` THEN
  ABBREV_TAC
   `u = nproduct {p | prime p /\ p divides m /\ ~(p EXP 2 divides m)}
                 (\p. p)` THEN
  REWRITE_TAC[GSYM NOT_LE] THEN DISCH_TAC THEN
  SUBGOAL_THEN `abc_radical(1 * m * a EXP n) EXP 2 <= a EXP 2 * u * a EXP n`
  ASSUME_TAC THENL
   [TRANS_TAC LE_TRANS `(abc_radical m * a) EXP 2` THEN CONJ_TAC THENL
     [MATCH_MP_TAC EXP_MONO_LE_IMP THEN REWRITE_TAC[MULT_CLAUSES] THEN
      TRANS_TAC LE_TRANS `abc_radical m * abc_radical(a EXP n)` THEN
      REWRITE_TAC[ABC_APP_RADICAL_MUL_LE] THEN
      ASM_SIMP_TAC[ABC_APP_RADICAL_POW; LE_MULT_LCANCEL] THEN DISJ2_TAC THEN
      MATCH_MP_TAC ABC_APP_RADICAL_LE THEN
      UNDISCH_TAC `2 <= a` THEN ARITH_TAC;
      REWRITE_TAC[MULT_EXP] THEN
      GEN_REWRITE_TAC LAND_CONV [MULT_SYM] THEN
      REWRITE_TAC[LE_MULT_LCANCEL] THEN DISJ2_TAC THEN
      TRANS_TAC LE_TRANS `u * m:num` THEN CONJ_TAC THENL
       [EXPAND_TAC "u" THEN MATCH_MP_TAC ABC_APP_SILVERMAN_RADICAL_EXACT THEN
        EXPAND_TAC "m" THEN UNDISCH_TAC `1 < a EXP n` THEN ARITH_TAC;
        REWRITE_TAC[LE_MULT_LCANCEL] THEN DISJ2_TAC THEN
        EXPAND_TAC "m" THEN ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `u EXP (2 * j + 2) <= a EXP (2 * j * n)` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `u EXP (2 * j + 2) = u EXP (j + 1) EXP 2 /\
      a EXP (2 * j * n) = a EXP (j * n) EXP 2`
     (CONJUNCTS_THEN SUBST1_TAC)
    THENL
     [REWRITE_TAC[EXP_EXP] THEN CONJ_TAC THEN AP_TERM_TAC THEN ARITH_TAC;
      MATCH_MP_TAC EXP_MONO_LE_IMP THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abc_radical(1 * m * a EXP n) EXP (4 * j + 4)
    <= a EXP ((4 * j + 4) + n * (4 * j + 2))`
  ASSUME_TAC THENL
   [TRANS_TAC LE_TRANS `(a EXP 2 * u * a EXP n) EXP (2 * j + 2)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[ARITH_RULE `4 * j + 4 = 2 * (2 * j + 2)`; GSYM EXP_EXP] THEN
      MATCH_MP_TAC EXP_MONO_LE_IMP THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[MULT_EXP; EXP_EXP] THEN
      TRANS_TAC LE_TRANS
       `a EXP (2 * (2 * j + 2)) * a EXP (2 * j * n) *
        a EXP (n * (2 * j + 2))` THEN
      CONJ_TAC THENL
       [ASM_REWRITE_TAC[LE_MULT_LCANCEL; LE_MULT_RCANCEL];
        REWRITE_TAC[GSYM EXP_ADD] THEN MATCH_MP_TAC EQ_IMP_LE THEN
        AP_TERM_TAC THEN ARITH_TAC]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`1`; `m:num`; `a EXP n`]) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[COPRIME_1] THEN EXPAND_TAC "m" THEN
    UNDISCH_TAC `1 < a EXP n` THEN ARITH_TAC;
    DISCH_TAC] THEN
  MP_TAC(SPECL
   [`&(a EXP n)`; `C:real`; `&(abc_radical(1 * m * a EXP n))`;
    `&1 + inv(&(4 * j + 3))`; `4 * j + 4`; `4 * j + 3`]
   ABC_APP_SILVERMAN_RPOW_POW) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[REAL_POS] THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      REWRITE_TAC[ARITH_RULE `4 * j + 4 = (4 * j + 3) + 1`] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
      MATCH_MP_TAC(REAL_FIELD
       `&0 < y ==> (&1 + inv y) * y = y + &1`) THEN
      REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_LT] THEN ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    DISCH_TAC] THEN
  SUBGOAL_THEN `&a pow n <= C pow (4 * j + 3) * &a pow (4 * j + 4)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_RCANCEL_IMP THEN
    EXISTS_TAC `&a pow (n * (4 * j + 2))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN REWRITE_TAC[REAL_OF_NUM_LT] THEN
      UNDISCH_TAC `2 <= a` THEN ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_MUL_ASSOC; GSYM REAL_POW_ADD] THEN
    TRANS_TAC REAL_LE_TRANS
     `C pow (4 * j + 3) *
      &(abc_radical(1 * m * a EXP n)) pow (4 * j + 4)` THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN
       `&a pow (n + n * (4 * j + 2)) = &(a EXP n) pow (4 * j + 3)`
      SUBST1_TAC THENL
       [REWRITE_TAC[GSYM REAL_OF_NUM_POW; REAL_POW_POW] THEN
        AP_TERM_TAC THEN ARITH_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LE]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`a:num`; `n:num`] ABC_APP_SILVERMAN_LT_EXP) THEN
  ASM_REWRITE_TAC[GSYM REAL_OF_NUM_LT; GSYM REAL_OF_NUM_POW] THEN
  UNDISCH_TAC `N + 1 <= n` THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_ADD] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Hence, for all large n with the sum of 1/q over the primes q that divide  *)
(* n at most 7/8, some prime divides a^n - 1 exactly once and a has the      *)
(* order n modulo it: the other primes have a product of at most a^(7n/8).   *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_SILVERMAN_PRIMITIVE = prove
 (`!a. 2 <= a
       ==> ?N. !n. N <= n /\
                   sum {q | prime q /\ q divides n} (\q. inv(&q)) <= &7 / &8
                   ==> ?p. prime p /\ order p a = n /\
                           p divides a EXP n - 1 /\
                           ~(p EXP 2 divides a EXP n - 1)`,
  X_GEN_TAC `a:num` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`a:num`; `7`] ABC_APP_SILVERMAN_EXACT_PART) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `N + 1` THEN
  X_GEN_TAC `n:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(n = 0) /\ 1 < a EXP n` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`a:num`; `n:num`] ABC_APP_SILVERMAN_LT_EXP) THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `N + 1 <= n` THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
  ANTS_TAC THENL [UNDISCH_TAC `N + 1 <= n` THEN ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `m = a EXP n - 1` THEN
  ABBREV_TAC `s = {p | prime p /\ p divides m /\ ~(p EXP 2 divides m)}` THEN
  GEN_REWRITE_TAC I [GSYM CONTRAPOS_THM] THEN
  REWRITE_TAC[NOT_EXISTS_THM; NOT_LT] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`a:num`; `n:num`] ABC_APP_SILVERMAN_PROPER_ORDERS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` (CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o SPEC `s:num->bool`))) THEN
  ANTS_TAC THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{p | prime p /\ p divides m}` THEN CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_PRIME_DIVISORS THEN EXPAND_TAC "m" THEN
        UNDISCH_TAC `1 < a EXP n` THEN ARITH_TAC;
        SET_TAC[]];
      ASM_MESON_TAC[]];
    DISCH_TAC] THEN
  TRANS_TAC LE_TRANS `a EXP k EXP 8` THEN
  ASM_SIMP_TAC[EXP_MONO_LE_IMP] THEN REWRITE_TAC[EXP_EXP; LE_EXP] THEN
  COND_CASES_TAC THENL [ASM_ARITH_TAC; DISJ2_TAC] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_MUL] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH
   `n * t <= n * &7 / &8 ==> (n * t) * &8 <= &7 * n`) THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_POS]);;

(* ------------------------------------------------------------------------- *)
(* The count by itself: if for every large n with the sum of 1/q over the    *)
(* primes q that divide n at most 7/8 some prime p <= b^n with the property  *)
(* P has f(p) = n, then at least c log x primes p <= x have the property P.  *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_SILVERMAN_COUNT = prove
 (`!P (f:num->num) b.
        2 <= b /\
        (?N. !n. N <= n /\
                 sum {q | prime q /\ q divides n} (\q. inv(&q)) <= &7 / &8
                 ==> ?p. prime p /\ P p /\ f p = n /\ p <= b EXP n)
        ==> ?c X. &0 < c /\
                  !x. X <= x
                      ==> c * log x
                          <= &(CARD {p | prime p /\ &p <= x /\ P p})`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `N:num`)) THEN
  SUBGOAL_THEN `&1 <= &b /\ &0 < &b /\ &0 < log(&b)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LE; REAL_OF_NUM_LT] THEN
    REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC LOG_POS_LT) THEN
    REWRITE_TAC[REAL_OF_NUM_LT] THEN UNDISCH_TAC `2 <= b` THEN ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`inv(&14 * log(&b))`; `&b pow (14 * N + 2)`] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[REAL_LT_INV_EQ] THEN MATCH_MP_TAC REAL_LT_MUL THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL
   [TRANS_TAC REAL_LTE_TRANS `&b pow (14 * N + 2)` THEN
    ASM_SIMP_TAC[REAL_POW_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `&(14 * N + 2) <= log x / log(&b)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
    MP_TAC(SPECL [`&b pow (14 * N + 2)`; `x:real`] LOG_MONO_LE_IMP) THEN
    ASM_SIMP_TAC[REAL_POW_LT; LOG_POW];
    ALL_TAC] THEN
  MP_TAC(SPEC `log x / log(&b)` FLOOR_POS) THEN ANTS_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `&(14 * N + 2)` THEN ASM_REWRITE_TAC[REAL_POS];
    DISCH_THEN(X_CHOOSE_TAC `M:num`)] THEN
  MP_TAC(SPEC `log x / log(&b)` FLOOR) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&b pow M <= x` ASSUME_TAC THENL
   [MP_TAC(SPECL [`&b pow M`; `x:real`] LOG_MONO_LE) THEN
    ASM_SIMP_TAC[REAL_POW_LT; LOG_POW] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[GSYM REAL_LE_RDIV_EQ];
    ALL_TAC] THEN
  ABBREV_TAC `t = {p | prime p /\ &p <= x /\ (P:num->bool) p}` THEN
  SUBGOAL_THEN `FINITE(t:num->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{d | 1 <= d /\ &d <= x}` THEN
    REWRITE_TAC[FINITE_NUM_RANGE_LE] THEN EXPAND_TAC "t" THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    MESON_TAC[PRIME_GE_2; ARITH_RULE `2 <= p ==> 1 <= p`];
    ALL_TAC] THEN
  MP_TAC(SPEC `M:num` ABC_APP_SILVERMAN_DENSITY) THEN
  ABBREV_TAC
   `g = {n | 1 <= n /\ n <= M /\
             sum {q | prime q /\ q divides n} (\q. inv(&q)) <= &7 / &8}` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `CARD(g:num->bool) <= CARD(t:num->bool) + N` MP_TAC THENL
   [TRANS_TAC LE_TRANS
     `CARD(IMAGE (f:num->num) t UNION {n | n < N})` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CARD_SUBSET THEN
      ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE; FINITE_NUMSEG_LT] THEN
      EXPAND_TAC "g" THEN
      REWRITE_TAC[SUBSET; IN_UNION; IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `n:num` THEN STRIP_TAC THEN
      ASM_CASES_TAC `n < N` THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
      ASM_REWRITE_TAC[GSYM NOT_LT] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "t" THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      TRANS_TAC REAL_LE_TRANS `&b pow M` THEN ASM_REWRITE_TAC[] THEN
      TRANS_TAC REAL_LE_TRANS `&b pow n` THEN
      ASM_SIMP_TAC[REAL_POW_MONO] THEN
      ASM_REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LE; GSYM NOT_LT];
      TRANS_TAC LE_TRANS
       `CARD(IMAGE (f:num->num) t) + CARD {n | n < N}` THEN
      ASM_SIMP_TAC[CARD_UNION_LE; FINITE_IMAGE; FINITE_NUMSEG_LT] THEN
      REWRITE_TAC[CARD_NUMSEG_LT; LE_ADD_RCANCEL] THEN
      MATCH_MP_TAC CARD_IMAGE_LE THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `inv(&14 * log(&b)) * log x = (log x / log(&b)) / &14`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < log(&b)` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN
  UNDISCH_TAC `&(14 * N + 2) <= log x / log(&b)` THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Silverman's theorem from abc: the count.                                  *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_NON_WIEFERICH_COUNT = prove
 (`!a. 2 <= a
       ==> ?c X. &0 < c /\
                 !x. X <= x
                     ==> c * log x
                         <= &(CARD {p | prime p /\ &p <= x /\
                                        ~((a EXP (p - 1) == 1)
                                          (mod (p EXP 2)))})`,
  X_GEN_TAC `a:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC ABC_APP_SILVERMAN_COUNT THEN
  MAP_EVERY EXISTS_TAC [`\p. order p a`; `a:num`] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(X_CHOOSE_TAC `N:num` o MATCH_MP ABC_APP_SILVERMAN_PRIMITIVE) THEN
  EXISTS_TAC `N + 1` THEN X_GEN_TAC `n:num` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `N + 1 <= n` THEN ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC ABC_APP_SILVERMAN_EXACT_PRIME THEN
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o MATCH_MP DIVIDES_LE) THEN
    MP_TAC(SPECL [`a:num`; `n:num`] ABC_APP_SILVERMAN_LT_EXP) THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `N + 1 <= n` THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* A count of at least c log x for all large x makes the set infinite: a     *)
(* finite set of such primes would bound c log x.                            *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_SILVERMAN_COUNT_INFINITE = prove
 (`!P. (?c X. &0 < c /\
              !x. X <= x
                  ==> c * log x <= &(CARD {p | prime p /\ &p <= x /\ P p}))
       ==> INFINITE {p | prime p /\ P p}`,
  GEN_TAC THEN REWRITE_TAC[INFINITE; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`c:real`; `X:real`] THEN STRIP_TAC THEN
  ABBREV_TAC `s = {p | prime p /\ (P:num->bool) p}` THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `max X (exp((&(CARD(s:num->bool)) + &1) / c))`) THEN
  REWRITE_TAC[REAL_ARITH `X <= max X y`; REAL_NOT_LE] THEN
  TRANS_TAC REAL_LET_TRANS `&(CARD(s:num->bool))` THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LE] THEN MATCH_MP_TAC CARD_SUBSET THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "s" THEN SET_TAC[];
    TRANS_TAC REAL_LTE_TRANS
     `c * log(exp((&(CARD(s:num->bool)) + &1) / c))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[LOG_EXP; REAL_DIV_LMUL; REAL_LT_IMP_NZ] THEN
      REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN
      REAL_ARITH_TAC]]);;

let ABC_APP_NON_WIEFERICH = prove
 (`!a. 2 <= a
       ==> INFINITE {p | prime p /\ ~((a EXP (p - 1) == 1) (mod (p EXP 2)))}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_APP_SILVERMAN_COUNT_INFINITE THEN
  ASM_SIMP_TAC[ABC_APP_NON_WIEFERICH_COUNT]);;

prioritize_real();;
prioritize_num();;
