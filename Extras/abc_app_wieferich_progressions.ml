(* ========================================================================= *)
(* Non-Wieferich primes in arithmetic progressions, from the abc conjecture: *)
(* for every base a >= 2 and every k >= 1 the primes p <= x with p = 1       *)
(* modulo k and a^(p-1) not congruent to 1 modulo p^2 are at least c log x.  *)
(*                                                                           *)
(*   ABC_APP_NON_WIEFERICH_PROGRESSION                                       *)
(*     |- !a k. 2 <= a /\ 1 <= k                                             *)
(*              ==> ?c X. &0 < c /\                                          *)
(*                        !x. X <= x                                         *)
(*                            ==> c * log x                                  *)
(*                                <= &(CARD {p | prime p /\ &p <= x /\       *)
(*                                               (p == 1) (mod k) /\         *)
(*                                               ~((a EXP (p - 1) == 1)      *)
(*                                                 (mod (p EXP 2)))})        *)
(*                                                                           *)
(* In words: a prime p with a^(p-1) = 1 (mod p^2) is called a Wieferich      *)
(* prime to the base a. For every a >= 2 and every k >= 1 there are c > 0    *)
(* and X such that for all x >= X at least c log x primes p <= x are         *)
(* congruent to 1 modulo k and are not Wieferich primes to the base a. For   *)
(* k = 1 this is Silverman's theorem, ABC_APP_NON_WIEFERICH_COUNT of         *)
(* Extras/abc_app_silverman.ml, whose lemmas the proof uses. The statement   *)
(* has no hypothesis: the abc conjecture is a theorem of this repository     *)
(* (ABC_RATIONAL_REDUCTION of ABC/abc_rational_deduction.ml), cited here     *)
(* through ABC_APP_SILVERMAN_EXACT_PART of Extras/abc_app_silverman.ml. The  *)
(* constants c and X are only said to exist (X comes from the constant of    *)
(* the abc theorem), and the count is c log x and no more. With              *)
(* ABC_APP_SILVERMAN_COUNT_INFINITE of the same file the count shows that    *)
(* these primes are infinitely many.                                         *)
(*                                                                           *)
(* The theorem with the bound c log x / log log x is in H. Graves and        *)
(* M. R. Murty, "The abc conjecture and non-Wieferich primes in arithmetic   *)
(* progressions", Journal of Number Theory 133 (2013), 1809-1813; later      *)
(* work has the count c log x (Y. Ding), which is the count of Silverman's   *)
(* theorem: J. H. Silverman, "Wieferich's criterion and the                  *)
(* abc-conjecture", Journal of Number Theory 30 (1988), 226-237.             *)
(*                                                                           *)
(* One step is stated for itself:                                            *)
(*                                                                           *)
(*   ABC_APP_WIEFERICH_ORDER_PRIME                                           *)
(*     |- !a k. 2 <= a /\ 1 <= k                                             *)
(*              ==> ?M. !m. M <= m /\                                        *)
(*                          sum {q | prime q /\ q divides m} (\q. inv(&q))   *)
(*                          <= &7 / &8                                       *)
(*                          ==> ?p. prime p /\ k divides order p a /\        *)
(*                                  order p (a EXP (k EXP 6)) = m /\         *)
(*                                  p divides a EXP (k EXP 6 * m) - 1 /\     *)
(*                                  ~(p EXP 2 divides                        *)
(*                                    a EXP (k EXP 6 * m) - 1)               *)
(*                                                                           *)
(* In words: write s(m) for the sum of 1/q over the primes q that divide m.  *)
(* For every large m with s(m) <= 7/8 some prime p divides a^(k^6 m) - 1     *)
(* exactly once (p^2 does not divide it), k divides the order of a modulo p, *)
(* and a^(k^6) has the order m modulo p.                                     *)
(*                                                                           *)
(* In the statements:                                                        *)
(*                                                                           *)
(* - a, k, m, M, p and q are natural numbers, & embeds them in the real      *)
(*   numbers, c, X and x are real numbers, and log is the natural logarithm. *)
(*   The subtraction of natural numbers is cut off at 0; for a >= 2 and      *)
(*   n >= 1 the term a EXP n - 1 is the number a^n - 1 >= 1.                 *)
(* - (p == 1) (mod k) is the congruence of natural numbers of HOL Light:     *)
(*   k divides p - 1 (for k = 1 it holds for every p).                       *)
(* - order p a (Library/pocklington.ml of HOL Light) is the order of a       *)
(*   modulo p: the number d with a^j = 1 (mod p) exactly for the multiples j *)
(*   of d. For a prime p that does not divide a it is the least d >= 1 with  *)
(*   p | a^d - 1, and it divides p - 1.                                      *)
(*                                                                           *)
(* The route. Let b = a^(k^6) and n = k^6 m, so that a^n = b^m.              *)
(* - From Extras/abc_app_silverman.ml. For all large n the product u of the  *)
(*   primes that divide a^n - 1 exactly once has u^16 > a^(15 n)             *)
(*   (ABC_APP_SILVERMAN_EXACT_PART with j = 15: the step from abc). A        *)
(*   product of distinct primes p that divide b^m - 1 such that the order of *)
(*   b modulo p is not m is at most b^i, where i = m s(m)                    *)
(*   (ABC_APP_SILVERMAN_PROPER_ORDERS for the base b).                       *)
(* - The divisor (ABC_APP_WIEFERICH_COFACTOR). If d divides k^6 m and k does *)
(*   not divide d, then d divides (k/q)^6 m for a prime q that divides k.    *)
(*   For let g = gcd(d,k), d = e g and k = l g with e and l coprime. Then l  *)
(*   is not 1, as k does not divide d; let q be a prime that divides l, and  *)
(*   l = q t. As e g divides (q t g)^6 m = q^6 g (g^5 t^6 m) and e is prime  *)
(*   to q, e divides g^5 t^6 m, and d = e g divides (t g)^6 m, where         *)
(*   t g = k/q.                                                              *)
(* - The orders that k does not divide (ABC_APP_WIEFERICH_ORDER_DIVISOR,     *)
(*   ABC_APP_WIEFERICH_ORDER_MULTIPLES). Let p divide a^n - 1, and let k not *)
(*   divide the order d of a modulo p. As d divides n, it divides            *)
(*   (k/q)^6 m for a prime q that divides k, so that p divides               *)
(*   a^((k/q)^6 m) - 1. Hence a product of distinct primes of this kind      *)
(*   divides the product of these numbers over the primes q that divide k,   *)
(*   and is at most a^l, where l is the sum of the (k/q)^6 m. And            *)
(*   16 l <= n: as q >= 2, 16 (k/q)^6 q^2 <= k^6, and the sum of 1/q^2 over  *)
(*   q >= 2 is at most 1 (SUM_INV_SQUARE_TAIL of Sieve/nt.ml of HOL Light).  *)
(* - A prime with both orders (ABC_APP_WIEFERICH_ORDER_PRIME). Let           *)
(*   s(m) <= 7/8, so that 8 i <= 7 m, and suppose that for every prime p     *)
(*   that divides a^n - 1 exactly once the order of b modulo p is not m or   *)
(*   k does not divide the order of a modulo p. Then                         *)
(*   u <= b^i a^l = a^(k^6 i + l), and 16 (k^6 i + l) <= 14 n + n, so that   *)
(*   u^16 <= a^(15 n), which the exact part excludes for large n.            *)
(* - The count (ABC_APP_NON_WIEFERICH_PROGRESSION), by                       *)
(*   ABC_APP_SILVERMAN_COUNT of Extras/abc_app_silverman.ml for the base b,  *)
(*   the function f(p) = the order of b modulo p, and the property "p = 1    *)
(*   modulo k, and p is not a Wieferich prime to the base a". The prime p of *)
(*   the last step has it: p does not divide a, so that the order of a       *)
(*   modulo p divides p - 1 (FERMAT_LITTLE_PRIME), and k divides that        *)
(*   order; p is not a Wieferich prime, as it divides a^n - 1 exactly once   *)
(*   (ABC_APP_SILVERMAN_EXACT_PRIME). And f(p) = m, and p <= a^n - 1 < b^m.  *)
(*   The m with s(m) <= 7/8 are at least one seventh of all numbers          *)
(*   (ABC_APP_SILVERMAN_DENSITY, which the count lemma cites).               *)
(*                                                                           *)
(* The file needs Extras/abc_app_silverman.ml (the theorems named above and  *)
(* ABC_APP_SILVERMAN_LT_EXP), which reads the proof of the abc conjecture.   *)
(* Of HOL Light it uses, through that file, Library/prime.ml                 *)
(* (GCD_COPRIME_EXISTS, COPRIME_DIVPROD, COPRIME_EXP, COPRIME_REXP,          *)
(* PRIME_FACTOR), Library/pocklington.ml (the order with ORDER_DIVIDES and   *)
(* ORDER_EQ_0; FERMAT_LITTLE_PRIME, CONG_1_DIVIDES_EQ), Library/products.ml  *)
(* (NPRODUCT_UNION, EXP_NSUM, NPRODUCT_LE), 100/bertrand.ml                  *)
(* (NPRODUCT_PRIMES_DIVIDES), Sieve/characters.ml                            *)
(* (DIVIDES_NPRODUCT_ELEMENT) and Sieve/nt.ml (SUM_INV_SQUARE_TAIL,          *)
(* FINITE_PRIME_DIVISORS).                                                   *)
(* Priority: num.                                                            *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/abc_app_silverman.ml";;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A divisor d of k^6 m that is not a multiple of k divides (k/q)^6 m for a  *)
(* prime q that divides k.                                                   *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_WIEFERICH_COFACTOR = prove
 (`!d k m. d divides k EXP 6 * m /\ ~(k divides d)
           ==> ?q. prime q /\ q divides k /\
                   d divides (k DIV q) EXP 6 * m`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`d:num`; `k:num`] GCD_COPRIME_EXISTS) THEN
  SPEC_TAC(`gcd(d,k)`,`g:num`) THEN GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` (X_CHOOSE_THEN `l:num`
   (CONJUNCTS_THEN2 SUBST1_TAC (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)))) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(l = 1)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(1 * g divides e * g)` THEN
    REWRITE_TAC[MULT_CLAUSES] THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_FACTOR) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `q:num` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `t:num` SUBST_ALL_TAC o REWRITE_RULE[divides])) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [CONV_TAC NUMBER_RULE; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM MULT_ASSOC; DIV_MULT; PRIME_IMP_NZ] THEN
  ASM_CASES_TAC `g = 0` THENL
   [ASM_REWRITE_TAC[MULT_CLAUSES] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[MULT_CLAUSES; DIVIDES_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `e divides g EXP 5 * t EXP 6 * m` MP_TAC THENL
   [MATCH_MP_TAC COPRIME_DIVPROD THEN EXISTS_TAC `q EXP 6` THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `e * g divides ((q * t) * g) EXP 6 * m` THEN
      SUBGOAL_THEN
       `((q * t) * g) EXP 6 * m = (q EXP 6 * g EXP 5 * t EXP 6 * m) * g`
      SUBST1_TAC THENL [CONV_TAC NUM_RING; ASM_SIMP_TAC[DIVIDES_RMUL2_EQ]];
      MATCH_MP_TAC COPRIME_EXP THEN
      UNDISCH_TAC `coprime(e,q * t)` THEN CONV_TAC NUMBER_RULE];
    SUBGOAL_THEN `(t * g) EXP 6 * m = (g EXP 5 * t EXP 6 * m) * g`
    SUBST1_TAC THENL [CONV_TAC NUM_RING; ASM_SIMP_TAC[DIVIDES_RMUL2_EQ]]]);;

(* ------------------------------------------------------------------------- *)
(* The order of a modulo a divisor p of a^(k^6 m) - 1: if k does not divide  *)
(* it, then p divides a^((k/q)^6 m) - 1 for a prime q that divides k. So a   *)
(* product of distinct primes of this kind is at most a^l, where l is the    *)
(* sum of the (k/q)^6 m over the primes q that divide k, and 16 l is at most *)
(* k^6 m.                                                                    *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_WIEFERICH_ORDER_DIVISOR = prove
 (`!a k m p. ~(a = 0) /\ ~(k = 0) /\
             p divides a EXP (k EXP 6 * m) - 1 /\ ~(k divides order p a)
             ==> p divides nproduct {q | prime q /\ q divides k}
                                    (\q. a EXP ((k DIV q) EXP 6 * m) - 1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`order p a`; `k:num`; `m:num`]
    ABC_APP_WIEFERICH_COFACTOR) THEN
  ASM_REWRITE_TAC[GSYM ORDER_DIVIDES; CONG_1_DIVIDES_EQ; EXP_EQ_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC DIVIDES_TRANS THEN
  EXISTS_TAC `a EXP ((k DIV q) EXP 6 * m) - 1` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`{q | prime q /\ q divides k}`; `q:num`;
    `\q. a EXP ((k DIV q) EXP 6 * m) - 1`]
   DIVIDES_NPRODUCT_ELEMENT) THEN
  ASM_SIMP_TAC[FINITE_PRIME_DIVISORS; IN_ELIM_THM]);;

let ABC_APP_WIEFERICH_ORDER_MULTIPLES = prove
 (`!a k m. 2 <= a /\ ~(k = 0) /\ ~(m = 0)
           ==> ?l. 16 * l <= k EXP 6 * m /\
                   !s. FINITE s /\
                       (!p. p IN s
                            ==> prime p /\
                                p divides a EXP (k EXP 6 * m) - 1 /\
                                ~(k divides order p a))
                       ==> nproduct s (\p. p) <= a EXP l`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `nsum {q | prime q /\ q divides k} (\q. (k DIV q) EXP 6 * m)` THEN
  SUBGOAL_THEN
   `!q. prime q /\ q divides k
        ==> ~(k DIV q = 0) /\
            ((k DIV q) EXP 6 * m) * 16 * q EXP 2 <= k EXP 6 * m`
  ASSUME_TAC THENL
   [X_GEN_TAC `q:num` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `i:num` SUBST_ALL_TAC o REWRITE_RULE[divides])) THEN
    ASM_SIMP_TAC[DIV_MULT; PRIME_IMP_NZ] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[MULT_CLAUSES]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(i EXP 6 * m) * 16 * q EXP 2 = 2 EXP 4 * (i EXP 6 * m) * q EXP 2 /\
      (q * i) EXP 6 * m = q EXP 4 * (i EXP 6 * m) * q EXP 2`
     (CONJUNCTS_THEN SUBST1_TAC)
    THENL [CONV_TAC NUM_RING; ALL_TAC] THEN
    REWRITE_TAC[LE_MULT_RCANCEL] THEN DISJ1_TAC THEN
    MATCH_MP_TAC EXP_MONO_LE_IMP THEN ASM_SIMP_TAC[PRIME_GE_2];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `&(nsum {q | prime q /\ q divides k} (\q. (k DIV q) EXP 6 * m))
      <= &(k EXP 6 * m) / &16`
    MP_TAC THENL
     [ALL_TAC;
      REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_MUL] THEN
      REAL_ARITH_TAC] THEN
    ASM_SIMP_TAC[REAL_OF_NUM_SUM; FINITE_PRIME_DIVISORS] THEN
    TRANS_TAC REAL_LE_TRANS
     `sum (2..k) (\q. &(k EXP 6 * m) / (&16 * &q pow 2))` THEN
    CONJ_TAC THENL
     [TRANS_TAC REAL_LE_TRANS
       `sum {q | prime q /\ q divides k}
            (\q. &(k EXP 6 * m) / (&16 * &q pow 2))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC SUM_LE THEN
        ASM_SIMP_TAC[FINITE_PRIME_DIVISORS; IN_ELIM_THM] THEN
        X_GEN_TAC `q:num` THEN DISCH_TAC THEN
        SUBGOAL_THEN `&0 < &16 * &q pow 2` ASSUME_TAC THENL
         [REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_MUL; REAL_OF_NUM_LT] THEN
          ASM_SIMP_TAC[LT_NZ; MULT_EQ_0; EXP_EQ_0; PRIME_IMP_NZ; ARITH];
          ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
          REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_MUL; REAL_OF_NUM_LE] THEN
          ASM_SIMP_TAC[]];
        MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
        REWRITE_TAC[FINITE_NUMSEG; SUBSET; IN_ELIM_THM; IN_NUMSEG] THEN
        SIMP_TAC[REAL_LE_DIV; REAL_LE_MUL; REAL_POW_LE; REAL_POS] THEN
        ASM_MESON_TAC[PRIME_GE_2; DIVIDES_LE]];
      REWRITE_TAC[real_div; REAL_INV_MUL; SUM_LMUL] THEN
      GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [GSYM REAL_MUL_RID] THEN
      REPEAT(MATCH_MP_TAC REAL_LE_LMUL THEN
             REWRITE_TAC[REAL_POS; REAL_LE_INV_EQ]) THEN
      MP_TAC(SPECL [`1`; `k:num`] SUM_INV_SQUARE_TAIL) THEN
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[REAL_INV_1]];
    ALL_TAC] THEN
  X_GEN_TAC `s:num->bool` THEN STRIP_TAC THEN
  TRANS_TAC LE_TRANS
   `nproduct {q | prime q /\ q divides k}
             (\q. a EXP ((k DIV q) EXP 6 * m) - 1)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC DIVIDES_LE_IMP THEN CONJ_TAC THENL
     [MATCH_MP_TAC NPRODUCT_PRIMES_DIVIDES THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `p:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC ABC_APP_WIEFERICH_ORDER_DIVISOR THEN ASM_SIMP_TAC[] THEN
      UNDISCH_TAC `2 <= a` THEN ARITH_TAC;
      MATCH_MP_TAC(TAUT `~p ==> p ==> q`) THEN
      REWRITE_TAC[GSYM LT_NZ] THEN MATCH_MP_TAC NPRODUCT_POS_LT THEN
      ASM_SIMP_TAC[FINITE_PRIME_DIVISORS; IN_ELIM_THM] THEN
      X_GEN_TAC `q:num` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`a:num`; `(k DIV q) EXP 6 * m`]
        ABC_APP_SILVERMAN_LT_EXP) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(ARITH_RULE `~(i = 0) ==> i < x ==> 0 < x - 1`) THEN
      ASM_SIMP_TAC[MULT_EQ_0; EXP_EQ_0]];
    ASM_SIMP_TAC[EXP_NSUM; FINITE_PRIME_DIVISORS] THEN
    MATCH_MP_TAC NPRODUCT_LE THEN
    ASM_SIMP_TAC[FINITE_PRIME_DIVISORS] THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* From abc: for all large m with the sum of 1/q over the primes q that      *)
(* divide m at most 7/8, some prime p divides a^(k^6 m) - 1 exactly once,    *)
(* with the order of a modulo p a multiple of k and the order of a^(k^6)     *)
(* modulo p equal to m: the other primes have a product of at most           *)
(* a^(15 k^6 m / 16).                                                        *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_WIEFERICH_ORDER_PRIME = prove
 (`!a k. 2 <= a /\ 1 <= k
         ==> ?M. !m. M <= m /\
                     sum {q | prime q /\ q divides m} (\q. inv(&q)) <= &7 / &8
                     ==> ?p. prime p /\ k divides order p a /\
                             order p (a EXP (k EXP 6)) = m /\
                             p divides a EXP (k EXP 6 * m) - 1 /\
                             ~(p EXP 2 divides a EXP (k EXP 6 * m) - 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:num`; `15`] ABC_APP_SILVERMAN_EXACT_PART) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `N + 1` THEN
  X_GEN_TAC `m:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(k = 0) /\ ~(m = 0)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `1 <= k` THEN UNDISCH_TAC `N + 1 <= m` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `2 <= a EXP (k EXP 6)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`a:num`; `k EXP 6`] ABC_APP_SILVERMAN_LT_EXP) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(ARITH_RULE `~(i = 0) ==> i < x ==> 2 <= x`) THEN
    ASM_REWRITE_TAC[EXP_EQ_0];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k EXP 6 * m`) THEN ANTS_TAC THENL
   [TRANS_TAC LE_TRANS `1 * m` THEN CONJ_TAC THENL
     [UNDISCH_TAC `N + 1 <= m` THEN ARITH_TAC;
      REWRITE_TAC[LE_MULT_RCANCEL] THEN DISJ1_TAC THEN
      ASM_REWRITE_TAC[ARITH_RULE `1 <= x <=> ~(x = 0)`; EXP_EQ_0]];
    ALL_TAC] THEN
  ABBREV_TAC `n = k EXP 6 * m` THEN
  ABBREV_TAC
   `s = {p | prime p /\ p divides a EXP n - 1 /\
             ~(p EXP 2 divides a EXP n - 1)}` THEN
  GEN_REWRITE_TAC I [GSYM CONTRAPOS_THM] THEN
  REWRITE_TAC[NOT_EXISTS_THM; NOT_LT] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `FINITE(s:num->bool) /\
    !p. p IN s ==> prime p /\ p divides a EXP n - 1 /\
                   ~(p EXP 2 divides a EXP n - 1)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN SIMP_TAC[IN_ELIM_THM] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{p | prime p /\ p divides a EXP n - 1}` THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_PRIME_DIVISORS THEN
      MP_TAC(SPECL [`a:num`; `n:num`] ABC_APP_SILVERMAN_LT_EXP) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(ARITH_RULE `~(i = 0) ==> i < x ==> ~(x - 1 = 0)`) THEN
      EXPAND_TAC "n" THEN ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0];
      SET_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`a EXP (k EXP 6)`; `m:num`]
    ABC_APP_SILVERMAN_PROPER_ORDERS) THEN
  ASM_REWRITE_TAC[EXP_EXP] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` (CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o SPEC `{p | p IN s /\ ~(order p (a EXP (k EXP 6)) = m)}`))) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    DISCH_TAC] THEN
  MP_TAC(SPECL [`a:num`; `k:num`; `m:num`]
    ABC_APP_WIEFERICH_ORDER_MULTIPLES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:num` (CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o SPEC `{p | p IN s /\ order p (a EXP (k EXP 6)) = m}`))) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `nproduct s (\p. p) =
    nproduct {p | p IN s /\ ~(order p (a EXP (k EXP 6)) = m)} (\p. p) *
    nproduct {p | p IN s /\ order p (a EXP (k EXP 6)) = m} (\p. p)`
  SUBST1_TAC THENL
   [W(MP_TAC o PART_MATCH (rand o rand) NPRODUCT_UNION o rand o snd) THEN
    ASM_SIMP_TAC[FINITE_RESTRICT] THEN
    ANTS_TAC THENL [SET_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN SET_TAC[];
    ALL_TAC] THEN
  TRANS_TAC LE_TRANS `(a EXP (k EXP 6) EXP i * a EXP l) EXP 16` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC EXP_MONO_LE_IMP THEN MATCH_MP_TAC LE_MULT2 THEN
    ASM_REWRITE_TAC[EXP_EXP];
    ALL_TAC] THEN
  REWRITE_TAC[EXP_EXP; GSYM EXP_ADD; LE_EXP] THEN
  COND_CASES_TAC THENL [ASM_ARITH_TAC; DISJ2_TAC] THEN
  SUBGOAL_THEN `k EXP 6 * 8 * i <= k EXP 6 * 7 * m` MP_TAC THENL
   [REWRITE_TAC[LE_MULT_LCANCEL] THEN DISJ2_TAC THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_MUL] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH
     `n * t <= n * &7 / &8 ==> &8 * n * t <= &7 * n`) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_POS];
    UNDISCH_TAC `16 * l <= n` THEN EXPAND_TAC "n" THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The count of the primes p = 1 modulo k that are not Wieferich primes to   *)
(* the base a: the prime of the last lemma is such a prime, at most          *)
(* (a^(k^6))^m, and different m give different primes.                       *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_NON_WIEFERICH_PROGRESSION = prove
 (`!a k. 2 <= a /\ 1 <= k
         ==> ?c X. &0 < c /\
                   !x. X <= x
                       ==> c * log x
                           <= &(CARD {p | prime p /\ &p <= x /\
                                          (p == 1) (mod k) /\
                                          ~((a EXP (p - 1) == 1)
                                            (mod (p EXP 2)))})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC ABC_APP_SILVERMAN_COUNT THEN
  MAP_EVERY EXISTS_TAC
   [`\p. order p (a EXP (k EXP 6))`; `a EXP (k EXP 6)`] THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`a:num`; `k EXP 6`] ABC_APP_SILVERMAN_LT_EXP) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(ARITH_RULE `~(i = 0) ==> i < x ==> 2 <= x`) THEN
    REWRITE_TAC[EXP_EQ_0] THEN UNDISCH_TAC `1 <= k` THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`a:num`; `k:num`] ABC_APP_WIEFERICH_ORDER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `M:num`) THEN EXISTS_TAC `M + 1` THEN
  X_GEN_TAC `m:num` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m:num`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `M + 1 <= m` THEN ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(k = 0) /\ ~(m = 0)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `1 <= k` THEN UNDISCH_TAC `M + 1 <= m` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(p,a)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`p:num`; `a EXP (k EXP 6)`] ORDER_EQ_0) THEN
    ASM_REWRITE_TAC[COPRIME_REXP; EXP_EQ_0];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[CONG_1_DIVIDES_EQ] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
    MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `order p a` THEN
    ASM_REWRITE_TAC[GSYM ORDER_DIVIDES] THEN
    MATCH_MP_TAC FERMAT_LITTLE_PRIME THEN
    ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ABC_APP_SILVERMAN_EXACT_PRIME THEN
    EXISTS_TAC `k EXP 6 * m` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[EXP_EXP] THEN
    UNDISCH_TAC `~(p EXP 2 divides a EXP (k EXP 6 * m) - 1)` THEN
    UNDISCH_TAC `p divides a EXP (k EXP 6 * m) - 1` THEN
    ASM_CASES_TAC `a EXP (k EXP 6 * m) - 1 = 0` THEN
    ASM_REWRITE_TAC[DIVIDES_0] THEN
    DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_REWRITE_TAC[] THEN
    ARITH_TAC]);;

prioritize_real();;
prioritize_num();;
