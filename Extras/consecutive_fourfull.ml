(* ========================================================================= *)
(* No two consecutive numbers are both 4-full. A number is 4-full when every *)
(* prime that divides it divides it at least four times.                     *)
(*                                                                           *)
(*   CONSECUTIVE_FOURFULL                                                    *)
(*     |- !n. 1 <= n /\ (!p. prime p /\ p divides n ==> p EXP 4 divides n)   *)
(*            ==> ?p. prime p /\ p divides n + 1 /\                          *)
(*                    ~(p EXP 4 divides n + 1)                               *)
(*   CONSECUTIVE_FOURFULL_BEAL                                               *)
(*     |- !n. ~(beal_full 4 n /\ beal_full 4 (n + 1))                        *)
(*                                                                           *)
(* The first statement needs no definition of this repository: if n >= 1 is  *)
(* 4-full then some prime divides n + 1 and its fourth power does not. The   *)
(* second has beal_full of Beal/beal_primitive_sum.ml, for which 1 is 4-full *)
(* and 0 is not; by divisibility alone 0 and 1 would be a pair, hence        *)
(* 1 <= n in the first. FOURFULL_DIVIDES joins the two.                      *)
(*                                                                           *)
(* This is the case of two consecutive numbers, v = 1, of the question       *)
(* whether a sum u + v = t of three pairwise coprime 4-full numbers exists.  *)
(* (For 3-full numbers A. Nitaj found infinitely many such sums: "On a       *)
(* conjecture of Erdos on 3-powerful numbers", Bulletin of the London        *)
(* Mathematical Society 27, 1995.) The general question is NOT settled       *)
(* here. The first conjunct of BEAL_CYCLIC_RATIONAL_BOUNDS                   *)
(* (Beal/beal_cyclic_rational.ml) puts the three terms of such a sum below   *)
(* 2^74, but what it leaves is a search over the pairs u, t of 4-full        *)
(* numbers below 2^74, about 4 * 10^12 of them with u < t/2. With v = 1 the  *)
(* search is over single numbers: the 43,057 odd 4-full numbers below 2^63   *)
(* that are 1 or 15 modulo 16.                                               *)
(*                                                                           *)
(* One bound is taken from the proof of Beal's conjecture:                   *)
(*                                                                           *)
(*   FOURFULL_BOUND                                                          *)
(*     |- !n. beal_full 4 n /\ beal_full 4 (n + 1) ==> n + 1 < 2 EXP 63      *)
(*                                                                           *)
(* It is carried by BEAL_CYCLIC_FIBER_ON_PRIM_SUM, a lemma of                *)
(* Beal/beal_cyclic_rational.ml: the inequality of the heights for one       *)
(* primitive sum on a fibre cover, here on the cover of degree 4 for the     *)
(* primitive sum n + 1, n, 1. The main theorem of that file is not cited:    *)
(* the first conjunct of BEAL_CYCLIC_RATIONAL_BOUNDS is the same lemma with  *)
(* log(sqrt u + sqrt v) estimated for all u, v at once, and it gives         *)
(* n + 1 < 2^74 (which would do as well, with a longer search). Nothing else *)
(* is taken from the heights, and none of the finite searches of the proof   *)
(* of Beal's conjecture is loaded. The rest is elementary: residues modulo   *)
(* 16, the shape of a 4-full number, and a search in which 43,057 numbers    *)
(* are shown not to be 4-full, each by a certificate that is found outside   *)
(* the logic and checked inside.                                             *)
(*                                                                           *)
(* The route.                                                                *)
(* - The bound (FOURFULL_BOUND). For t = n + 1, u = n and v = 1 the          *)
(*   inequality reads                                                        *)
(*       .54638 log(n + 1) <= log(sqrt n + 1) + 2.020.                       *)
(*   Let n + 1 >= 2^63 and L = log(n + 1), so L >= 63 log 2 > 43.66. Then    *)
(*   sqrt n >= 1000, so log(sqrt n + 1) <= (log n)/2 + 1/1000                *)
(*   (FOURFULL_LOG_STEP), which is at most L/2 + 1/1000. Hence               *)
(*   .04638 L <= 2.021, that is L <= 43.58: false, by .004 in the            *)
(*   inequality. (The inequality holds up to 2^62.8: 63 is the least         *)
(*   exponent that it gives.)                                                *)
(* - The odd member. Of n and n + 1 one is odd, say m, and the other is      *)
(*   m + 1 or m - 1. An even 4-full number is divisible by 16                *)
(*   (FOURFULL_EVEN), so m is 15 modulo 16 if m + 1 is 4-full                *)
(*   (FOURFULL_SUC_MOD16) and 1 modulo 16 if m - 1 is (FOURFULL_PRE_MOD16).  *)
(* - The shape. A k-full number is a^k b1^(k+1) ... b(k-1)^(2k-1) with       *)
(*   b1, ..., b(k-1) squarefree and pairwise coprime                         *)
(*   (FOURFULL_SHAPE_GENERAL: a prime power p^e with e >= k is such a        *)
(*   number, with one b equal to p or none, and a product of two coprime     *)
(*   such numbers is one). So an odd 4-full m is a^4 b^5 c^6 d^7 with        *)
(*   a, b, c, d odd and b, c, d squarefree and pairwise coprime              *)
(*   (FOURFULL_SHAPE). As a^4 is 1 modulo 16 for a odd                       *)
(*   (FOURFULL_FOURTH_MOD16), m has the residue of its kernel                *)
(*   h = b^5 c^6 d^7. Hence (FOURFULL_KERNEL): for a kernel of residue 15    *)
(*   only the numbers a^4 h + 1 have to be shown not 4-full, for a kernel of *)
(*   residue 1 only the numbers a^4 h - 1, and for the other kernels         *)
(*   nothing.                                                                *)
(* - The certificates (fourfull_cert). A number N is not 4-full if some      *)
(*   prime p divides it once, twice or three times:                          *)
(*   N = p^(e+1) q + p^e r with 1 <= e <= 3 and 0 < r < p                    *)
(*   (FOURFULL_WITNESS; one division with remainder). The least such p       *)
(*   below 1000 is taken. If there is none, the primes below 1000 that       *)
(*   divide N are taken out, each with its full power: N = p^e M with p      *)
(*   not dividing M, and N is 4-full only if M is (FOURFULL_STRIP). What     *)
(*   remains is a number M > 1 below P^8 for one of the bounds P = 7, 13,    *)
(*   23, 41, 73, 97, 128, 167, and no prime below P divides M                *)
(*   (FOURFULL_TRIAL, a division with remainder for each). If M were         *)
(*   4-full it would be q^j for a prime q and 4 <= j <= 7, since two         *)
(*   primes from P on, each at least four times, make P^8                    *)
(*   (FOURFULL_PRIME_POWER); and M is no fourth, fifth, sixth or seventh     *)
(*   power, since it lies strictly between two consecutive ones              *)
(*   (FOURFULL_ROUGH, with CATALAN_CONJ_BETWEEN and CATALAN_CONJ_ROOT_TAC    *)
(*   of Extras/catalan_conjecture.ml).                                       *)
(* - The search (FOURFULL_CANDIDATES, fourfull_search). Four chains over the *)
(*   odd numbers, one inside the other (FOURFULL_CHAIN): over d while        *)
(*   d^7 < 2^63, over c while c^6 d^7 < 2^63, over b while                   *)
(*   b^5 c^6 d^7 < 2^63, and for a kernel of residue 15 or 1 over a while    *)
(*   a^4 b^5 c^6 d^7 < 2^63 (fourfull_family). A chain ends at the first     *)
(*   number whose product is 2^63 or more. A number d, c or b that is not    *)
(*   squarefree, or not coprime to one that was chosen before it, is         *)
(*   dismissed with all that is below it. The counts: 256 numbers d, of      *)
(*   which 47 are dismissed; 1,734 pairs c, d, of which 394 are dismissed;   *)
(*   11,217 triples b, c, d, of which 2,931 are dismissed. This leaves 8,286 *)
(*   kernels: 984 of residue 15, 1,132 of residue 1 and 6,170 others. The    *)
(*   2,116 families have 43,057 members; the largest, of the kernel 1, has   *)
(*   27,554. The certificates: one for the number 0 (the neighbour of        *)
(*   m = 1, not 4-full by the definition), 39,342 by a prime that divides    *)
(*   once, twice or three times (the largest of them is 991), and 3,714 by   *)
(*   the other way, with 3,746 prime powers taken out, 110,590 divisions     *)
(*   with remainder and 14,856 roots.                                        *)
(* - The theorem. n + 1 < 2^63 by the bound. If n is odd, m = n is odd and   *)
(*   4-full, and m + 1 is not 4-full; if n is even, m = n + 1 is, and        *)
(*   m - 1 = n is not 4-full (FOURFULL_SEARCH).                              *)
(* Nothing of the search stands in the file: the kernels, the primes, the    *)
(* quotients and the roots are computed when the file is loaded, and a wrong *)
(* value would make a step of the check fail.                                *)
(*                                                                           *)
(* Lemmas (those marked k are stated for k-full numbers):                    *)
(*   FOURFULL_DIVIDES (k)        full numbers by divisibility                *)
(*   FOURFULL_IMP_DIVIDES (k)    p^k divides a k-full multiple of p          *)
(*   FOURFULL_COPRIME_MUL (k)    a product of two coprime numbers            *)
(*   FOURFULL_LOG_STEP           log(x + 1) <= log x + 1/x for x > 0         *)
(*   FOURFULL_EVEN               an even 4-full number is divisible by 16    *)
(*   FOURFULL_SUC_MOD16, FOURFULL_PRE_MOD16   the residue of the odd member  *)
(*   FOURFULL_FOURTH_MOD16       a^4 h has the residue of h, for a odd       *)
(*   FOURFULL_KERNEL             what a kernel needs, by its residue         *)
(*   FOURFULL_SHAPE_GENERAL (k), FOURFULL_SHAPE   the shape                  *)
(*   FOURFULL_TRIAL              a division with remainder                   *)
(*   FOURFULL_WITNESS (k)        a prime that divides too few times          *)
(*   FOURFULL_STRIP (k)          a prime power taken out                     *)
(*   FOURFULL_PRIME_POWER (k), FOURFULL_ROUGH (k)   no small prime factors   *)
(*   FOURFULL_CHAIN              the start, the step and the end of a chain  *)
(*   FOURFULL_NOT_SQUAREFREE     a number with a square factor               *)
(*   FOURFULL_ODD_MULT_LT        from the product to its part                *)
(*   FOURFULL_CANDIDATES         the result of the search                    *)
(*   FOURFULL_SEARCH             the neighbours of an odd 4-full number      *)
(* and the functions fourfull_cert, fourfull_family and fourfull_search with *)
(* the tactic FOURFULL_SEARCH_TAC.                                           *)
(*                                                                           *)
(* Needs: Beal/beal_primitive_sum.ml (beal_primitive_sum, beal_full),        *)
(* Beal/beal_cyclic_rational.ml (BEAL_CYCLIC_FIBER_ON_PRIM_SUM,              *)
(* BEAL_CYCLIC_RATIONAL_BITLOG, BEAL_CYCLIC_RATIONAL_LOG2_GT; and with it    *)
(* BEAL_CYCLIC_FIBER_VALID_FOUR, BEAL_CYCLIC_FIBER_D_FOUR,                   *)
(* BEAL_CYCLIC_FIBER_EXPENSE_FOUR), Extras/catalan_conjecture.ml             *)
(* (CATALAN_CONJ_BETWEEN, CATALAN_CONJ_ROOT_TAC), Library/prime.ml (index,   *)
(* PRIMEPOW_DIVIDES_INDEX, INDEX_UNIQUE, INDUCT_COPRIME_STRONG,              *)
(* PRIME_POWER_EXISTS, COPRIME_CONV and the facts on primes and coprime      *)
(* numbers), Library/pocklington.ml (squarefree, SQUAREFREE_MUL,             *)
(* PRIME_CONV), Library/products.ml (NPRODUCT_MUL, NPRODUCT_DELTA and the    *)
(* products over 1..n), Multivariate/transcendentals.ml (the logarithm and   *)
(* the real powers).                                                         *)
(* Priority: num (the real quantities of the bound are forced by log and     *)
(* sqrt).                                                                    *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/products.ml";;
needs "Beal/beal_primitive_sum.ml";;
needs "Beal/beal_cyclic_rational.ml";;
needs "Extras/catalan_conjecture.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Full numbers by divisibility.                                             *)
(*                                                                           *)
(* FOURFULL_DIVIDES: for k > 0 a number is k-full if and only if it is not 0 *)
(* and p^k divides it for every prime p that divides it (index p 0 = 0, so 0 *)
(* is not k-full; and p^k divides n if and only if k <= index p n, for       *)
(* n > 0). FOURFULL_IMP_DIVIDES is one direction of it, for every k.         *)
(* FOURFULL_COPRIME_MUL: the index of a prime in m n is the sum of its       *)
(* indices in m and in n, and one of the two is 0 when m and n are coprime.  *)
(* (If m or n is 0 the other is 1.)                                          *)
(* ------------------------------------------------------------------------- *)

let FOURFULL_DIVIDES = prove
 (`!k n. ~(k = 0)
         ==> (beal_full k n <=>
              ~(n = 0) /\
              !p. prime p /\ p divides n ==> p EXP k divides n)`,
  SMT_TAC[beal_full; INDEX_0; DIVIDES_0; PRIME_2; PRIMEPOW_DIVIDES_INDEX;
          PRIME_1]);;

let FOURFULL_IMP_DIVIDES = prove
 (`!k n p. beal_full k n /\ prime p /\ p divides n ==> p EXP k divides n`,
  REWRITE_TAC[beal_full; PRIMEPOW_DIVIDES_INDEX] THEN MESON_TAC[]);;

let FOURFULL_COPRIME_MUL = prove
 (`!k m n. coprime(m,n)
           ==> (beal_full k (m * n) <=> beal_full k m /\ beal_full k n)`,
  REPEAT GEN_TAC THEN MAP_EVERY ASM_CASES_TAC [`m = 0`; `n = 0`] THEN
  ASM_SIMP_TAC[COPRIME_0; MULT_CLAUSES; beal_full; DIVIDES_ONE] THEN
  ASM_SMT_TAC[INDEX_MUL; PRIME_DIVPROD_EQ; INDEX_EQ_0; coprime; PRIME_1;
              ADD_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* The bound for two consecutive 4-full numbers.                             *)
(*                                                                           *)
(* FOURFULL_LOG_STEP: x + 1 = x (1 + 1/x), and log(1 + 1/x) <= 1/x. It is    *)
(* used for x = sqrt n, where 1/x <= 1/1000.                                 *)
(* FOURFULL_BOUND: if n + 1 >= 2^63 then n + 1, n, 1 is a primitive sum of   *)
(* 4-full numbers with n >= 2^62 and n >= 1000^2. The inequality of the      *)
(* heights for it on the cover of degree 4 (the slope .54638 is              *)
(* BEAL_CYCLIC_FIBER_VALID_FOUR, the constant 2.020 is                       *)
(* BEAL_CYCLIC_FIBER_EXPENSE_FOUR, the degree is BEAL_CYCLIC_FIBER_D_FOUR;   *)
(* no tax, r = 0), with h = log(sqrt n + 1), which is at least 9 since       *)
(* log n >= 62 log 2, the step, log(sqrt n) = (log n)/2,                     *)
(* log n <= log(n + 1), 63 log 2 <= log(n + 1) and .693147 < log 2           *)
(* contradict each other: this is linear arithmetic in log(n + 1), log n,    *)
(* log 2, sqrt n, 1/sqrt n and log(sqrt n + 1).                              *)
(* ------------------------------------------------------------------------- *)

let FOURFULL_LOG_STEP = prove
 (`!x. &0 < x ==> log(x + &1) <= log x + &1 / x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`x:real`; `&1 + &1 / x`] LOG_MUL) THEN
  MP_TAC(SPEC `&1 / x` LOG_LE) THEN
  SUBGOAL_THEN `&0 <= &1 / x /\ x * (&1 + &1 / x) = x + &1`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_DIV; REAL_POS; REAL_LT_IMP_LE] THEN
    UNDISCH_TAC `&0 < x` THEN CONV_TAC REAL_FIELD;
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]);;

let FOURFULL_BOUND = prove
 (`!n. beal_full 4 n /\ beal_full 4 (n + 1) ==> n + 1 < 2 EXP 63`,
  GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GSYM NOT_LE] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `2 EXP 62 <= n /\ 1000 EXP 2 <= n /\ 0 < n /\ n <= n + 1 /\
    beal_primitive_sum (n + 1) n 1 /\ beal_full 4 1`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_primitive_sum; beal_full; DIVIDES_ONE; COPRIME_1;
      PRIME_1; NUMBER_RULE `!n. coprime(n + 1,n)`;
      NUM_REDUCE_CONV `2 EXP 63`; NUM_REDUCE_CONV `2 EXP 62`;
      NUM_REDUCE_CONV `1000 EXP 2`];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`beal_cyclic_fiber_four`; `n + 1`; `n:num`; `1`; `4`; `4`; `4`;
    `&54638 / &100000`; `&0`; `log(sqrt(&n) + &1)`]
   BEAL_CYCLIC_FIBER_ON_PRIM_SUM) THEN
  MP_TAC(SPECL [`63`; `n + 1`] BEAL_CYCLIC_RATIONAL_BITLOG) THEN
  MP_TAC(SPECL [`62`; `n:num`] BEAL_CYCLIC_RATIONAL_BITLOG) THEN
  MP_TAC(SPEC `sqrt(&n)` FOURFULL_LOG_STEP) THEN
  MP_TAC(SPECL [`&1`; `&1 / &1000`; `sqrt(&n)`] REAL_LE_LDIV_EQ) THEN
  MP_TAC(SPECL [`sqrt(&n)`; `sqrt(&n) + &1`] LOG_MONO_LE_IMP) THEN
  MP_TAC(SPECL [`&n`; `&(n + 1)`] LOG_MONO_LE_IMP) THEN
  MP_TAC(SPECL [`&1000`; `&n`] REAL_LE_RSQRT) THEN
  ASM_SIMP_TAC[BEAL_CYCLIC_FIBER_VALID_FOUR; BEAL_CYCLIC_FIBER_D_FOUR;
               RPOW_ONE; LOG_SQRT; REAL_OF_NUM_POW; REAL_OF_NUM_LE;
               REAL_OF_NUM_LT; LE_REFL] THEN
  CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_REDUCE_CONV) THEN
  SIMP_TAC[RPOW_SQRT; REAL_POS] THEN
  MP_TAC BEAL_CYCLIC_FIBER_EXPENSE_FOUR THEN
  MP_TAC BEAL_CYCLIC_RATIONAL_LOG2_GT THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The odd member and its residue modulo 16.                                 *)
(*                                                                           *)
(* FOURFULL_EVEN: 2 divides n, so 2^4 does.                                  *)
(* FOURFULL_SUC_MOD16, FOURFULL_PRE_MOD16: m + 1 or m - 1 is even, hence     *)
(* 16 q, and m = 16 (q - 1) + 15 or m = 16 q + 1 (m is not 0, being odd).    *)
(* FOURFULL_FOURTH_MOD16: the residue of a modulo 16 is one of the eight odd *)
(* numbers below 16, and the fourth power of each of them is 1 modulo 16.    *)
(* FOURFULL_KERNEL: let h = k be a kernel with the odd residue r modulo 16   *)
(* (the value has a name of its own, so that it is computed once). For a odd *)
(* the number a^4 k is odd with the residue r, so a^4 k + 1 is 4-full only   *)
(* if r = 15 and a^4 k - 1 only if r = 1; in these two cases the hypothesis  *)
(* says that it is not, for a^4 k below n.                                   *)
(* ------------------------------------------------------------------------- *)

let FOURFULL_EVEN = prove
 (`!n. EVEN n /\ beal_full 4 n ==> 16 divides n`,
  MESON_TAC[FOURFULL_IMP_DIVIDES; PRIME_2; DIVIDES_2;
            NUM_REDUCE_CONV `2 EXP 4`]);;

let FOURFULL_SUC_MOD16 = prove
 (`!m. ODD m /\ beal_full 4 (m + 1) ==> m MOD 16 = 15`,
  GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPEC `m + 1` FOURFULL_EVEN) THEN
  ASM_REWRITE_TAC[EVEN_ADD; ARITH; GSYM NOT_ODD; divides] THEN
  DISCH_THEN(X_CHOOSE_TAC `q:num`) THEN
  SUBGOAL_THEN `m = 16 * (q - 1) + 15` SUBST1_TAC THENL
   [ASM_ARITH_TAC; REWRITE_TAC[MOD_MULT_ADD] THEN CONV_TAC NUM_REDUCE_CONV]);;

let FOURFULL_PRE_MOD16 = prove
 (`!m. ODD m /\ beal_full 4 (m - 1) ==> m MOD 16 = 1`,
  GEN_TAC THEN ASM_CASES_TAC `m = 0` THEN ASM_REWRITE_TAC[ARITH] THEN
  STRIP_TAC THEN MP_TAC(SPEC `m - 1` FOURFULL_EVEN) THEN
  ASM_REWRITE_TAC[EVEN_SUB; ARITH; GSYM NOT_ODD; divides] THEN
  DISCH_THEN(X_CHOOSE_TAC `q:num`) THEN
  SUBGOAL_THEN `m = 16 * q + 1` SUBST1_TAC THENL
   [ASM_ARITH_TAC; REWRITE_TAC[MOD_MULT_ADD] THEN CONV_TAC NUM_REDUCE_CONV]);;

let FOURFULL_FOURTH_MOD16 = prove
 (`!a h. ODD a ==> (a EXP 4 * h) MOD 16 = h MOD 16`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[GSYM MOD_MULT_LMOD] THEN
  SUBGOAL_THEN `a EXP 4 MOD 16 = 1` SUBST1_TAC THENL
   [ONCE_REWRITE_TAC[GSYM MOD_EXP_MOD] THEN
    MP_TAC(SPECL [`a:num`; `16`] ODD_MOD_EVEN) THEN
    MP_TAC(SPECL [`a:num`; `16`] MOD_LT_EQ) THEN
    ASM_REWRITE_TAC[ARITH] THEN SPEC_TAC(`a MOD 16`,`r:num`) THEN
    CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[MULT_CLAUSES]]);;

let FOURFULL_KERNEL = prove
 (`!n h k r.
        h = k /\ k MOD 16 = r /\ ODD r /\
        (r = 15
         ==> !a. ODD a /\ a EXP 4 * k < n
                 ==> ~beal_full 4 (a EXP 4 * k + 1)) /\
        (r = 1
         ==> !a. ODD a /\ a EXP 4 * k < n
                 ==> ~beal_full 4 (a EXP 4 * k - 1))
        ==> !a. ODD a /\ a EXP 4 * h < n
                ==> ~beal_full 4 (a EXP 4 * h + 1) /\
                    ~beal_full 4 (a EXP 4 * h - 1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC) THEN
  X_GEN_TAC `a:num` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:num`; `k:num`] FOURFULL_FOURTH_MOD16) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ODD(a EXP 4 * k)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ODD_MOD_EVEN; NUM_REDUCE_CONV `EVEN 16`]; ALL_TAC] THEN
  ASM_MESON_TAC[FOURFULL_SUC_MOD16; FOURFULL_PRE_MOD16]);;

(* ------------------------------------------------------------------------- *)
(* The shape of a full number.                                               *)
(*                                                                           *)
(* FOURFULL_SHAPE_GENERAL: for k > 0 a k-full number n is                    *)
(* a^k b(1)^(k+1) ... b(k-1)^(2k-1) with the numbers b(i) squarefree and     *)
(* pairwise coprime (and each a divisor of n, which carries the induction;   *)
(* b(i) for i = 0 and i >= k is not in the product). n = 0 is not k-full,    *)
(* and n = 1 has a = 1 and b(i) = 1. For n > 1 the induction is              *)
(* INDUCT_COPRIME_STRONG. A product m n of coprime numbers: both are k-full  *)
(* (FOURFULL_COPRIME_MUL), and the products of their numbers a and b(i) do   *)
(* it, since a divisor of m is coprime to a divisor of n. A prime power p^e  *)
(* with e > 0: it is k-full, so e >= k; let e - k = q k + r with r < k.      *)
(* If r = 0 then p^e = (p^(q+1))^k, and if r > 0 then                        *)
(* p^e = (p^q)^k p^(k+r): in both cases b(r) = p and b(i) = 1 for the other  *)
(* i does it (b(0) is not in the product).                                   *)
(* FOURFULL_SHAPE: the case k = 4 for an odd number: the product over 1..3   *)
(* is written out, and the factors of an odd number are odd.                 *)
(* ------------------------------------------------------------------------- *)

let FOURFULL_SHAPE_GENERAL = prove
 (`!k n. ~(k = 0) /\ beal_full k n
         ==> ?a b. n = a EXP k * nproduct (1..k-1) (\i. b i EXP (k + i)) /\
                   (!i. squarefree(b i) /\ b i divides n) /\
                   (!i j. ~(i = j) ==> coprime(b i,b j))`,
  GEN_TAC THEN ASM_CASES_TAC `k = 0` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(MESON[ARITH_RULE `n = 0 \/ n = 1 \/ 1 < n`]
   `P 0 /\ P 1 /\ (!n. 1 < n ==> P n) ==> !n. P n`) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[FOURFULL_DIVIDES];
    DISCH_THEN(K ALL_TAC) THEN
    MAP_EVERY EXISTS_TAC [`1`; `\i:num. 1`] THEN
    REWRITE_TAC[EXP_ONE; NPRODUCT_ONE; MULT_CLAUSES; SQUAREFREE_1;
                DIVIDES_1; COPRIME_1];
    ALL_TAC] THEN
  MATCH_MP_TAC INDUCT_COPRIME_STRONG THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`m:num`; `n:num`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
    ASM_SIMP_TAC[FOURFULL_COPRIME_MUL] THEN
    DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `a1:num` (X_CHOOSE_THEN `b1:num->num`
       (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) STRIP_ASSUME_TAC)))
     (X_CHOOSE_THEN `a2:num` (X_CHOOSE_THEN `b2:num->num`
       (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) STRIP_ASSUME_TAC)))) THEN
    SUBGOAL_THEN
     `!i j. coprime((b1:num->num) i,b2 j) /\ coprime(b2 i,b1 j)`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[COPRIME_SYM; NUMBER_RULE
       `!m n x y. coprime(m,n) /\ x divides m /\ y divides n
                  ==> coprime(x,y)`];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`a1 * a2`; `\i. (b1:num->num) i * b2 i`] THEN
    ASM_SIMP_TAC[SQUAREFREE_MUL; DIVIDES_MUL2; COPRIME_LMUL; COPRIME_RMUL;
                 MULT_EXP; NPRODUCT_MUL; FINITE_NUMSEG] THEN
    ONCE_REWRITE_TAC[AC MULT_AC `(a * b) * c * d = (a * c) * b * d`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:num`; `e:num`] THEN STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `k <= e` ASSUME_TAC THENL
   [MP_TAC(SPECL [`k:num`; `p EXP e`; `p:num`] FOURFULL_IMP_DIVIDES) THEN
    ASM_SIMP_TAC[DIVIDES_EXP_LE; PRIME_GE_2; DIVIDES_REXP; DIVIDES_REFL];
    ALL_TAC] THEN
  MP_TAC(SPECL [`e - k`; `k:num`] DIVISION) THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY SPEC_TAC
   [(`(e - k) MOD k`,`r:num`); (`(e - k) DIV k`,`q:num`)] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`p EXP (if r = 0 then q + 1 else q)`;
    `\i:num. if i = r then p else 1`] THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN
     `!i. (if i = r then p else 1) EXP (k + i) =
          if i = r then p EXP (k + r) else 1`
     (fun th -> REWRITE_TAC[th; NPRODUCT_DELTA; IN_NUMSEG])
    THENL
     [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[EXP_ONE];
      ALL_TAC] THEN
    ASM_CASES_TAC `r = 0` THEN
    ASM_SIMP_TAC[ARITH; MULT_CLAUSES; EXP_EXP; GSYM EXP_ADD;
      ARITH_RULE `~(r = 0) /\ r < k ==> 1 <= r /\ r <= k - 1`] THEN
    AP_TERM_TAC THEN REWRITE_TAC[RIGHT_ADD_DISTRIB; MULT_CLAUSES] THEN
    ASM_ARITH_TAC;
    GEN_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[PRIME_IMP_SQUAREFREE; SQUAREFREE_1; DIVIDES_1;
                 DIVIDES_REXP; DIVIDES_REFL];
    REPEAT GEN_TAC THEN REPEAT COND_CASES_TAC THEN
    ASM_REWRITE_TAC[COPRIME_1] THEN ASM_MESON_TAC[]]);;

let FOURFULL_SHAPE = prove
 (`!m. ODD m /\ beal_full 4 m
       ==> ?a b c d. ODD a /\ ODD b /\ ODD c /\ ODD d /\
                     squarefree b /\ squarefree c /\ squarefree d /\
                     coprime(b,c) /\ coprime(b,d) /\ coprime(c,d) /\
                     m = a EXP 4 * b EXP 5 * c EXP 6 * d EXP 7`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`4`; `m:num`] FOURFULL_SHAPE_GENERAL) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[num_CONV `3`; num_CONV `2`; NPRODUCT_CLAUSES_NUMSEG;
              NPRODUCT_SING_NUMSEG] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[GSYM MULT_ASSOC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `f:num->num`
   STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`a:num`; `(f:num->num) 1`; `(f:num->num) 2`;
                        `(f:num->num) 3`] THEN
  UNDISCH_TAC `ODD m` THEN ASM_SIMP_TAC[ODD_MULT; ODD_EXP; ARITH_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The certificates: lemmas.                                                 *)
(*                                                                           *)
(* FOURFULL_TRIAL: p divides p q + r only if it divides r.                   *)
(* FOURFULL_WITNESS: N = p^e (p q + r), and p does not divide p q + r        *)
(* (FOURFULL_TRIAL), so the index of p in N is e (INDEX_UNIQUE): it is not   *)
(* 0, so p divides N, and it is below k.                                     *)
(* FOURFULL_STRIP: p^e and M are coprime, so N = p^e M is k-full only if M   *)
(* is (FOURFULL_COPRIME_MUL).                                                *)
(* FOURFULL_PRIME_POWER: let m > 1 be k-full and below P^(2k), with all its  *)
(* prime factors from P on, and let q be one of them. Another prime factor p *)
(* would give p^k q^k dividing m, hence P^(2k) <= m. So m = q^j              *)
(* (PRIME_POWER_EXISTS), with j >= k since q^k divides it, and with j < 2k   *)
(* since q^j < P^(2k) <= q^(2k).                                             *)
(* FOURFULL_ROUGH: so a number M > 1 below P^(2k) with no prime factor       *)
(* below P that is no j-th power for k <= j < 2k is not k-full. The two      *)
(* bounded quantifiers are written so that they can be expanded for numerals *)
(* P and k.                                                                  *)
(* ------------------------------------------------------------------------- *)

let FOURFULL_TRIAL = prove
 (`!p q r M. p * q + r = M /\ 0 < r /\ r < p ==> ~(p divides M)`,
  SMT_TAC[DIVIDES_LE;
          NUMBER_RULE `!p q r. p divides p * q + r ==> p divides r`]);;

let FOURFULL_WITNESS = prove
 (`!k p e N q r.
        prime p /\ ~(e = 0) /\ e < k /\
        p EXP (e + 1) * q + p EXP e * r = N /\ 0 < r /\ r < p
        ==> ~beal_full k N`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_full] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  DISCH_THEN(MP_TAC o SPEC `p:num`) THEN
  SUBGOAL_THEN `p EXP e * (p * q + r) = N` ASSUME_TAC THENL
   [EXPAND_TAC "N" THEN REWRITE_TAC[EXP_ADD; EXP_1] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `p * q + r`; `N:num`; `e:num`] INDEX_UNIQUE) THEN
  MP_TAC(SPECL [`p:num`; `q:num`; `r:num`; `p * q + r`] FOURFULL_TRIAL) THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ; NOT_IMP; NOT_LE] THEN
  REPEAT(DISCH_THEN(K ALL_TAC)) THEN EXPAND_TAC "N" THEN
  ASM_SIMP_TAC[DIVIDES_RMUL; DIVIDES_REXP; DIVIDES_REFL]);;

let FOURFULL_STRIP = prove
 (`!k p e M N. prime p /\ p EXP e * M = N /\ ~(p divides M) /\
               ~beal_full k M
               ==> ~beal_full k N`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (SUBST1_TAC o SYM) STRIP_ASSUME_TAC)) THEN
  ASM_SIMP_TAC[FOURFULL_COPRIME_MUL; COPRIME_LEXP; PRIME_COPRIME_EQ]);;

let FOURFULL_PRIME_POWER = prove
 (`!k P m. beal_full k m /\ 1 < m /\ m < P EXP (2 * k) /\
           (!p. prime p /\ p divides m ==> P <= p)
           ==> ?q j. prime q /\ k <= j /\ j < 2 * k /\ m = q EXP j`,
  REPEAT STRIP_TAC THEN MP_TAC(SPEC `m:num` PRIME_FACTOR) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `q:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `?j. m = q EXP j` (X_CHOOSE_THEN `j:num` SUBST_ALL_TAC) THENL
   [ASM_SIMP_TAC[PRIME_POWER_EXISTS] THEN X_GEN_TAC `p:num` THEN
    STRIP_TAC THEN MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    MP_TAC(SPECL [`p EXP k`; `q EXP k`; `m:num`] DIVIDES_MUL) THEN
    ASM_SIMP_TAC[FOURFULL_IMP_DIVIDES; COPRIME_EXP_IMP;
                 DISTINCT_PRIME_COPRIME] THEN
    DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
    MP_TAC(SPECL [`P EXP k`; `p EXP k`; `P EXP k`; `q EXP k`] LE_MULT2) THEN
    ASM_SIMP_TAC[EXP_MONO_LE_IMP; GSYM EXP_ADD; GSYM MULT_2] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`k:num`; `q EXP j`; `q:num`] FOURFULL_IMP_DIVIDES) THEN
    ASM_SIMP_TAC[DIVIDES_EXP_LE; PRIME_GE_2];
    MP_TAC(SPECL [`q:num`; `j:num`; `2 * k`] LT_EXP) THEN
    MATCH_MP_TAC(TAUT `p /\ (r ==> q) ==> (p <=> r) ==> q`) THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
    TRANS_TAC LTE_TRANS `P EXP (2 * k)` THEN
    ASM_SIMP_TAC[EXP_MONO_LE_IMP]]);;

let FOURFULL_ROUGH = prove
 (`!k P M. 1 < M /\ M < P EXP (2 * k) /\
           (!p. p < P ==> prime p ==> ~(p divides M)) /\
           (!j. j < 2 * k ==> k <= j ==> !z. ~(z EXP j = M))
           ==> ~beal_full k M`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:num`; `P:num`; `M:num`] FOURFULL_PRIME_POWER) THEN
  ASM_REWRITE_TAC[NOT_IMP] THEN ASM_MESON_TAC[NOT_LT]);;

(* ------------------------------------------------------------------------- *)
(* The certificates: fourfull_cert n is the theorem |- ~beal_full 4 n for a  *)
(* number n that is not 4-full (n = 0, or n has a prime factor below 1000    *)
(* that divides it at most three times, or the part of n without prime       *)
(* factors below 1000 is below 167^8 and is not 4-full). It fails otherwise. *)
(*                                                                           *)
(* fourfull_primes n: the primes below n. fourfull_curry_conv turns          *)
(* a1 /\ ... /\ an ==> c into a1 ==> ... ==> an ==> c, and fourfull_mp       *)
(* removes the first hypothesis of such a theorem by evaluating it.          *)
(* The lemmas are instantiated once and kept: FOURFULL_WITNESS for k = 4     *)
(* and each pair p, e that occurs (with p^(e+1) and p^e evaluated and the    *)
(* hypotheses on p and e removed), FOURFULL_STRIP for k = 4 and each prime p *)
(* that occurs, and FOURFULL_ROUGH for k = 4 and each bound P of the list,   *)
(* with the quantifier over the numbers below P expanded and the primes      *)
(* among them decided (PRIME_CONV), and the exponents j expanded to 4, 5, 6, *)
(* 7. For a number there remain: one division with remainder for a witness   *)
(* (p^(e+1) q + p^e r = n and 0 < r < p); for each prime that is taken out   *)
(* p^e M = n and a division with remainder of M; for the remaining M the two *)
(* comparisons, a division with remainder for each prime below P, and for    *)
(* j = 4, 5, 6, 7 a number r with r^j < M < (r + 1)^j, found and checked by  *)
(* CATALAN_CONJ_ROOT_TAC.                                                    *)
(* ------------------------------------------------------------------------- *)

let fourfull_primes n =
  let rec isp d k = d * d > k || (k mod d <> 0 && isp (d + 1) k) in
  filter (isp 2) (2 -- (n - 1));;

let rec fourfull_curry_conv tm =
  TRY_CONV (GEN_REWRITE_CONV I [IMP_CONJ] THENC RAND_CONV fourfull_curry_conv)
    tm;;

let fourfull_mp conv th = MP th (EQT_ELIM(conv(lhand(concl th))));;

let fourfull_cert =
  let vars = map (fun s -> mk_var(s,`:num`)) in
  let four = `4` and m_tm = `M:num` in
  let primes = map num (fourfull_primes 1000) in
  let zero_th = prove(`~beal_full 4 0`,SIMP_TAC[FOURFULL_DIVIDES; ARITH_EQ]) in
  let rec valuation p x =
    if mod_num x p =/ num 0 then 1 + valuation p (quo_num x p) else 0 in
  let division tm = (LAND_CONV NUM_MULT_CONV THENC NUM_ADD_CONV) tm in
  let trial_vars = vars ["p"; "q"; "r"; "M"]
  and trial_th = CONV_RULE fourfull_curry_conv (SPEC_ALL FOURFULL_TRIAL) in
  let trial p m =
    let th = INST (zip (map mk_numeral [p; quo_num m p; mod_num m p; m])
                       trial_vars) trial_th in
    let th = MP th (division(lhand(lhand(concl th)))) in
    fourfull_mp NUM_LT_CONV (fourfull_mp NUM_LT_CONV th) in
  let witness_vars = vars ["N"; "q"; "r"] in
  let witness_rule =
    let memo = Hashtbl.create 500 in
    fun p e -> try Hashtbl.find memo (p,e) with Not_found ->
      let th = SPECL [four; mk_small_numeral p; mk_small_numeral e]
                     FOURFULL_WITNESS in
      let th = CONV_RULE
       (NUM_REDUCE_CONV THENC REWRITE_CONV[] THENC fourfull_curry_conv)
       (SPEC_ALL th) in
      let th = fourfull_mp PRIME_CONV th in
      (Hashtbl.add memo (p,e) th; th) in
  let easy n p e =
    let pe = power_num p (num e) in
    let pp = pe */ p in
    let th = INST (zip (map mk_numeral
                         [n; quo_num n pp; quo_num (mod_num n pp) pe])
                       witness_vars) (witness_rule (Num.int_of_num p) e) in
    let th = MP th ((RAND_CONV NUM_MULT_CONV THENC division)
                    (lhand(lhand(concl th)))) in
    fourfull_mp NUM_LT_CONV (fourfull_mp NUM_LT_CONV th) in
  let strip_vars = vars ["e"; "M"; "N"] in
  let strip_rule =
    let memo = Hashtbl.create 100 in
    fun p -> try Hashtbl.find memo p with Not_found ->
      let th = SPECL [four; mk_small_numeral p] FOURFULL_STRIP in
      let th = CONV_RULE fourfull_curry_conv (SPEC_ALL th) in
      let th = fourfull_mp PRIME_CONV th in
      (Hashtbl.add memo p th; th) in
  let rough_rule pb =
    let th = SPECL [four; mk_small_numeral pb; m_tm] FOURFULL_ROUGH in
    let th = CONV_RULE
     (NUM_REDUCE_CONV THENC ONCE_DEPTH_CONV EXPAND_CASES_CONV THENC
      ONCE_DEPTH_CONV PRIME_CONV THENC NUM_REDUCE_CONV THENC
      REWRITE_CONV[GSYM CONJ_ASSOC] THENC fourfull_curry_conv) th in
    power_num (num pb) (num 8),map num (fourfull_primes pb),th in
  let rough_rules = map rough_rule [7; 13; 23; 41; 73; 97; 128; 167] in
  let rough m =
    let _,ps,th = find (fun (p8,_,_) -> m </ p8) rough_rules in
    let th = INST [mk_numeral m,m_tm] th in
    let th = fourfull_mp NUM_LT_CONV (fourfull_mp NUM_LT_CONV th) in
    let th = rev_itlist (fun p th -> MP th (trial p m)) ps th in
    let root th =
      let bth = PART_MATCH rand CATALAN_CONJ_BETWEEN (lhand(concl th)) in
      MP th (MP bth (prove(lhand(concl bth),CATALAN_CONJ_ROOT_TAC))) in
    funpow 4 root th in
  let rec hard n ps =
    match ps with
      [] -> rough n
    | p::rest ->
        if mod_num n p <>/ num 0 then hard n rest else
        let e = valuation p n in
        let m = quo_num n (power_num p (num e)) in
        let th = INST (zip [mk_small_numeral e; mk_numeral m; mk_numeral n]
                           strip_vars) (strip_rule (Num.int_of_num p)) in
        let th = MP th ((LAND_CONV NUM_EXP_CONV THENC NUM_MULT_CONV)
                        (lhand(lhand(concl th)))) in
        MP (MP th (trial p m)) (hard m rest) in
  fun n ->
    if n =/ num 0 then zero_th else
    let rec witness ps =
      match ps with
        [] -> hard n primes
      | p::rest ->
          if mod_num n p <>/ num 0 then witness rest else
          let e = valuation p n in
          if e <= 3 then easy n p e else witness rest in
    witness primes;;

(* ------------------------------------------------------------------------- *)
(* The chains.                                                               *)
(*                                                                           *)
(* FOURFULL_CHAIN: the chain of a property Q at an odd number y says that    *)
(* Q holds for the odd numbers below y. It holds at 1; from y it goes to     *)
(* y + 2 when Q y holds (an odd number below y + 2 is below y or is y);      *)
(* and when the chain has come to a number y with n <= f y, for a            *)
(* nondecreasing f, then Q holds for all odd x with f x < n, since they are  *)
(* below y.                                                                  *)
(* FOURFULL_NOT_SQUAREFREE: p^2 divides x and p is not 1.                    *)
(* FOURFULL_ODD_MULT_LT: y <= x^e y, since x^e is not 0.                     *)
(*                                                                           *)
(* fourfull_pow x e and fourfull_times: the theorems |- x EXP e = numeral,   *)
(* kept in a table, and |- s * t = numeral from |- s = numeral and           *)
(* |- t = numeral. fourfull_not_squarefree x: |- ~squarefree x from the      *)
(* least p with p^2 dividing x, if there is one.                             *)
(* fourfull_kit: for a statement !x. ODD x /\ f[x] < n ==> Q[x] the three    *)
(* parts of FOURFULL_CHAIN with Q and f put in: the chain at 1, the step     *)
(* from y to z as chain ==> Q[y] ==> y + 2 = z ==> chain, and the end as     *)
(* chain ==> n <= f[y] ==> the statement; that f is nondecreasing is proved  *)
(* here (f[x] is x^e or x^e times a number).                                 *)
(* fourfull_chain n kit inst size leaf: the statement of a kit, with inst    *)
(* put in for its other variables, by the chain over v = 1, 3, 5, ...:       *)
(* size v is |- f[v] = numeral; while the numeral is below n, leaf v of      *)
(* that theorem gives |- Q[v]; the first v with a numeral from n on ends     *)
(* the chain.                                                                *)
(* fourfull_family plus n k: the family of the kernel k below n,             *)
(*   |- !a. ODD a /\ a EXP 4 * k < n ==> ~beal_full 4 (a EXP 4 * k + 1)      *)
(* or the same with - 1: the chain over a with a certificate for each        *)
(* number a^4 k + 1 or a^4 k - 1.                                            *)
(* ------------------------------------------------------------------------- *)

let FOURFULL_CHAIN = prove
 (`(!Q. ODD 1 /\ (!x. ODD x /\ x < 1 ==> Q x)) /\
   (!Q y z. (ODD y /\ (!x. ODD x /\ x < y ==> Q x)) /\ Q y /\ y + 2 = z
            ==> ODD z /\ (!x. ODD x /\ x < z ==> Q x)) /\
   (!Q f n y. (ODD y /\ (!x. ODD x /\ x < y ==> Q x)) /\
              (!x x'. x <= x' ==> f x <= f x') /\ n <= f y
              ==> !x. ODD x /\ f x < n ==> Q x)`,
  REPEAT CONJ_TAC THENL
   [SMT_TAC[ODD];
    SMT_TAC[ODD_ADD;
            ARITH_RULE `x < y + 2 ==> x < y \/ x = y \/ x = y + 1`];
    SMT_TAC[]]);;

let FOURFULL_NOT_SQUAREFREE = prove
 (`!p q x. 2 <= p /\ p EXP 2 * q = x ==> ~squarefree x`,
  MESON_TAC[squarefree; divides; ARITH_RULE `2 <= p ==> ~(p = 1)`]);;

let FOURFULL_ODD_MULT_LT = prove
 (`!e x y n. ODD x /\ x EXP e * y < n ==> y < n`,
  REPEAT STRIP_TAC THEN TRANS_TAC LET_TRANS `x EXP e * y` THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `y = 1 * y`] THEN
  REWRITE_TAC[LE_MULT_RCANCEL; ARITH_RULE `1 <= n <=> ~(n = 0)`;
              EXP_EQ_0] THEN
  ASM_MESON_TAC[ODD]);;

let fourfull_pow =
  let exp_tm = `(EXP):num->num->num` and memo = Hashtbl.create 30000 in
  fun x e -> try Hashtbl.find memo (x,e) with Not_found ->
    let th = NUM_EXP_CONV
      (mk_binop exp_tm (mk_small_numeral x) (mk_small_numeral e)) in
    (Hashtbl.add memo (x,e) th; th);;

let fourfull_times =
  let mul_tm = `( * ):num->num->num` in
  fun th1 th2 ->
    let th = MK_COMB(AP_TERM mul_tm th1,th2) in
    TRANS th (NUM_MULT_CONV(rand(concl th)));;

let fourfull_not_squarefree =
  let memo = Hashtbl.create 1000 in
  fun x -> try Hashtbl.find memo x with Not_found ->
    let rec factor p =
      if p * p > x then None else
      if x mod (p * p) = 0 then Some p else factor (p + 1) in
    let res =
      match factor 2 with
        None -> None
      | Some p -> Some(fourfull_mp NUM_REDUCE_CONV
          (SPECL (map mk_small_numeral [p; x / (p * p); x])
                 FOURFULL_NOT_SQUAREFREE)) in
    (Hashtbl.add memo x res; res);;

let fourfull_kit tm =
  let x,bod = dest_forall tm in
  let lt = rand(lhand bod) in
  let q = mk_abs(x,rand bod) and f = mk_abs(x,lhand lt)
  and y = `y:num` and z = `z:num` in
  let beta = DEPTH_CONV BETA_CONV in
  match CONJUNCTS FOURFULL_CHAIN with
    [start; step; fin] ->
      let fin = CONV_RULE (beta THENC fourfull_curry_conv)
                          (SPECL [q; f; rand lt; y] fin) in
      let mono = prove(lhand(rand(concl fin)),
                       SIMP_TAC[LE_MULT_RCANCEL; EXP_MONO_LE_IMP]) in
      CONV_RULE beta (SPEC q start),
      CONV_RULE (beta THENC fourfull_curry_conv) (SPECL [q; y; z] step),
      DISCH (lhand(concl fin)) (MP (UNDISCH fin) mono)
  | _ -> failwith "fourfull_kit";;

let fourfull_chain =
  let y = `y:num` and z = `z:num` and le_tm = `(<=):num->num->bool` in
  fun n (start,step,fin) inst size leaf ->
    let le_n = mk_comb(le_tm,n) and bound = dest_numeral n
    and step = INST inst step and fin = INST inst fin in
    let rec run v th =
      let vtm = mk_small_numeral v and sth = size v in
      let s = rand(concl sth) in
      if bound <=/ dest_numeral s then
        MP (MP (INST [vtm,y] fin) th)
           (EQ_MP (SYM(AP_TERM le_n sth))
                  (EQT_ELIM(NUM_LE_CONV(mk_comb(le_n,s)))))
      else
        let th1 = INST [vtm,y; mk_small_numeral(v + 2),z] step in
        let th2 = MP (MP th1 th) (leaf v sth) in
        run (v + 2) (MP th2 (NUM_ADD_CONV(lhand(lhand(concl th2))))) in
    run 1 (INST inst start);;

let fourfull_family =
  let k = `k:num` and n = `n:num` and one = `1`
  and add_tm = `(+):num->num->num` and sub_tm = `(-):num->num->num`
  and neg_tm = `(~)` and full_tm = `beal_full 4` in
  let kit_p = fourfull_kit
   `!a. ODD a /\ a EXP 4 * k < n ==> ~beal_full 4 (a EXP 4 * k + 1)`
  and kit_m = fourfull_kit
   `!a. ODD a /\ a EXP 4 * k < n ==> ~beal_full 4 (a EXP 4 * k - 1)` in
  fun plus ntm ktm ->
    let kit,op,conv =
      if plus then kit_p,add_tm,NUM_ADD_CONV
      else kit_m,sub_tm,NUM_SUB_CONV in
    fourfull_chain ntm kit [ntm,n; ktm,k]
     (fun a -> fourfull_times (fourfull_pow a 4) (REFL ktm))
     (fun a sth ->
        let eqn = TRANS (AP_THM (AP_TERM op sth) one)
                        (conv(mk_comb(mk_comb(op,rand(concl sth)),one))) in
        EQ_MP (SYM(AP_TERM neg_tm (AP_TERM full_tm eqn)))
              (fourfull_cert(dest_numeral(rand(concl eqn)))));;

(* ------------------------------------------------------------------------- *)
(* The search.                                                               *)
(*                                                                           *)
(* fourfull_search w proves a statement w of the form of FOURFULL_CANDIDATES *)
(* below, with a numeral n in the place of 2^63; the terms of the three      *)
(* levels d, c, b are taken from w. A kernel, residue r: FOURFULL_KERNEL     *)
(* with r put in and its conditions on r evaluated (for r = 15 and r = 1     *)
(* the family remains as a hypothesis), under the hypotheses on b, c, d.     *)
(* A dismissal: the statement of a level holds when one of the six           *)
(* hypotheses on b, c, d fails. The three levels: at d the chain over c      *)
(* unless d is not squarefree; at c, d the chain over b unless c is not      *)
(* squarefree or not coprime to d (COPRIME_CONV); at b, c, d the kernel      *)
(* k = b^5 c^6 d^7 with its residue modulo 16 (NUM_MOD_CONV), and its        *)
(* family if that is 15 or 1, unless b is not squarefree or not coprime to   *)
(* c or to d.                                                                *)
(* The products are computed from the powers in the table: c^6 d^7 once for  *)
(* a pair c, d, and b^5 times it for each b.                                 *)
(* ------------------------------------------------------------------------- *)

let fourfull_search w =
  let d,bd = dest_forall w in
  let c,bc = dest_forall(rand bd) in
  let b,bb = dest_forall(rand bc) in
  let hyps,ka = dest_imp(rand bb) in
  let n = rand(rand(lhand bd)) in
  let h = rand(lhand(rand(lhand(snd(dest_forall ka))))) in
  let k = `k:num` and mod_tm = `(MOD):num->num->num` and sixteen = `16`
  and coprime_tm = `coprime:num#num->bool` in
  let kernel r =
    let th = SPECL [n; h; k; mk_small_numeral r] FOURFULL_KERNEL in
    let th = CONV_RULE
     (NUM_REDUCE_CONV THENC REWRITE_CONV[] THENC fourfull_curry_conv) th in
    itlist DISCH (fst(splitlist dest_imp (concl th)))
                 (DISCH hyps (UNDISCH_ALL th)) in
  let kernels = map (fun r -> r,kernel r) [1; 3; 5; 7; 9; 11; 13; 15] in
  let dismiss i q =
    prove(mk_imp(mk_neg(el i (conjuncts hyps)),q),
          DISCH_TAC THEN ASM_REWRITE_TAC[]) in
  let dis_b = dismiss 0 (rand bb) and dis_bc = dismiss 3 (rand bb)
  and dis_bd = dismiss 4 (rand bb) and dis_c = dismiss 1 (rand bc)
  and dis_cd = dismiss 5 (rand bc) and dis_d = dismiss 2 (rand bd) in
  let not_coprime u v =
    EQF_ELIM(COPRIME_CONV(mk_comb(coprime_tm,mk_pair(u,v)))) in
  let kit_b = fourfull_kit(rand bc) and kit_c = fourfull_kit(rand bd)
  and kit_d = fourfull_kit w in
  let leaf_b cv ctm dv dtm bv sth =
    let btm = mk_small_numeral bv in
    let inst = [btm,b; ctm,c; dtm,d] in
    match fourfull_not_squarefree bv with
      Some th -> MP (INST inst dis_b) th
    | None ->
        if gcd bv cv > 1 then MP (INST inst dis_bc) (not_coprime btm ctm)
        else if gcd bv dv > 1 then MP (INST inst dis_bd) (not_coprime btm dtm)
        else
          let ktm = rand(concl sth) in
          let r = Num.int_of_num(mod_num (dest_numeral ktm) (num 16)) in
          let th = INST ((ktm,k)::inst) (assoc r kernels) in
          let th = MP (MP th sth)
                      (NUM_MOD_CONV(mk_binop mod_tm ktm sixteen)) in
          if r = 15 then MP th (fourfull_family true n ktm)
          else if r = 1 then MP th (fourfull_family false n ktm)
          else th in
  let leaf_c dv dtm cv sth =
    let ctm = mk_small_numeral cv in
    let inst = [ctm,c; dtm,d] in
    match fourfull_not_squarefree cv with
      Some th -> MP (INST inst dis_c) th
    | None ->
        if gcd cv dv > 1 then MP (INST inst dis_cd) (not_coprime ctm dtm)
        else
          fourfull_chain n kit_b inst
           (fun bv -> fourfull_times (fourfull_pow bv 5) sth)
           (leaf_b cv ctm dv dtm) in
  let leaf_d dv sth =
    let dtm = mk_small_numeral dv in
    match fourfull_not_squarefree dv with
      Some th -> MP (INST [dtm,d] dis_d) th
    | None ->
        fourfull_chain n kit_c [dtm,d]
         (fun cv -> fourfull_times (fourfull_pow cv 6) sth)
         (leaf_c dv dtm) in
  fourfull_chain n kit_d [] (fun dv -> fourfull_pow dv 7) leaf_d;;

let (FOURFULL_SEARCH_TAC:tactic) =
  fun (asl,w) -> ACCEPT_TAC (fourfull_search w) (asl,w);;

let FOURFULL_CANDIDATES = prove
 (`!d. ODD d /\ d EXP 7 < 2 EXP 63
       ==> !c. ODD c /\ c EXP 6 * d EXP 7 < 2 EXP 63
               ==> !b. ODD b /\ b EXP 5 * c EXP 6 * d EXP 7 < 2 EXP 63
                       ==> squarefree b /\ squarefree c /\ squarefree d /\
                           coprime(b,c) /\ coprime(b,d) /\ coprime(c,d)
                           ==> !a. ODD a /\
                                   a EXP 4 * b EXP 5 * c EXP 6 * d EXP 7 <
                                   2 EXP 63
                                   ==> ~beal_full 4
                                         (a EXP 4 * b EXP 5 * c EXP 6 *
                                          d EXP 7 + 1) /\
                                       ~beal_full 4
                                         (a EXP 4 * b EXP 5 * c EXP 6 *
                                          d EXP 7 - 1)`,
  CONV_TAC NUM_REDUCE_CONV THEN FOURFULL_SEARCH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The theorem.                                                              *)
(*                                                                           *)
(* FOURFULL_SEARCH: an odd 4-full m below 2^63 has the shape                 *)
(* a^4 b^5 c^6 d^7, and the three products d^7, c^6 d^7, b^5 c^6 d^7 are     *)
(* below 2^63 with it (FOURFULL_ODD_MULT_LT), so FOURFULL_CANDIDATES says    *)
(* that its two neighbours are not 4-full.                                   *)
(* CONSECUTIVE_FOURFULL_BEAL: n + 1 < 2^63 by the bound; if n is even the    *)
(* odd member is n + 1 and its neighbour (n + 1) - 1 = n, and if n is odd it *)
(* is n and its neighbour n + 1.                                             *)
(* CONSECUTIVE_FOURFULL: by FOURFULL_DIVIDES the hypothesis says that n is   *)
(* 4-full, and n + 1 is not 0, so that not all primes dividing it divide it  *)
(* four times.                                                               *)
(* ------------------------------------------------------------------------- *)

let FOURFULL_SEARCH = prove
 (`!m. ODD m /\ beal_full 4 m /\ m < 2 EXP 63
       ==> ~beal_full 4 (m + 1) /\ ~beal_full 4 (m - 1)`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `m:num` FOURFULL_SHAPE) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:num`; `b:num`; `c:num`; `d:num`] THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN
   `d EXP 7 < 2 EXP 63 /\ c EXP 6 * d EXP 7 < 2 EXP 63 /\
    b EXP 5 * c EXP 6 * d EXP 7 < 2 EXP 63`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[FOURFULL_ODD_MULT_LT]; ASM_SIMP_TAC[FOURFULL_CANDIDATES]]);;

let CONSECUTIVE_FOURFULL_BEAL = prove
 (`!n. ~(beal_full 4 n /\ beal_full 4 (n + 1))`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `n:num` FOURFULL_BOUND) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN DISJ_CASES_TAC(SPEC `n:num` EVEN_OR_ODD) THENL
   [MP_TAC(SPEC `n + 1` FOURFULL_SEARCH) THEN
    ASM_REWRITE_TAC[ODD_ADD; ARITH; ADD_SUB; GSYM NOT_EVEN];
    MP_TAC(SPEC `n:num` FOURFULL_SEARCH) THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC]);;

let CONSECUTIVE_FOURFULL = prove
 (`!n. 1 <= n /\ (!p. prime p /\ p divides n ==> p EXP 4 divides n)
       ==> ?p. prime p /\ p divides n + 1 /\ ~(p EXP 4 divides n + 1)`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `n:num` CONSECUTIVE_FOURFULL_BEAL) THEN
  ASM_SIMP_TAC[FOURFULL_DIVIDES; ARITH_EQ; ADD_EQ_0;
               ARITH_RULE `1 <= n ==> ~(n = 0)`] THEN
  MESON_TAC[]);;

prioritize_real();;
prioritize_num();;
