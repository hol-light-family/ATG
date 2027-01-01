(* ========================================================================= *)
(* Consecutive k-full numbers, from the abc conjecture.                      *)
(*                                                                           *)
(*   ABC_APP_CONSECUTIVE_FULL                                                *)
(*     |- !k l. ~(k = 0) /\ ~(l = 0) /\ inv(&k) + inv(&l) < &1               *)
(*              ==> FINITE {n | 0 < n /\                                     *)
(*                              (!p. prime p /\ p divides n                  *)
(*                                   ==> p EXP k divides n) /\               *)
(*                              (!p. prime p /\ p divides n + 1              *)
(*                                   ==> p EXP l divides n + 1)}             *)
(*   ABC_APP_CONSECUTIVE_THREEFULL                                           *)
(*     |- FINITE {n | 0 < n /\                                               *)
(*                    !i p. i <= 1 /\ prime p /\ p divides n + i             *)
(*                          ==> p EXP 3 divides n + i}                       *)
(*                                                                           *)
(* In words: call a natural number k-full if p^k divides it for every prime  *)
(* p that divides it (a 2-full number is a powerful number). If              *)
(* 1/k + 1/l < 1, then only finitely many n >= 1 have n k-full and n + 1     *)
(* l-full; in particular only finitely many n >= 1 have n and n + 1 both     *)
(* 3-full. The statements have no hypothesis: they are consequences of the   *)
(* abc conjecture, which is a theorem of this repository                     *)
(* (ABC_RATIONAL_REDUCTION of ABC/abc_rational_deduction.ml), cited here in  *)
(* the form ABC_APP_COPRIME of ABC/abc_app_lib.ml. They are not effective:   *)
(* the bound for n comes from the constant of the abc theorem, which is      *)
(* only said to exist, and no list of the pairs is given.                    *)
(*                                                                           *)
(* Whether two consecutive 3-full numbers exist is a question of P. Erdos.   *)
(* There is no such pair below 10^14, and the theorem does not decide the    *)
(* question: it says that the pairs are finitely many. The deduction from    *)
(* the abc conjecture is as for three consecutive powerful numbers           *)
(* (A. Granville and T. J. Tucker (2002); ABC_APP_POWERFUL_TRIPLES of        *)
(* Extras/abc_app_erdos.ml). The condition 1/k + 1/l < 1 excludes k = 1,     *)
(* l = 1 and k = l = 2 and nothing else, and it cannot be dropped: every     *)
(* number is 1-full, and the solutions of x^2 - 8 y^2 = 1 give infinitely    *)
(* many pairs 8 y^2, x^2 of consecutive powerful numbers (8, 9; 288, 289;    *)
(* 9800, 9801). For k = 3 and l = 2 there are the pairs 8, 9 and             *)
(* 12167, 12168 (23^3 and 2^3 3^2 13^2). For k = l = 4 this repository has   *)
(* more: no two consecutive numbers are both 4-full (CONSECUTIVE_FOURFULL    *)
(* of Extras/consecutive_fourfull.ml, with a bound from the proof of Beal's  *)
(* conjecture).                                                              *)
(*                                                                           *)
(* In the statements:                                                        *)
(*                                                                           *)
(* - n, k, l, i and p are natural numbers, & embeds them in the real         *)
(*   numbers, and inv is the inverse of a real number. As inv(&0) = &0,      *)
(*   the exponents 0 are excluded by name: every number is 0-full.           *)
(* - That p EXP k divides m for every prime p that divides m says that m is  *)
(*   k-full. The numbers 0 and 1 satisfy it for every k; the sets are sets   *)
(*   of numbers n >= 1.                                                      *)
(* - In the second theorem i <= 1 stands for i = 0 and i = 1: the condition  *)
(*   is on n and on n + 1, written as in ABC_APP_POWERFUL_TRIPLES.           *)
(* - abc_radical m (ABC/abc_basic.ml) is the radical of m, the product of    *)
(*   the primes that divide m, written rad(m) below.                         *)
(*                                                                           *)
(* The route.                                                                *)
(* - The radical of a k-full number (ABC_APP_RADICAL_FULL). If m >= 1 is     *)
(*   k-full, then rad(m)^k divides m                                         *)
(*   (ABC_APP_NPRODUCT_PRIMES_EXP_DIVIDES of ABC/abc_app_lib.ml), so         *)
(*   rad(m)^k <= m. The case k = 2 is ABC_APP_RADICAL_POWERFUL of            *)
(*   Extras/abc_app_restored.ml.                                             *)
(* - Consecutive numbers with small radicals                                 *)
(*   (ABC_APP_CONSECUTIVE_RADICALS). There is N such that n <= N whenever    *)
(*   rad(n)^k <= n and rad(n + 1)^l <= n + 1 with 1/k + 1/l < 1: one N for   *)
(*   all k and l. For then rad(n) <= (n + 1)^(1/k) and                       *)
(*   rad(n + 1) <= (n + 1)^(1/l) (ABC_APP_FC_ROOT of                         *)
(*   Extras/abc_app_fermat_catalan.ml), and 1/k + 1/l <= 5/6                 *)
(*   (ABC_APP_INV_PAIR of the same file), so that                            *)
(*     rad(n (n + 1)) <= rad(n) rad(n + 1) <= (n + 1)^(5/6)                  *)
(*   (ABC_APP_RADICAL_MUL_LE of Extras/abc_app_restored.ml). The abc         *)
(*   conjecture with the exponent 11/10, for 1 + n = n + 1, gives            *)
(*     n + 1 < C rad(n (n + 1))^(11/10) <= C (n + 1)^(11/12),                *)
(*   hence n + 1 <= C^12 (ABC_APP_BOUND of Extras/abc_app_restored.ml).      *)
(* - The theorems. If n is k-full and n + 1 is l-full, the first step gives  *)
(*   the two inequalities of the second. The case k = l = 3 is the theorem   *)
(*   on 3-full numbers.                                                      *)
(* ABC_APP_CONSECUTIVE_RADICALS serves Extras/abc_app_powerful_terms.ml as   *)
(* well, for the numbers x^n - 1 and x^n.                                    *)
(*                                                                           *)
(* ABC_APP_RADICAL_FULL uses the definition of the radical alone; the other  *)
(* three theorems use the abc conjecture.                                    *)
(*                                                                           *)
(* The file needs the proof of the abc conjecture with the library for its   *)
(* applications (ABC/abc_basic.ml: abc_radical, ABC_RADICAL_POS,             *)
(* FINITE_ABC_PRIME_FACTORS, IN_ABC_PRIME_FACTORS; ABC/abc_app_lib.ml:       *)
(* ABC_APP_COPRIME, ABC_APP_NPRODUCT_PRIMES_EXP_DIVIDES;                     *)
(* Extras/abc_app_restored.ml: ABC_APP_RADICAL_MUL_LE, ABC_APP_BOUND;        *)
(* Extras/abc_app_fermat_catalan.ml: ABC_APP_FC_ROOT, ABC_APP_INV_PAIR),     *)
(* and of HOL Light Library/prime.ml (prime, COPRIME_1) and                  *)
(* Multivariate/transcendentals.ml (the powers x rpow t of real numbers).    *)
(* Priority: num.                                                            *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_basic.ml";;
type_invention_error := false;;
needs "ABC/abc_app_lib.ml";;
type_invention_error := false;;
needs "Extras/abc_app_restored.ml";;
type_invention_error := false;;
needs "Extras/abc_app_fermat_catalan.ml";;
type_invention_error := false;;
needs "Library/prime.ml";;
type_invention_error := false;;
needs "Multivariate/transcendentals.ml";;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The radical of a k-full number.                                           *)
(* ------------------------------------------------------------------------- *)

(* rad(n)^k <= n for a k-full number n >= 1. ABC_APP_RADICAL_POWERFUL of     *)
(* Extras/abc_app_restored.ml is the case k = 2.                             *)

let ABC_APP_RADICAL_FULL = prove
 (`!n k. ~(n = 0) /\ (!p. prime p /\ p divides n ==> p EXP k divides n)
         ==> abc_radical n EXP k <= n`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC DIVIDES_LE_IMP THEN
  ASM_REWRITE_TAC[abc_radical] THEN
  MATCH_MP_TAC ABC_APP_NPRODUCT_PRIMES_EXP_DIVIDES THEN
  ASM_SIMP_TAC[FINITE_ABC_PRIME_FACTORS; IN_ABC_PRIME_FACTORS]);;

(* ------------------------------------------------------------------------- *)
(* Consecutive numbers with small radicals.                                  *)
(* ------------------------------------------------------------------------- *)

(* One bound N for all n with rad(n)^k <= n and rad(n + 1)^l <= n + 1,       *)
(* where 1/k + 1/l < 1: the abc conjecture for 1 + n = n + 1 with the        *)
(* exponent 11/10, and rad(n (n + 1)) <= (n + 1)^(5/6).                      *)

let ABC_APP_CONSECUTIVE_RADICALS = prove
 (`?N. !n k l. ~(k = 0) /\ ~(l = 0) /\ inv(&k) + inv(&l) < &1 /\
               abc_radical n EXP k <= n /\
               abc_radical(n + 1) EXP l <= n + 1
               ==> n <= N`,
  X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC
   (CONV_RULE REAL_RAT_REDUCE_CONV (SPEC `&1 / &10` ABC_APP_COPRIME)) THEN
  MP_TAC(SPEC `C rpow inv(&1 - &11 / &12)` REAL_ARCH_SIMPLE) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `k:num`; `l:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `0 < n` ASSUME_TAC THENL
   [TRANS_TAC LTE_TRANS `abc_radical n EXP k` THEN
    ASM_REWRITE_TAC[EXP_LT_0; GSYM LT_NZ; ABC_RADICAL_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `&(n + 1) <= C rpow inv(&1 - &11 / &12)` MP_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_ADD] THEN
    ASM_REAL_ARITH_TAC] THEN
  MATCH_MP_TAC ABC_APP_BOUND THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_LT; ARITH_RULE `0 < n + 1`] THEN
  CONJ_TAC THENL [CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`1`; `n:num`; `n + 1`]) THEN
  ASM_REWRITE_TAC[COPRIME_1; ARITH_RULE `0 < 1`; ARITH_RULE `1 + n = n + 1`;
                  MULT_CLAUSES] THEN
  MATCH_MP_TAC(REAL_ARITH `(r:real) <= s ==> x < r ==> x <= s`) THEN
  ASM_SIMP_TAC[REAL_LE_LMUL_EQ] THEN
  SUBGOAL_THEN `&11 / &12 = &5 / &6 * &11 / &10` SUBST1_TAC THENL
   [CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
  SIMP_TAC[GSYM RPOW_RPOW; REAL_POS] THEN
  MATCH_MP_TAC RPOW_LE2 THEN REWRITE_TAC[REAL_POS] THEN
  CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `&(n + 1) rpow (inv(&k) + inv(&l))` THEN
  CONJ_TAC THENL
   [SIMP_TAC[RPOW_ADD; REAL_OF_NUM_LT; ARITH_RULE `0 < n + 1`] THEN
    TRANS_TAC REAL_LE_TRANS `&(abc_radical n) * &(abc_radical(n + 1))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_LE; ABC_APP_RADICAL_MUL_LE];
      MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_POS] THEN
      CONJ_TAC THEN MATCH_MP_TAC ABC_APP_FC_ROOT THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
    MATCH_MP_TAC RPOW_MONO_LE THEN
    REWRITE_TAC[REAL_OF_NUM_LE; ARITH_RULE `1 <= n + 1`] THEN
    MP_TAC(SPECL [`k:num`; `l:num`] ABC_APP_INV_PAIR) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Consecutive k-full and l-full numbers; consecutive 3-full numbers.        *)
(* ------------------------------------------------------------------------- *)

(* If 1/k + 1/l < 1, only finitely many n >= 1 have n k-full and n + 1       *)
(* l-full: for such n the radicals satisfy the two inequalities above.       *)

let ABC_APP_CONSECUTIVE_FULL = prove
 (`!k l. ~(k = 0) /\ ~(l = 0) /\ inv(&k) + inv(&l) < &1
         ==> FINITE {n | 0 < n /\
                         (!p. prime p /\ p divides n ==> p EXP k divides n) /\
                         (!p. prime p /\ p divides n + 1
                              ==> p EXP l divides n + 1)}`,
  REPEAT STRIP_TAC THEN
  X_CHOOSE_TAC `N:num` ABC_APP_CONSECUTIVE_RADICALS THEN
  MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `0..N` THEN
  REWRITE_TAC[FINITE_NUMSEG; SUBSET; IN_NUMSEG; IN_ELIM_THM; LE_0] THEN
  X_GEN_TAC `n:num` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC [`k:num`; `l:num`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN MATCH_MP_TAC ABC_APP_RADICAL_FULL THEN
  ASM_REWRITE_TAC[GSYM LT_NZ; ARITH_RULE `0 < n + 1`]);;

(* The case k = l = 3, with the conditions on n and n + 1 written as one.    *)

let ABC_APP_CONSECUTIVE_THREEFULL = prove
 (`FINITE {n | 0 < n /\
               !i p. i <= 1 /\ prime p /\ p divides n + i
                     ==> p EXP 3 divides n + i}`,
  MP_TAC(SPECL [`3`; `3`] ABC_APP_CONSECUTIVE_FULL) THEN
  REWRITE_TAC[ARITH_EQ; REAL_RAT_REDUCE_CONV `inv(&3) + inv(&3) < &1`] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  MESON_TAC[ADD_CLAUSES; LE_0; LE_REFL]);;

prioritize_real();;
prioritize_num();;
