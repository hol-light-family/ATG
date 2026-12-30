(* ========================================================================= *)
(* The Liouville function: by the Riemann hypothesis, the sum of lambda(n)   *)
(* over the n <= x is O(x^(1/2 + e)) for every e > 0.                        *)
(*                                                                           *)
(*   LIOUVILLE_FUNCTION_BOUND                                                *)
(*     |- !e. &0 < e                                                         *)
(*            ==> ?C. !x. &1 <= x                                            *)
(*                        ==> abs(sum {n | 1 <= n /\ &n <= x}                *)
(*                                 (\n. -- &1 pow                            *)
(*                                      (nsum {p | prime p /\ p divides n}   *)
(*                                            (\p. index p n))))             *)
(*                            <= C * x rpow (&1 / &2 + e)                    *)
(*                                                                           *)
(*   LIOUVILLE_MULTIPLICATIVE_BOUND                                          *)
(*     |- !e. &0 < e                                                         *)
(*            ==> ?C. !f x. (!m n. 1 <= m /\ 1 <= n                          *)
(*                                 ==> f(m * n) = f m * f n) /\              *)
(*                          f 1 = &1 /\                                      *)
(*                          (!p. prime p ==> f p = -- &1) /\                 *)
(*                          &1 <= x                                          *)
(*                          ==> abs(sum {n | 1 <= n /\ &n <= x} f)           *)
(*                              <= C * x rpow (&1 / &2 + e)                  *)
(*                                                                           *)
(* In the usual notation: the Liouville function is                          *)
(*                                                                           *)
(*   lambda(n) = (-1)^Omega(n),                                              *)
(*                                                                           *)
(* where Omega(n) is the number of the prime factors of n counted with       *)
(* multiplicity, the sum of the exponents in the factorization of n into     *)
(* primes; so lambda(12) = -1, as 12 = 2 * 2 * 3. For every e > 0 there is   *)
(* a constant C such that the sum of lambda(n) over the positive numbers     *)
(* n <= x is at most C x^(1/2 + e) in absolute value, for every real         *)
(* x >= 1. The function lambda is completely multiplicative,                 *)
(* lambda(m n) = lambda(m) lambda(n), with lambda(1) = 1 and lambda(p) = -1  *)
(* at every prime p, and it is the only function on the positive numbers     *)
(* with these three properties. The second statement is the bound for any    *)
(* function f that has them, with a constant that does not depend on f: it   *)
(* says what the function is without the sum of the exponents, and it is     *)
(* what the proof gives. The first statement is its case for the function    *)
(* written out.                                                              *)
(*                                                                           *)
(* Like the bound for the Mertens function M(x), the sum of the Moebius      *)
(* function mu over the n <= x (MERTENS_FUNCTION_BOUND of                    *)
(* Extras/mertens_function.ml, with the sources there), the estimate is      *)
(* equivalent to the Riemann hypothesis: the Dirichlet series of lambda is   *)
(* zeta(2s) / zeta(s) (E. C. Titchmarsh, The theory of the Riemann           *)
(* zeta-function, chapter I), and if its coefficient sums are                *)
(* O(x^(1/2 + e)) for every e > 0, the series converges for Re s > 1/2, so   *)
(* that zeta has no zero there. The question whether                         *)
(* lambda(1) + ... + lambda(n) <= 0 for all n >= 2, which would imply the    *)
(* Riemann hypothesis, is G. Polya's ("Verschiedene Bemerkungen zur          *)
(* Zahlentheorie", Jahresbericht der Deutschen Mathematiker-Vereinigung 28   *)
(* (1919), 31-40); C. B. Haselgrove showed that the answer is no ("A         *)
(* disproof of a conjecture of Polya", Mathematika 5 (1958), 141-145).       *)
(* Here the hypothesis is the theorem RH_MAIN_RIEMANN_HYPOTHESIS of          *)
(* RH/riemann_hypothesis.ml; it enters through MERTENS_FUNCTION_BOUND only,  *)
(* and the statements have no hypothesis. In them:                           *)
(*                                                                           *)
(* - index p n (Library/prime.ml of HOL Light) is the exponent of p in n,    *)
(*   the largest k such that p^k divides n, for p > 1 and n > 0. So          *)
(*   nsum {p | prime p /\ p divides n} (\p. index p n), the sum of the       *)
(*   exponents over the primes that divide n, is Omega(n), and -- &1 pow k   *)
(*   is (-1)^k.                                                              *)
(* - sum {n | 1 <= n /\ &n <= x} f is the sum of f(n) over the natural       *)
(*   numbers n with 1 <= n <= x; & embeds the natural numbers in the real    *)
(*   numbers, and x rpow y is x^y for real x > 0 and y                       *)
(*   (Multivariate/transcendentals.ml).                                      *)
(* - In the second statement f is any function from the natural numbers to   *)
(*   the real numbers. The product rule is asked for m, n >= 1 only, and     *)
(*   nothing is asked of f(0), which is in none of the sums. (The function   *)
(*   written out is 1 at 0, as index p 0 = 0, so that the product rule       *)
(*   fails for m = 0.)                                                       *)
(* - The constant C depends on e only.                                       *)
(*                                                                           *)
(* The route is elementary on top of the bound for M(x). Let f be as in the  *)
(* second statement.                                                         *)
(* - Every n >= 1 is m r^2 with m squarefree and r >= 1                      *)
(*   (SQUAREFREE_DECOMPOSITION of Library/pocklington.ml), in one way only   *)
(*   (LVF_SQUAREFREE_DECOMPOSITION_UNIQUE): for a prime p the exponent of p  *)
(*   in m r^2 is that of m, which is 0 or 1, plus twice that of r, and so    *)
(*   determines both.                                                        *)
(* - f(m r^2) = mu(m) for m squarefree and r >= 1 (LVF_SQUAREFREE_PART): by  *)
(*   induction over the prime factors, f(n)^2 = 1 for n >= 1 and             *)
(*   f(n) = mu(n) for squarefree n, as f(p n) = -f(n) for a prime p, and     *)
(*   mu(p n) = -mu(n) if p n is squarefree (MOBIUS_MULT and MOBIUS_PRIME of  *)
(*   Library/multiplicative.ml).                                             *)
(* - So the sum of f(n) over the n <= x is the sum of mu(m) over the pairs   *)
(*   (r, m) with r >= 1, m squarefree and m r^2 <= x. As mu is 0 off the     *)
(*   squarefree numbers, this is the sum of M(x / r^2) over the r >= 1 with  *)
(*   r^2 <= x (LVF_SUM_MERTENS).                                             *)
(* - Given e > 0 let |M(y)| <= C y^(1/2 + e) for y >= 1. Then                *)
(*   |M(x / r^2)| <= C x^(1/2 + e) r^(-(1 + 2 e)), and the sum of the        *)
(*   r^(-(1 + 2 e)) over a finite set of numbers r >= 1 is at most           *)
(*   1 + 1/(2 e) (LVF_SUM_RPOW, from SUM_RPOW_TAIL of Sieve/dseries.ml).     *)
(*   This is LIOUVILLE_MULTIPLICATIVE_BOUND, with the constant               *)
(*   C (1 + 1/(2 e)).                                                        *)
(* - The function written out is such an f: the sum of the exponents is      *)
(*   additive on the positive numbers (LVF_EXPONENT_SUM_MUL, from INDEX_MUL  *)
(*   of Library/prime.ml), it is 0 at 1 and 1 at a prime.                    *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   LVF_SQUAREFREE_DECOMPOSITION_UNIQUE                                     *)
(*                          m r^2 with m squarefree and r >= 1 determines    *)
(*                          m and r                                          *)
(*   LVF_SQUAREFREE_PART    f(m r^2) = mu(m) for m squarefree and r >= 1     *)
(*   LVF_FINITE_SQUARES     the r >= 1 with r^2 <= x are finitely many       *)
(*   LVF_SUM_MERTENS        the sum of f(n) over the n <= x is the sum of    *)
(*                          M(x / r^2) over the r >= 1 with r^2 <= x         *)
(*   LVF_SUM_RPOW           the sum of n^(-(1 + e)) over a finite set of     *)
(*                          positive numbers is at most 1 + 1/e              *)
(*   LVF_EXPONENT_SUM_MUL   the sum of the exponents of m n is that of m     *)
(*                          plus that of n, for m, n >= 1                    *)
(*                                                                           *)
(* Needs: Extras/mertens_function.ml (MERTENS_FUNCTION_BOUND). Of HOL Light: *)
(* Library/prime.ml (prime, index, INDEX_MUL, INDEX_EXP, INDEX_1,            *)
(* INDEX_REFL, INDEX_ZERO, EQ_INDEX, PRIME_FACTOR_INDUCT,                    *)
(* FINITE_PRIME_FACTORS, DIVIDES_PRIME_PRIME, DIVIDES_LMUL, DIVIDES_RMUL,    *)
(* PRIME_GE_2, PRIME_IMP_NZ), Library/pocklington.ml (squarefree,            *)
(* SQUAREFREE_DECOMPOSITION, SQUAREFREE_PRIME_INDEX, SQUAREFREE_MUL,         *)
(* SQUAREFREE_IMP_NZ, SQUAREFREE_0), Library/multiplicative.ml (mobius,      *)
(* MOBIUS_MULT, MOBIUS_PRIME, MOBIUS_1), Sieve/nt.ml                         *)
(* (FINITE_NUM_RANGE_LE), Sieve/dseries.ml (SUM_RPOW_TAIL) and               *)
(* Multivariate/transcendentals.ml (rpow, RPOW_DIV, RPOW_RPOW, RPOW_POW,     *)
(* RPOW_NEG, RPOW_ONE, RPOW_POS_LE), with the sums over finite sets of the   *)
(* core (SUM_EQ_GENERAL, SUM_SUM_PRODUCT, SUM_RESTRICT_SET,                  *)
(* SUM_SUBSET_SIMPLE, SUM_ABS_LE, NSUM_SUPERSET). The load of                *)
(* Extras/mertens_function.ml reads all of these files.                      *)
(* Priority: num.                                                            *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/mertens_function.ml";;
type_invention_error := false;;
needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/multiplicative.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Sieve/nt.ml";;
needs "Sieve/dseries.ml";;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* LVF_SQUAREFREE_DECOMPOSITION_UNIQUE: a number is m r^2 with m squarefree  *)
(* and r >= 1 in one way at most. (That every number is so is                *)
(* SQUAREFREE_DECOMPOSITION of the library.) Let m r^2 = m' r'^2 with m and  *)
(* m' squarefree and r >= 1. As m is not 0, the number is not 0, and so r'   *)
(* is not 0. For a prime p the exponents of p satisfy                        *)
(*     index p m + 2 index p r = index p m' + 2 index p r'                   *)
(* (INDEX_MUL, INDEX_EXP), and those of m and m' are at most 1               *)
(* (SQUAREFREE_PRIME_INDEX): so they are equal, both being the parity of     *)
(* the common value, and then those of r and r' are equal. Numbers other     *)
(* than 0 with the same exponent at every prime are equal (EQ_INDEX).        *)
(* Without r >= 1 this fails: 2 * 0^2 = 3 * 0^2.                             *)
(* ------------------------------------------------------------------------- *)

let LVF_SQUAREFREE_DECOMPOSITION_UNIQUE = prove
 (`!m r m' r'. squarefree m /\ squarefree m' /\ 1 <= r /\
               m * r EXP 2 = m' * r' EXP 2
               ==> m = m' /\ r = r'`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[SQUAREFREE_PRIME_INDEX; ARITH_RULE `1 <= r <=> ~(r = 0)`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o AP_TERM `\n:num. n = 0`) THEN
  REWRITE_TAC[MULT_EQ_0; EXP_EQ_0; ARITH] THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  ONCE_REWRITE_TAC[EQ_INDEX] THEN ASM_REWRITE_TAC[AND_FORALL_THM] THEN
  X_GEN_TAC `p:num` THEN ASM_CASES_TAC `prime p` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `index p` o check (is_eq o concl)) THEN
  ASM_SIMP_TAC[INDEX_MUL; INDEX_EXP; EXP_EQ_0] THEN ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* LVF_SQUAREFREE_PART: let f be completely multiplicative on the positive   *)
(* numbers with f(1) = 1 and f(p) = -1 at every prime p. Then                *)
(* f(m r^2) = mu(m) for m squarefree and r >= 1. First, by induction over    *)
(* the prime factors (PRIME_FACTOR_INDUCT): f(n)^2 = 1 for n >= 1, and       *)
(* f(n) = mu(n) for squarefree n. Both hold at 1. In the step from n to      *)
(* p n, with p prime, f(p n) = f(p) f(n) = -f(n), so f(p n)^2 = f(n)^2; and  *)
(* if p n is squarefree, then p is prime to n and n is squarefree            *)
(* (SQUAREFREE_MUL), so that mu(p n) = mu(p) mu(n) = -mu(n) (MOBIUS_MULT,    *)
(* MOBIUS_PRIME). Then f(m r^2) = f(m) f(r)^2 = mu(m).                       *)
(* ------------------------------------------------------------------------- *)

let LVF_SQUAREFREE_PART = prove
 (`!f. (!m n. 1 <= m /\ 1 <= n ==> f(m * n) = f m * f n) /\ f 1 = &1 /\
       (!p. prime p ==> f p = -- &1)
       ==> !m r. squarefree m /\ 1 <= r ==> f(m * r EXP 2) = mobius m`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n. (1 <= n ==> f n pow 2 = &1) /\ (squarefree n ==> f n = mobius n)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC PRIME_FACTOR_INDUCT THEN
    ASM_REWRITE_TAC[SQUAREFREE_0; MOBIUS_1; ARITH; REAL_POW_ONE] THEN
    MAP_EVERY X_GEN_TAC [`p:num`; `n:num`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[LE_1; PRIME_IMP_NZ; SQUAREFREE_MUL; MOBIUS_MULT;
                 MOBIUS_PRIME; IMP_CONJ; REAL_MUL_LNEG; REAL_MUL_LID;
                 REAL_POW_NEG; ARITH];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SQUAREFREE_IMP_NZ) THEN
  ASM_SIMP_TAC[LE_1; EXP_2; MULT_EQ_0; GSYM REAL_POW_2; REAL_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* LVF_FINITE_SQUARES: the r >= 1 with r^2 <= x are finitely many. They are  *)
(* among the r >= 1 with r <= x (FINITE_NUM_RANGE_LE of Sieve/nt.ml), as     *)
(* r <= r^2.                                                                 *)
(* ------------------------------------------------------------------------- *)

let LVF_FINITE_SQUARES = prove
 (`!x. FINITE {r | 1 <= r /\ &r pow 2 <= x}`,
  GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{d | 1 <= d /\ &d <= x}` THEN
  REWRITE_TAC[FINITE_NUM_RANGE_LE; SUBSET; IN_ELIM_THM] THEN
  X_GEN_TAC `r:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  TRANS_TAC REAL_LE_TRANS `&r pow 2` THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LE; EXP_2; LE_SQUARE_REFL]);;

(* ------------------------------------------------------------------------- *)
(* LVF_SUM_MERTENS: for f as above, the sum of f(n) over the n <= x is the   *)
(* sum of M(x / r^2) over the r >= 1 with r^2 <= x, where M(y) is the sum    *)
(* of mu(m) over the m <= y. As mu is 0 off the squarefree numbers           *)
(* (mobius), the m of the inner sums may be taken squarefree, and the right  *)
(* side is the sum of mu(m) over the pairs (r, m) with r >= 1, r^2 <= x,     *)
(* m >= 1, m <= x / r^2 and m squarefree (SUM_SUM_PRODUCT). For r >= 1 and   *)
(* m squarefree, so that m >= 1, the other three conditions say that         *)
(* m r^2 <= x: here r^2 <= m r^2. The map (r, m) |-> m r^2 is one to one     *)
(* from these pairs onto the n >= 1 with n <= x: such an n is m r^2 with m   *)
(* squarefree (SQUAREFREE_DECOMPOSITION), where r >= 1 as n is not 0, in     *)
(* one way only (LVF_SQUAREFREE_DECOMPOSITION_UNIQUE). And                   *)
(* f(m r^2) = mu(m) (LVF_SQUAREFREE_PART). So the two sums are equal         *)
(* (SUM_EQ_GENERAL).                                                         *)
(* ------------------------------------------------------------------------- *)

let LVF_SUM_MERTENS = prove
 (`!f x. (!m n. 1 <= m /\ 1 <= n ==> f(m * n) = f m * f n) /\ f 1 = &1 /\
         (!p. prime p ==> f p = -- &1)
         ==> sum {n | 1 <= n /\ &n <= x} f =
             sum {r | 1 <= r /\ &r pow 2 <= x}
                 (\r. sum {m | 1 <= m /\ &m <= x / &r pow 2} mobius)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `f:num->real` LVF_SQUAREFREE_PART) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `mobius = \m. if squarefree m then mobius m else &0`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; mobius] THEN MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM SUM_RESTRICT_SET] THEN
  SIMP_TAC[SUM_SUM_PRODUCT; FINITE_RESTRICT; FINITE_NUM_RANGE_LE;
           LVF_FINITE_SQUARES] THEN
  SUBGOAL_THEN
   `!r m. (1 <= r /\ &r pow 2 <= x) /\
          (1 <= m /\ &m <= x / &r pow 2) /\ squarefree m <=>
          1 <= r /\ squarefree m /\ &(m * r EXP 2) <= x`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN ASM_CASES_TAC `1 <= r` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `squarefree m` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP SQUAREFREE_IMP_NZ) THEN
    MP_TAC(SPECL [`&1`; `&m`; `&r pow 2`] REAL_LE_RMUL) THEN
    ASM_SIMP_TAC[LE_1; REAL_LE_RDIV_EQ; REAL_POW_LT; REAL_OF_NUM_LT;
                 REAL_OF_NUM_LE; REAL_LE_POW_2; GSYM REAL_OF_NUM_MUL;
                 GSYM REAL_OF_NUM_POW] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC SUM_EQ_GENERAL THEN
  EXISTS_TAC `\(r:num,m:num). m * r EXP 2` THEN
  ASM_REWRITE_TAC[EXISTS_UNIQUE_THM; FORALL_PAIR_THM; EXISTS_PAIR_THM;
                  IN_ELIM_PAIR_THM; IN_ELIM_THM; PAIR_EQ] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN STRIP_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[SQUAREFREE_DECOMPOSITION; MULT_EQ_0; EXP_EQ_0];
      MESON_TAC[LVF_SQUAREFREE_DECOMPOSITION_UNIQUE]];
    ASM_SMT_TAC[SQUAREFREE_IMP_NZ; MULT_EQ_0; EXP_EQ_0]]);;

(* ------------------------------------------------------------------------- *)
(* LVF_SUM_RPOW: for e > 0 the sum of n^(-(1 + e)) over a finite set of      *)
(* positive numbers is at most 1 + 1/e. The set lies in 1..N for some N      *)
(* (num_FINITE), and the terms are not negative, so the sum is at most that  *)
(* over 1..N. There the term of n = 1 is 1, and the others add up to at      *)
(* most 1/e (SUM_RPOW_TAIL of Sieve/dseries.ml).                             *)
(* ------------------------------------------------------------------------- *)

let LVF_SUM_RPOW = prove
 (`!s e. FINITE s /\ (!n. n IN s ==> 1 <= n) /\ &0 < e
         ==> sum s (\n. &n rpow (--(e + &1))) <= &1 + inv e`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `N:num` o GEN_REWRITE_RULE I [num_FINITE]) THEN
  TRANS_TAC REAL_LE_TRANS `sum (1..N) (\n. &n rpow (--(e + &1)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; SUBSET; IN_NUMSEG; RPOW_POS_LE; REAL_POS];
    ASM_CASES_TAC `N = 0` THENL
     [ASM_SIMP_TAC[SUM_CLAUSES_NUMSEG; ARITH_EQ; REAL_LE_ADD; REAL_POS;
                   REAL_LE_INV_EQ; REAL_LT_IMP_LE];
      MP_TAC(SPECL [`1`; `N:num`; `e:real`] SUM_RPOW_TAIL) THEN
      ASM_SIMP_TAC[SUM_CLAUSES_LEFT; LE_1; LE_REFL; RPOW_ONE; real_div;
                   REAL_MUL_LID] THEN
      REAL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* LVF_EXPONENT_SUM_MUL: the sum of the exponents of the primes, the number  *)
(* of the prime factors counted with multiplicity, is additive on the        *)
(* positive numbers. For m, n >= 1 and a prime p the exponent of p in m n    *)
(* is the sum of those in m and in n (INDEX_MUL), and the sum of the         *)
(* exponents in m over the primes that divide m n is the sum over the        *)
(* primes that divide m: the others have the exponent 0 (INDEX_ZERO,         *)
(* NSUM_SUPERSET). The same for n.                                           *)
(* ------------------------------------------------------------------------- *)

let LVF_EXPONENT_SUM_MUL = prove
 (`!m n. 1 <= m /\ 1 <= n
         ==> nsum {p | prime p /\ p divides m * n} (\p. index p (m * n)) =
             nsum {p | prime p /\ p divides m} (\p. index p m) +
             nsum {p | prime p /\ p divides n} (\p. index p n)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `nsum {p | prime p /\ p divides m * n} (\p. index p m + index p n)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NSUM_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM; INDEX_MUL; LE_1];
    ASM_SIMP_TAC[NSUM_ADD; FINITE_PRIME_FACTORS; MULT_EQ_0; LE_1] THEN
    BINOP_TAC THEN MATCH_MP_TAC NSUM_SUPERSET THEN
    SIMP_TAC[SUBSET; IN_ELIM_THM; DIVIDES_RMUL; DIVIDES_LMUL] THEN
    MESON_TAC[INDEX_ZERO]]);;

(* ------------------------------------------------------------------------- *)
(* The theorem for a function described by its properties. Given e > 0 let   *)
(* C be such that |M(y)| <= C y^(1/2 + e) for y >= 1                         *)
(* (MERTENS_FUNCTION_BOUND). Let x >= 1. By LVF_SUM_MERTENS the sum of f(n)  *)
(* over the n <= x is the sum of M(x / r^2) over the r >= 1 with r^2 <= x.   *)
(* For such r, x / r^2 >= 1, and                                             *)
(*     (x / r^2)^(1/2 + e) = x^(1/2 + e) r^(-(2 e + 1)),                     *)
(* so the sum is at most C x^(1/2 + e) times the sum of the r^(-(2 e + 1))   *)
(* in absolute value. This last sum is at most 1 + 1/(2 e) (LVF_SUM_RPOW),   *)
(* and C x^(1/2 + e) >= 0, as it is a bound for |M(x)|.                      *)
(* ------------------------------------------------------------------------- *)

let LIOUVILLE_MULTIPLICATIVE_BOUND = prove
 (`!e. &0 < e
       ==> ?C. !f x. (!m n. 1 <= m /\ 1 <= n ==> f(m * n) = f m * f n) /\
                     f 1 = &1 /\
                     (!p. prime p ==> f p = -- &1) /\
                     &1 <= x
                     ==> abs(sum {n | 1 <= n /\ &n <= x} f)
                         <= C * x rpow (&1 / &2 + e)`,
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `C:real` o MATCH_MP MERTENS_FUNCTION_BOUND) THEN
  EXISTS_TAC `C * (&1 + inv(&2 * e))` THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`f:num->real`; `x:real`] LVF_SUM_MERTENS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `sum {r | 1 <= r /\ &r pow 2 <= x}
        (\r. (C * x rpow (&1 / &2 + e)) * &r rpow (--(&2 * e + &1)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_ABS_LE THEN
    REWRITE_TAC[LVF_FINITE_SQUARES; IN_ELIM_THM] THEN
    X_GEN_TAC `r:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x / &r pow 2`) THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_POW_LT; REAL_OF_NUM_LT; LE_1;
                 REAL_MUL_LID] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[GSYM REAL_MUL_ASSOC; RPOW_DIV; real_div; RPOW_NEG] THEN
    REPEAT AP_TERM_TAC THEN
    SIMP_TAC[GSYM RPOW_POW; RPOW_RPOW; REAL_POS] THEN AP_TERM_TAC THEN
    REAL_ARITH_TAC;
    REWRITE_TAC[SUM_LMUL] THEN
    GEN_REWRITE_TAC RAND_CONV
     [REAL_ARITH `(C * k) * X:real = (C * X) * k`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `x:real`) THEN ASM_REWRITE_TAC[] THEN
      REAL_ARITH_TAC;
      MATCH_MP_TAC LVF_SUM_RPOW THEN
      SIMP_TAC[LVF_FINITE_SQUARES; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The theorem for the function written out, lambda(n) = (-1)^Omega(n) with  *)
(* Omega(n) the sum of the exponents index p n over the primes p that        *)
(* divide n. It has the three properties: Omega is additive on the positive  *)
(* numbers (LVF_EXPONENT_SUM_MUL); the exponents in 1 are 0 (INDEX_1), so    *)
(* Omega(1) = 0; and the only prime that divides a prime p is p, with the    *)
(* exponent 1 (DIVIDES_PRIME_PRIME, INDEX_REFL), so Omega(p) = 1.            *)
(* ------------------------------------------------------------------------- *)

let LIOUVILLE_FUNCTION_BOUND = prove
 (`!e. &0 < e
       ==> ?C. !x. &1 <= x
                   ==> abs(sum {n | 1 <= n /\ &n <= x}
                            (\n. -- &1 pow
                                 (nsum {p | prime p /\ p divides n}
                                       (\p. index p n))))
                       <= C * x rpow (&1 / &2 + e)`,
  GEN_TAC THEN DISCH_THEN(X_CHOOSE_TAC `C:real` o
    MATCH_MP LIOUVILLE_MULTIPLICATIVE_BOUND) THEN
  EXISTS_TAC `C:real` THEN X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[LVF_EXPONENT_SUM_MUL; REAL_POW_ADD; INDEX_1; NSUM_0;
               real_pow] THEN
  X_GEN_TAC `p:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `{q | prime q /\ q divides p} = {p}` SUBST1_TAC THENL
   [ASM SET_TAC[DIVIDES_PRIME_PRIME]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  ASM_SIMP_TAC[NSUM_SING; INDEX_REFL; ARITH_RULE `2 <= p ==> ~(p <= 1)`;
               REAL_POW_1]);;

prioritize_real();;
prioritize_num();;
