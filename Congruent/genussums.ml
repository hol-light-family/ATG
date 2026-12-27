(* ========================================================================= *)
(* The genus sums of Y. Tian, X. Yuan and S. Zhang, "Genus periods, genus    *)
(* points and congruent number problem", Asian J. Math. 21 (2017): the sum   *)
(* over the factorizations of a number into factors congruent to 1 modulo 8, *)
(* and the recursion for the parity of the genus sum of a number congruent   *)
(* to 7 modulo 8.                                                            *)
(*                                                                           *)
(* tyz1_genus_sum g d is the sum, over the finite sets s of numbers greater  *)
(* than 1 and congruent to 1 modulo 8 with product d, of the products of     *)
(* the g(x), x in s; for the genus class number g and d = 1 (mod 8) it is    *)
(* the sum of Theorem 1.1 of the paper. tyz7_genus_sum g D (Elliptic/        *)
(* tyzgenus7.ml) is the sum, over the factorizations D = d0 d1 ... dr with   *)
(* d0 = 7 and d1, ..., dr = 1 modulo 8, where d1, ..., dr are greater than   *)
(* 1 and unordered, of the products g(d0) g(d1) ... g(dr).                   *)
(*                                                                           *)
(* - tyz1_genus_sum g d is 0 unless d = 1 (mod 8) (TYZ1_GENUS_SUM_SUPPORT),  *)
(*   and tyz1_genus_sum g 1 = 1 (TYZ1_GENUS_SUM_1).                          *)
(* - Sorting the factorizations of D by the factor d0                        *)
(*   (TYZ7_GENUS_SUM_DIVISORS): for D > 0,                                   *)
(*     tyz7_genus_sum g D =                                                  *)
(*     sum over d | D, d = 7 (mod 8), of g(d) tyz1_genus_sum g (D / d).      *)
(* - For squarefree m > 1 the sum, over the divisors a of m with 1 < a < m,  *)
(*   of tyz1_genus_sum g a * tyz1_genus_sum g (m / a) is even: a -> m / a    *)
(*   is an involution without fixed point that preserves the summand         *)
(*   (TYZ1_GENUS_SUM_SPLIT_EVEN).                                            *)
(* - The recursion (TYZ7_GENUS_SUM_RECURSION): for squarefree N = 7 (mod 8)  *)
(*   and numbers l(d) of the parity of tyz1_genus_sum g d, modulo 2,         *)
(*     tyz7_genus_sum g N =                                                  *)
(*     g(N) + sum over d | N, d = 1 (mod 8), d > 1, of                       *)
(*            l(d) tyz7_genus_sum g (N / d).                                 *)
(*   This is the parity count in the induction on the divisors of N that     *)
(*   proves the genus criterion for congruent numbers N = 7 (mod 8).         *)
(* ========================================================================= *)

needs "Elliptic/tyzgenus.ml";;
needs "Elliptic/tyzgenus7.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The genus sum over the unordered factorizations into factors that are     *)
(* greater than 1 and congruent to 1 modulo 8.                               *)
(* ------------------------------------------------------------------------- *)

let tyz1_genus_sum = new_definition
 `tyz1_genus_sum (g:num->num) (d:num) =
        nsum {s | FINITE s /\
                  (!x. x IN s ==> 1 < x /\ (x == 1) (mod 8)) /\
                  nproduct s (\x. x) = d}
             (\s. nproduct s g)`;;

(* ------------------------------------------------------------------------- *)
(* Finite sums and products: a product of numbers congruent to 1 is          *)
(* congruent to 1; the parity of a sum depends only on the parities of its   *)
(* terms; a sum is even if an involution without fixed point of the index    *)
(* set preserves the summand.                                                *)
(* ------------------------------------------------------------------------- *)

let GSM_NPRODUCT_CONG_1 = prove
 (`!(f:A->num) n s.
        FINITE s /\ (!x. x IN s ==> (f x == 1) (mod n))
        ==> (nproduct s f == 1) (mod n)`,
  ASM_SMT_TAC[CONG_NPRODUCT; NPRODUCT_ONE]);;

let GSM_NSUM_PARITY = prove
 (`!(f:A->num) g s.
        FINITE s /\ (!x. x IN s ==> (ODD(f x) <=> ODD(g x)))
        ==> (ODD(nsum s f) <=> ODD(nsum s g))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TZG_ODD_NSUM] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_MESON_TAC[]);;

let GSM_NSUM_INVOLUTION_EVEN = prove
 (`!(f:A->num) p s.
        FINITE s /\
        (!x. x IN s
             ==> p x IN s /\ ~(p x = x) /\ p(p x) = x /\ f(p x) = f x)
        ==> EVEN(nsum s f)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM NOT_ODD; TZG_ODD_NSUM] THEN
  REWRITE_TAC[NOT_ODD] THEN
  MATCH_MP_TAC INVOLUTION_EVEN_NOFIXPOINTS THEN
  EXISTS_TAC `p:A->A` THEN
  ASM_SIMP_TAC[FINITE_RESTRICT; IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* Divisors of a nonzero number and their cofactors.                         *)
(* ------------------------------------------------------------------------- *)

let GSM_FINITE_DIVISORS = prove
 (`!P n. ~(n = 0) ==> FINITE {d | d divides n /\ P d}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  ASM_SMT_TAC[FINITE_DIVISORS]);;

let GSM_MUL_EQ_DIV = prove
 (`!n d p. ~(n = 0) ==> (d * p = n <=> d divides n /\ p = n DIV d)`,
  ASM_SMT_TAC[DIV_MULT; DIVIDES_DIV_MULT]);;

let GSM_DIV_NZ = prove
 (`!n d. ~(n = 0) /\ d divides n ==> ~(n DIV d = 0)`,
  ASM_SMT_TAC[divides; DIV_MULT]);;

let GSM_DIV_GT_1 = prove
 (`!n d. ~(n = 0) /\ d divides n ==> (1 < n DIV d <=> ~(d = n))`,
  ASM_SMT_TAC[divides; DIV_MULT]);;

(* ------------------------------------------------------------------------- *)
(* The index set of tyz1_genus_sum. A nonzero number is the product of only  *)
(* finitely many finite sets of numbers, since the members of such a set     *)
(* divide it; the only set of numbers greater than 1 with product 1 is the   *)
(* empty set; a product of numbers congruent to 1 modulo 8 is congruent to   *)
(* 1 modulo 8.                                                               *)
(* ------------------------------------------------------------------------- *)

let GSM_FACTORIZATIONS_FINITE = prove
 (`!n. ~(n = 0) ==> FINITE {s | FINITE s /\ nproduct s (\x. x) = n}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{s | s SUBSET {x | x divides n}}` THEN
  ASM_SMT_TAC[FINITE_POWERSET; FINITE_DIVISORS; TZG_DIVIDES_NPRODUCT]);;

let GSM_INDEX_FINITE = prove
 (`!d. ~(d = 0)
       ==> FINITE {s | FINITE s /\
                       (!x. x IN s ==> 1 < x /\ (x == 1) (mod 8)) /\
                       nproduct s (\x. x) = d}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  ASM_SMT_TAC[GSM_FACTORIZATIONS_FINITE]);;

let GSM_INDEX_1 = prove
 (`{s | FINITE s /\
        (!x. x IN s ==> 1 < x /\ (x == 1) (mod 8)) /\
        nproduct s (\x. x) = 1} = {{}}`,
  ASM_SMT_TAC[TZG_DIVIDES_NPRODUCT; DIVIDES_ONE;
    FINITE_EMPTY; NPRODUCT_CLAUSES]);;

let TYZ1_GENUS_SUM_1 = prove
 (`!g. tyz1_genus_sum g 1 = 1`,
  REWRITE_TAC[tyz1_genus_sum; GSM_INDEX_1; NSUM_SING; NPRODUCT_CLAUSES]);;

let TYZ1_GENUS_SUM_SUPPORT = prove
 (`!g d. ~(tyz1_genus_sum g d = 0) ==> (d == 1) (mod 8)`,
  ASM_SMT_TAC[tyz1_genus_sum; NSUM_EQ_0; GSM_NPRODUCT_CONG_1]);;

(* ------------------------------------------------------------------------- *)
(* The genus sum of D as a sum over the divisors d = 7 (mod 8) of D: a       *)
(* factorization D = d0 d1 ... dr is the factor d0 together with a           *)
(* factorization of D / d0.                                                  *)
(* ------------------------------------------------------------------------- *)

let TYZ7_GENUS_SUM_DIVISORS = prove
 (`!g D. ~(D = 0)
        ==> tyz7_genus_sum g D =
            nsum {d | d divides D /\ (d == 7) (mod 8)}
                 (\d. g d * tyz1_genus_sum g (D DIV d))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tyz7_genus_sum; tyz1_genus_sum;
    GSYM NSUM_LMUL] THEN
  MP_TAC(ISPECL
   [`{d | d divides D /\ (d == 7) (mod 8)}`;
    `\d. {s | FINITE s /\
              (!x. x IN s ==> 1 < x /\ (x == 1) (mod 8)) /\
              nproduct s (\x. x) = D DIV d}`;
    `\(d:num) (s:num->bool). (g:num->num) d * nproduct s g`]
   NSUM_NSUM_PRODUCT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[GSM_FINITE_DIVISORS] THEN
    ASM_SMT_TAC[GSM_INDEX_FINITE; GSM_DIV_NZ];
    DISCH_THEN SUBST1_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[GSM_MUL_EQ_DIV]);;

(* ------------------------------------------------------------------------- *)
(* Splitting a squarefree m > 1 into two factors. The map a -> m / a is an   *)
(* involution of the divisors a with 1 < a < m; it has no fixed point, as m  *)
(* is not a square, and it exchanges the two factors of the summand. So the  *)
(* sum over all divisors d > 1 of m of the products tyz1_genus_sum g d *     *)
(* tyz1_genus_sum g (m / d) has the parity of its term d = m, which is       *)
(* tyz1_genus_sum g m; the terms with d not congruent to 1 modulo 8 vanish.  *)
(* ------------------------------------------------------------------------- *)

let TYZ1_GENUS_SUM_SPLIT_EVEN = prove
 (`!g m. squarefree m /\ 1 < m
        ==> EVEN(nsum {a | a divides m /\ 1 < a /\ a < m}
                      (\a. tyz1_genus_sum g a * tyz1_genus_sum g (m DIV a)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC GSM_NSUM_INVOLUTION_EVEN THEN
  EXISTS_TAC `\a:num. m DIV a` THEN REWRITE_TAC[IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GSM_FINITE_DIVISORS THEN ASM_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `a:num` THEN
  REWRITE_TAC[divides; IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `b:num` THEN DISCH_THEN SUBST_ALL_TAC THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `~(a = 0) /\ ~(b = 0)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a * b) DIV a = b /\ (a * b) DIV b = a`
   (CONJUNCTS_THEN SUBST1_TAC)
  THENL [ASM_MESON_TAC[DIV_MULT; MULT_SYM]; ALL_TAC] THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [EXISTS_TAC `a:num` THEN MATCH_ACCEPT_TAC MULT_SYM;
    ASM_SMT_TAC[LT_MULT_LCANCEL];
    GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `b = 1 * b`] THEN
    ASM_REWRITE_TAC[LT_MULT_RCANCEL];
    ASM_SMT_TAC[squarefree; DIVIDES_REFL];
    MATCH_ACCEPT_TAC MULT_SYM]);;

let GSM_SPLIT_ODD = prove
 (`!g n. squarefree n
         ==> (ODD(nsum {d | d divides n /\ (d == 1) (mod 8) /\ 1 < d}
                       (\d. tyz1_genus_sum g d *
                            tyz1_genus_sum g (n DIV d))) <=>
              1 < n /\ ODD(tyz1_genus_sum g n))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SQUAREFREE_IMP_NZ) THEN
  ASM_CASES_TAC `n = 1` THENL
   [ASM_REWRITE_TAC[DIVIDES_ONE; LT_REFL] THEN
    SUBGOAL_THEN `{d | d = 1 /\ (d == 1) (mod 8) /\ 1 < d} = {}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
      MESON_TAC[LT_REFL];
      REWRITE_TAC[NSUM_CLAUSES; ODD]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\d. tyz1_genus_sum g d * tyz1_genus_sum g (n DIV d)`;
    `{d | d divides n /\ (d == 1) (mod 8) /\ 1 < d}`;
    `n INSERT {d | d divides n /\ 1 < d /\ d < n}`] NSUM_SUPERSET) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[DIVIDES_LE; TYZ1_GENUS_SUM_SUPPORT; DIVIDES_REFL];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  ASM_SIMP_TAC[NSUM_CLAUSES; GSM_FINITE_DIVISORS; IN_ELIM_THM; LT_REFL;
               DIV_REFL; TYZ1_GENUS_SUM_1; MULT_CLAUSES; ODD_ADD] THEN
  ASM_SMT_TAC[TYZ1_GENUS_SUM_SPLIT_EVEN]);;

(* ------------------------------------------------------------------------- *)
(* An exchange of summations. Write U for tyz1_genus_sum g. For squarefree   *)
(* N let f(N / d), for the divisors d = 1 (mod 8), d > 1, of N with P(d), be *)
(* the sum over the divisors e of N / d with Q(e) of g(e) U((N / d) / e),    *)
(* where P(d) holds whenever d e | N and Q(e). Then                          *)
(*                                                                           *)
(*   sum over d | N, d = 1 (mod 8), d > 1, P(d), of U(d) f(N / d)            *)
(*   = sum over e | N, Q(e), of g(e) T(N / e),                               *)
(*                                                                           *)
(* where T(n) is the sum over d | n, d = 1 (mod 8), d > 1, of                *)
(* U(d) U(n / d). T(1) = 0, and T(n) has the parity of U(n) for n > 1. So    *)
(* the sum has the parity of the sum over e | N, Q(e), e < N, of             *)
(* g(e) U(N / e).                                                            *)
(* ------------------------------------------------------------------------- *)

let GSM_EXCHANGE_ODD = prove
 (`!g f P Q N.
        squarefree N /\
        (!d. d divides N /\ (d == 1) (mod 8) /\ 1 < d /\ P d
             ==> f(N DIV d) =
                 nsum {e | e divides (N DIV d) /\ Q e}
                      (\e. g e * tyz1_genus_sum g ((N DIV d) DIV e))) /\
        (!d e. (d * e) divides N /\ Q e ==> P d)
        ==> (ODD(nsum {d | d divides N /\ (d == 1) (mod 8) /\ 1 < d /\ P d}
                      (\d. tyz1_genus_sum g d * f(N DIV d))) <=>
             ODD(nsum {e | e divides N /\ Q e /\ ~(e = N)}
                      (\e. g e * tyz1_genus_sum g (N DIV e))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SQUAREFREE_IMP_NZ) THEN
  ABBREV_TAC
   `A = {d | d divides N /\ (d == 1) (mod 8) /\ 1 < d /\ P d}` THEN
  ABBREV_TAC `B = {e:num | e divides N /\ Q e}` THEN
  SUBGOAL_THEN `FINITE(A:num->bool) /\ FINITE(B:num->bool)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["A"; "B"] THEN
    ASM_SIMP_TAC[GSM_FINITE_DIVISORS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nsum A (\d. tyz1_genus_sum g d * f (N DIV d)) =
    nsum B
     (\e. g e *
          nsum {d | d divides (N DIV e) /\ (d == 1) (mod 8) /\ 1 < d}
               (\d. tyz1_genus_sum g d *
                    tyz1_genus_sum g ((N DIV e) DIV d)))`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS `nsum A (\d. nsum {e | e IN B /\ (d * e) divides N} (\e.
      tyz1_genus_sum g d * g e * tyz1_genus_sum g (N DIV (d * e))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `d:num` THEN EXPAND_TAC "A" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[GSYM NSUM_LMUL; DIV_DIV] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN EXPAND_TAC "B" THEN
      ASM_SMT_TAC[DIVIDES_DIVIDES_DIV_EQ];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\(d:num) (e:num). (d * e) divides N`;
      `\(d:num) (e:num).
          tyz1_genus_sum g d * g e * tyz1_genus_sum g (N DIV (d * e))`;
      `A:num->bool`; `B:num->bool`] NSUM_NSUM_RESTRICT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `e:num` THEN EXPAND_TAC "B" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    REWRITE_TAC[GSYM NSUM_LMUL; DIV_DIV] THEN
    SUBGOAL_THEN
     `{d | d IN A /\ (d * e) divides N} =
      {d | d divides (N DIV e) /\ (d == 1) (mod 8) /\ 1 < d}`
    SUBST1_TAC THENL
     [EXPAND_TAC "A" THEN ASM_SMT_TAC[DIVIDES_DIVIDES_DIV_EQ];
      ASM_SMT_TAC[NSUM_EQ]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{e | e divides N /\ Q e /\ ~(e = N)} = {e | e IN B /\ ~(e = N)}`
  SUBST1_TAC THENL
   [EXPAND_TAC "B" THEN REWRITE_TAC[IN_ELIM_THM; CONJ_ASSOC];
    ALL_TAC] THEN
  REWRITE_TAC[NSUM_RESTRICT_SET] THEN
  MATCH_MP_TAC GSM_NSUM_PARITY THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `e:num` THEN EXPAND_TAC "B" THEN
  ASM_SMT_TAC[ODD_MULT; GSM_SPLIT_ODD; SQUAREFREE_DIVISOR; DIVIDES_DIV_SELF;
    GSM_DIV_GT_1]);;

(* ------------------------------------------------------------------------- *)
(* The recursion. Write U for tyz1_genus_sum g and S for tyz7_genus_sum g.   *)
(* For squarefree N, by the formula for S(N / d) and the exchange of the two *)
(* summations, the sum over d | N, d = 1 (mod 8), d > 1, of U(d) S(N / d)    *)
(* has the parity of the sum over e | N, e = 7 (mod 8), e < N, of            *)
(* g(e) U(N / e), which for N = 7 (mod 8) is S(N) - g(N).                    *)
(* ------------------------------------------------------------------------- *)

let GSM_RECURSION_ODD = prove
 (`!g N. squarefree N
         ==> (ODD(nsum {d | d divides N /\ (d == 1) (mod 8) /\ 1 < d}
                       (\d. tyz1_genus_sum g d *
                            tyz7_genus_sum g (N DIV d))) <=>
              ODD(nsum {e | e divides N /\ (e == 7) (mod 8) /\ ~(e = N)}
                       (\e. g e * tyz1_genus_sum g (N DIV e))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`g:num->num`; `tyz7_genus_sum g`; `\d:num. T`;
    `\e:num. (e == 7) (mod 8)`; `N:num`] GSM_EXCHANGE_ODD) THEN
  ASM_SMT_TAC[TYZ7_GENUS_SUM_DIVISORS; GSM_DIV_NZ; SQUAREFREE_IMP_NZ]);;

let TYZ7_GENUS_SUM_RECURSION = prove
 (`!g l N. squarefree N /\ (N == 7) (mod 8) /\
          (!d. d divides N /\ (d == 1) (mod 8) /\ 1 < d
               ==> (ODD(l d) <=> ODD(tyz1_genus_sum g d)))
          ==> (ODD(tyz7_genus_sum g N) <=>
               ODD(g N +
                   nsum {d | d divides N /\ (d == 1) (mod 8) /\ 1 < d}
                        (\d. l d * tyz7_genus_sum g (N DIV d))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SQUAREFREE_IMP_NZ) THEN
  SUBGOAL_THEN
   `ODD(nsum {d | d divides N /\ (d == 1) (mod 8) /\ 1 < d}
             (\d. l d * tyz7_genus_sum g (N DIV d))) <=>
    ODD(nsum {d | d divides N /\ (d == 1) (mod 8) /\ 1 < d}
             (\d. tyz1_genus_sum g d * tyz7_genus_sum g (N DIV d)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GSM_NSUM_PARITY THEN
    ASM_SIMP_TAC[GSM_FINITE_DIVISORS; IN_ELIM_THM; ODD_MULT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ODD_ADD; GSM_RECURSION_ODD; TYZ7_GENUS_SUM_DIVISORS] THEN
  MP_TAC(ISPECL
   [`\e. g e * tyz1_genus_sum g (N DIV e)`;
    `{d | d divides N /\ (d == 7) (mod 8)}`; `N:num`] NSUM_DELETE) THEN
  ASM_SIMP_TAC[GSM_FINITE_DIVISORS; IN_ELIM_THM; DIVIDES_REFL] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[DIV_REFL; TYZ1_GENUS_SUM_1; MULT_CLAUSES; ODD_ADD] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_DELETE; IN_ELIM_THM; CONJ_ASSOC]);;
