(* ========================================================================= *)
(* The radical of a natural number (the product of its distinct prime        *)
(* divisors) and the abc conjecture in the form with one constant K for      *)
(* each positive exponent increment e:                                       *)
(*   c <= K times rad(abc) rpow (1 + e) for coprime positive a + b = c.      *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - abc_prime_factors n is the set of primes p with p divides n and         *)
(*   ~(n = 0); it is empty at n = 0.                                         *)
(* - The radical is abc_radical, defined for all n as the nproduct of the    *)
(*   identity over abc_prime_factors n; abc_radical 0 = 1                    *)
(*   and abc_radical 1 = 1. It is not the ideal radical of                   *)
(*   Library/ringtheory.ml.                                                  *)
(* - The conjecture is the proposition abc_conjecture; coprimality is        *)
(*   coprime(a,b), the real power is rpow, the casts are the num casts.      *)
(* - Lemmas: IN_ABC_PRIME_FACTORS,                                           *)
(*   FINITE_ABC_PRIME_FACTORS, ABC_RADICAL_1,                                *)
(*   ABC_RADICAL_POS, ABC_RADICAL_ALT (the product over the primes           *)
(*   dividing n when ~(n = 0)), ABC_RADICAL_REAL_POS.                        *)
(* - Shared helpers for the abc files, the natural ceiling and floor of a    *)
(*   real: abc_nat_ceil x, the least natural number n with x <= n, and       *)
(*   abc_nat_floor x, the least n with x < n + 1 (so 0 for x < 1, also for   *)
(*   negative x), with ABC_NAT_CEIL_LE (ceil x <= m iff x <= m),             *)
(*   ABC_NAT_LE_CEIL, ABC_NAT_CEIL_LT_ADD_ONE, ABC_NAT_CEIL_POS,             *)
(*   ABC_NAT_FLOOR_LT (x < floor x + 1), ABC_NAT_LE_FLOOR                    *)
(*   (m <= floor x iff m = 0 or m <= x) and ABC_NAT_FLOOR_LE.                *)
(* Priority: num; the radical is a natural number.                           *)
(* ========================================================================= *)
(* Pruned for this repository: 18 of the 20 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The prime factors.                                                        *)
(* ------------------------------------------------------------------------- *)

let abc_prime_factors = new_definition
 `abc_prime_factors (n:num) = {p:num | prime p /\ p divides n /\ ~(n = 0)}`;;

let IN_ABC_PRIME_FACTORS = prove
 (`!n p:num. p IN abc_prime_factors n <=> prime p /\ p divides n /\ ~(n = 0)`,
  REWRITE_TAC[abc_prime_factors; IN_ELIM_THM]);;

let FINITE_ABC_PRIME_FACTORS = prove
 (`!n:num. FINITE (abc_prime_factors n)`,
  GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `0..n` THEN
  REWRITE_TAC[FINITE_NUMSEG; SUBSET; IN_ABC_PRIME_FACTORS; IN_NUMSEG] THEN
  MESON_TAC[DIVIDES_LE; LE_0]);;

(* ------------------------------------------------------------------------- *)
(* The radical.                                                              *)
(* ------------------------------------------------------------------------- *)

let abc_radical = new_definition
 `abc_radical (n:num) = nproduct (abc_prime_factors n) (\p:num. p)`;;

let ABC_RADICAL_1 = prove
 (`abc_radical 1 = 1`,
  SUBGOAL_THEN `abc_prime_factors 1 = {}`
   (fun th -> REWRITE_TAC[abc_radical; th; NPRODUCT_CLAUSES]) THEN
  REWRITE_TAC[EXTENSION; IN_ABC_PRIME_FACTORS; NOT_IN_EMPTY; DIVIDES_ONE] THEN
  MESON_TAC[PRIME_1]);;

let ABC_RADICAL_POS = prove
 (`!n:num. 0 < abc_radical n`,
  ASM_SMT_TAC[abc_radical; NPRODUCT_POS_LT; FINITE_ABC_PRIME_FACTORS;
    IN_ABC_PRIME_FACTORS; PRIME_IMP_NZ]);;

let ABC_RADICAL_REAL_POS = prove
 (`!n:num. &0 < &(abc_radical n):real`,
  REWRITE_TAC[REAL_OF_NUM_LT; ABC_RADICAL_POS]);;

let ABC_RADICAL_ALT = prove
 (`!n:num. ~(n = 0)
           ==> abc_radical n = nproduct {p:num | prime p /\ p divides n} (\p. p)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_radical] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_REWRITE_TAC[EXTENSION; IN_ABC_PRIME_FACTORS; IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* The abc conjecture (Theorem A for ordinary positive integers).            *)
(* ------------------------------------------------------------------------- *)

let abc_conjecture = new_definition
 `abc_conjecture <=>
    !e:real. &0 < e
             ==> ?K:real. &0 < K /\
                   !a b c:num. 0 < a /\ 0 < b /\ 0 < c /\ a + b = c /\
                               coprime(a,b)
                               ==> &c <= K * &(abc_radical (a * b * c)) rpow
                                             (&1 + e)`;;

(* ------------------------------------------------------------------------- *)
(* Natural ceiling and floor of a real.                                      *)
(* ------------------------------------------------------------------------- *)

let abc_nat_ceil = new_definition
 `abc_nat_ceil (x:real) = minimal n:num. x <= &n`;;

let abc_nat_floor = new_definition
 `abc_nat_floor (x:real) = minimal n:num. x < &(n + 1)`;;

let ABC_NAT_CEIL_LE = prove
 (`!(x:real) m. abc_nat_ceil x <= m <=> x <= &m`,
  ASM_SMT_TAC[abc_nat_ceil; MINIMAL; REAL_ARCH_SIMPLE]);;

let ABC_NAT_LE_CEIL = prove
 (`!x:real. x <= &(abc_nat_ceil x)`,
  MESON_TAC[ABC_NAT_CEIL_LE; LE_REFL]);;

let ABC_NAT_CEIL_LT_ADD_ONE = prove
 (`!x:real. &0 <= x ==> &(abc_nat_ceil x) < x + &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
  ASM_CASES_TAC `abc_nat_ceil x = 0` THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`x:real`; `abc_nat_ceil x - 1`] ABC_NAT_CEIL_LE) THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB; LE_1; ARITH_RULE `~(n = 0) ==> ~(n <= n - 1)`] THEN
  ASM_REAL_ARITH_TAC);;

let ABC_NAT_CEIL_POS = prove
 (`!x:real. &0 < x ==> 0 < abc_nat_ceil x`,
  ASM_SMT_TAC[ABC_NAT_LE_CEIL]);;

let ABC_NAT_FLOOR_LT = prove
 (`!x:real. x < &(abc_nat_floor x) + &1`,
  GEN_TAC THEN REWRITE_TAC[abc_nat_floor] THEN
  MP_TAC(ISPEC `\n:num. x < &(n + 1)` MINIMAL) THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> ((p <=> q) ==> r)`) THEN CONJ_TAC THENL
   [MP_TAC(SPEC `x:real` REAL_ARCH_SIMPLE) THEN ASM_SMT_TAC[];
    SIMP_TAC[GSYM REAL_OF_NUM_ADD]]);;

let ABC_NAT_LE_FLOOR = prove
 (`!(x:real) m. m <= abc_nat_floor x <=> m = 0 \/ &m <= x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_nat_floor] THEN
  MP_TAC(ISPEC `\n:num. x < &(n + 1)` MINIMAL) THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> ((p <=> q) ==> r)`) THEN CONJ_TAC THENL
   [MP_TAC(SPEC `x:real` REAL_ARCH_SIMPLE) THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SPEC_TAC(`minimal n:num. x < &(n + 1)`,`k:num`) THEN
  GEN_TAC THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `m = 0` THEN ASM_REWRITE_TAC[LE_0] THEN EQ_TAC THENL
   [DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `m - 1`) THEN
    ASM_SMT_TAC[];
    ASM_SMT_TAC[]]);;

let ABC_NAT_FLOOR_LE = prove
 (`!x:real. &0 <= x ==> &(abc_nat_floor x) <= x`,
  ASM_SMT_TAC[ABC_NAT_LE_FLOOR]);;
