(* ========================================================================= *)
(* Catalan's conjecture (the theorem of Mihailescu): 8 and 9 are the only    *)
(* consecutive perfect powers. From one height bound, without a search.      *)
(*                                                                           *)
(*   CATALAN_CONJECTURE                                                      *)
(*     |- !x y m n. 1 <= y /\ 2 <= m /\ 2 <= n /\ x EXP m = y EXP n + 1      *)
(*                  ==> x = 3 /\ y = 2 /\ m = 2 /\ n = 3                     *)
(*   CATALAN_CONJECTURE_INT                                                  *)
(*     |- !x y m n. ~(x = &0) /\ ~(y = &0) /\ 2 <= m /\ 2 <= n /\            *)
(*                  x pow m - y pow n = &1                                   *)
(*                  ==> (x = &3 \/ x = -- &3) /\ y = &2 /\ m = 2 /\ n = 3    *)
(*                                                                           *)
(* The first statement is over the natural numbers, the second over the      *)
(* integers. (HOL Light has the theorem of Tijdeman: the solutions are       *)
(* finite in number, CATALAN_FINITE of Baker/catalan_finite.ml.) Both        *)
(* follow from four cases of prime exponents:                                *)
(*   x^m = y^2 + 1 has no solution (LEBESGUE, Baker/lebesgue.ml);            *)
(*   x^2 = y^3 + 1 only for x = 3, y = 2 (CATALAN_CONJ_EULER);               *)
(*   x^2 = y^q + 1 has no solution for a prime q >= 5                        *)
(*   (CATALAN_CONJ_KO_CHAO);                                                 *)
(*   x^p = y^q + 1 has no solution for odd primes p, q                       *)
(*   (CATALAN_CONJ_ODD_PRIMES).                                              *)
(* The last two cases take one bound from the proof of Beal's conjecture:    *)
(*                                                                           *)
(*   CATALAN_CONJ_BOUND                                                      *)
(*     |- !t u. beal_full 3 t /\ beal_full 5 u /\ (t = u + 1 \/ u = t + 1)   *)
(*              ==> u < 2 EXP 132                                            *)
(*                                                                           *)
(* Of two consecutive numbers, one 3-full and the other 5-full, the 5-full   *)
(* one is below 2^132. This is the second conjunct of                        *)
(* BEAL_CYCLIC_RATIONAL_BOUNDS (Beal/beal_cyclic_rational.ml) for the        *)
(* primitive sum t, u, 1; the number 1 is full for every exponent. Nothing   *)
(* else is taken from the heights, and none of the finite searches of the    *)
(* proof of Beal's conjecture is loaded. The rest is classical: the theorem  *)
(* of Lebesgue, Euler's theorem on cubes in arithmetic progression           *)
(* (PBEAL_AP_DESCENT, Beal/pbeal_progression.ml), the descent of Ko Chao's   *)
(* case (KO_CHAO_DESCENT, Baker/kochao.ml), the factorizations of Cassels'   *)
(* type (Baker/catalan_nt.ml), and the evaluation of 1,655 numbers: 1,583    *)
(* for the odd primes and 72 for the square.                                 *)
(*                                                                           *)
(* The route.                                                                *)
(* - The bound (CATALAN_CONJ_BOUND). With v = 1 the inequality of the        *)
(*   heights reads                                                           *)
(*       .40026 log t <= log(u^(1/3) + 1) + 3.002 + (log u)/30.              *)
(*   Let u >= 2^132 and L = log u, so L >= 132 log 2 > 91.49. Then           *)
(*   a = u^(1/3) = exp(L/3) >= 1 + L/3 > 31, so log(a + 1) <= L/3 + 1/31,    *)
(*   and u <= t + 1 with t >= 31 gives L <= log t + 1/31                     *)
(*   (CATALAN_CONJ_LOG_STEP, twice). Hence                                   *)
(*       .40026 (L - 1/31) <= L/3 + 1/31 + 3.002 + L/30,                     *)
(*   that is L <= 90.71: false, by .026 in the inequality.                   *)
(* - Odd prime exponents. Let p, q be odd primes, y >= 1 and                 *)
(*   x^p = y^q + 1. Equal exponents are CATALAN_EQUAL_EXPONENTS              *)
(*   (Baker/catalan.ml). Otherwise one exponent is at least 5 and the other  *)
(*   at least 3, so one of x^p, y^q is 5-full and the other is 3-full, and   *)
(*   the bound gives y^q < 2^132 (CATALAN_CONJ_HEIGHT).                      *)
(*   By CATALAN_FACTOR_PLUS y + 1 = s^p or q (y + 1) = s^p, and in the       *)
(*   second case q divides s. So y + 1 = g c^p with g = 1 or g = q^(p-1),    *)
(*   and y + 1 > 2^(p-1) in both cases (CATALAN_CONJ_SHAPE). Hence           *)
(*   2^((p-1) q) <= y^q < 2^132 and (p - 1) q < 132: this leaves 51 pairs    *)
(*   (p,q), all with p <= 43 and q <= 61.                                    *)
(*   For each of these pairs and each of the two values of g the numbers     *)
(*   y = g c^p - 1 >= 1 with y^q < 2^132 are those with c < m for an         *)
(*   explicit m (CATALAN_CONJ_FAMILY): 1,583 numbers y in all, 1,225 of      *)
(*   them for the pairs (3,5) and (5,3). For each of them y^q + 1 lies       *)
(*   strictly between two consecutive p-th powers r^p and (r + 1)^p          *)
(*   (CATALAN_CONJ_EVAL): the two inequalities are evaluated, on numbers     *)
(*   below 2^133; the number r is computed outside the logic. So             *)
(*   x^p = y^q + 1 would give r < x < r + 1.                                 *)
(* - Euler's case, x^2 = y^3 + 1 with y >= 1. It takes nothing from the      *)
(*   heights (2 a^3 is not 3-full).                                          *)
(*   x is odd (KO_CHAO_X_ODD), so y is even: x = 2 k + 1, y = 2 w and        *)
(*   k (k + 1) = 2 w^3.                                                      *)
(*   y^3 + 1 = (y + 1) (y^2 - y + 1), and the two factors have no common     *)
(*   prime other than 3. By CATALAN_FACTOR_PLUS_CASES, y + 1 = s^2, or       *)
(*   3 (y + 1) = s^2 and 3 divides y + 1. In the first case s divides x,     *)
(*   and (x/s)^2 = y^2 - y + 1 lies strictly between (y - 1)^2 and y^2       *)
(*   (CATALAN_CONJ_EULER_NONSQUARE). In the second case s is odd,            *)
(*   s = 2 j + 1, and 3 w + 1 = 2 j (j + 1): w is odd, and 3 does not        *)
(*   divide w since it divides 2 w + 1.                                      *)
(*   k (k + 1) = 2 w^3 with w odd and prime to 3 gives k = 1                 *)
(*   (CATALAN_CONJ_EULER_PRODUCT), hence x = 3 and w = 1. For k = 2 c the    *)
(*   integer c, and for k = 2 c + 1 the integer -c - 1, is a solution of     *)
(*   c (2 c + 1) = w^3; then c = -1 (CATALAN_CONJ_EULER_DESCENT), which is   *)
(*   impossible for k = 2 c and gives k = 1 for k = 2 c + 1.                 *)
(*   CATALAN_CONJ_EULER_DESCENT: c and 2 c + 1 are coprime, so c = r^3 and   *)
(*   2 c + 1 = s^3 (PBEAL_AP_INT_COPRIME_CUBE), that is                      *)
(*   s^3 + (-1)^3 = 2 r^3. Here s is odd, s = 2 j + 1, and                   *)
(*   j (4 j^2 + 6 j + 3) = r^3, so a prime dividing j divides w: j is odd    *)
(*   and prime to 3. Euler's theorem on cubes in arithmetic progression, in  *)
(*   the form PBEAL_AP_DESCENT with x = s, y = -1, z = r and a = j, leaves   *)
(*   s = -1, that is c = -1.                                                 *)
(* - Ko Chao's case, x^2 = y^q + 1 with a prime q >= 5 and y >= 1.           *)
(*   KO_CHAO_DESCENT: there are a, b >= 1 with b odd such that               *)
(*   T = 2^(q-2) a^q and U = b^q are consecutive, T = U + 1 or U = T + 1.    *)
(*   T is 3-full (CATALAN_CONJ_KO_CHAO_FULL) and U is 5-full, since q >= 5:  *)
(*   b^q < 2^132 by the bound.                                               *)
(*   The factorization (CATALAN_CONJ_KO_CHAO_KEY, _FACTOR). Let z = -b,      *)
(*   d = b + 1 if T = U + 1, and z = b, d = b - 1 if U = T + 1. Then         *)
(*   z^q - 1 = (z - 1) f, where f is q modulo z - 1, and modulo q^2 when q   *)
(*   divides z - 1 (CATALAN_GEOM_ODD); so d f = T. As d is even and q is     *)
(*   odd, f is odd, hence d = 2^(q-2) u and u f = a^q. By                    *)
(*   CATALAN_FACTOR_ABSTRACT u = r^q, or q u = r^q and q divides r.          *)
(*   So u is r^q or q^(q-1) s^q, and 2^(q-2) u <= b + 1, where b^q is        *)
(*   below the height: u is a member of a list (BEAL_FERMAT_DIRECT_VALUES,   *)
(*   Extras/beal_fermat_direct.ml). Moreover b = 2^(q-2) u - 1 and           *)
(*   (2 a)^q = 4 (b^q + 1), or b = 2^(q-2) u + 1 and (2 a)^q = 4 (b^q - 1).  *)
(*   So there is no solution if for every u of the list these two numbers    *)
(*   are no q-th powers (CATALAN_CONJ_KO_CHAO_LISTS).                        *)
(*   q >= 17 (CATALAN_CONJ_KO_CHAO_LARGE): b < 2^(q-3), since                *)
(*   132 <= (q - 3) q, and 2^(q-3) < 2^(q-2) u for u >= 1: the list is       *)
(*   empty. Nothing is computed.                                             *)
(*   q = 5, 7, 11, 13 (CATALAN_CONJ_KO_CHAO_SMALL): b is below 90000000,     *)
(*   475000, 4096 and 2047, and the lists are: r^5 for r <= 25 and 5^4 s^5   *)
(*   for s <= 7; 1, 2^7 and 3^7; 1; empty. This makes 64, 6, 2 and 0         *)
(*   numbers, and each of them lies strictly between two consecutive q-th    *)
(*   powers (CATALAN_CONJ_BETWEEN): this is evaluated, two q-th powers of    *)
(*   numbers below 2^28 for each.                                            *)
(* - The theorem. If n is even this is LEBESGUE (CATALAN_EVEN_EXPONENT,      *)
(*   Baker/catalan_finite.ml). Otherwise n = q n1 with an odd prime q, and   *)
(*   m = 2 m1, or m = p m1 with an odd prime p (CATALAN_ODD_PRIME_FACTOR);   *)
(*   then X = x^m1 and Y = y^n1 >= 1 satisfy X^2 = Y^q + 1 or                *)
(*   X^p = Y^q + 1. Only X^2 = Y^3 + 1 has a solution, X = 3 and Y = 2; as   *)
(*   3 and 2 are primes, m1 = n1 = 1 (PRIME_EXP).                            *)
(* - The form over the integers, x^m - y^n = 1 with x, y nonzero. If         *)
(*   y^n >= 0 then x^m > 0 and |x|^m = |y|^n + 1, so |x| = 3, |y| = 2,       *)
(*   m = 2 and n = 3 (CATALAN_CONJ_ABS), and y = 2 since y^3 >= 0. If        *)
(*   y^n < 0 then x^m <= 0 and |y|^n = |x|^m + 1, so n = 2: but a square is  *)
(*   not negative.                                                           *)
(* Nothing is searched: the numbers m and r of the evaluations are computed  *)
(* when the file is loaded, the lists of Ko Chao's case stand in the file,   *)
(* and a wrong value would make the evaluation fail.                         *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   CATALAN_CONJ_LOG_STEP          log y <= log x + 1/31 for y <= x + 1,    *)
(*                                  x >= 31                                  *)
(*   CATALAN_CONJ_HEIGHT            y^q < 2^132 for distinct odd primes p, q *)
(*   CATALAN_CONJ_SHAPE             y + 1 = g c^p, g = 1 or q^(p-1), above   *)
(*                                  2^(p-1)                                  *)
(*   CATALAN_CONJ_FAMILY            from the numbers c < m to all y of one   *)
(*                                  shape                                    *)
(*   CATALAN_CONJ_EVAL              the 51 pairs of exponents, evaluated     *)
(*   CATALAN_CONJ_BETWEEN           no k-th power between r^k and (r + 1)^k  *)
(*   CATALAN_CONJ_EULER_NONSQUARE   y + 1 is no square                       *)
(*   CATALAN_CONJ_EULER_DESCENT     c (2 c + 1) = w^3 over the integers      *)
(*   CATALAN_CONJ_EULER_PRODUCT     k (k + 1) = 2 w^3                        *)
(*   CATALAN_CONJ_KO_CHAO_KEY       the factorization for the base b or -b   *)
(*   CATALAN_CONJ_KO_CHAO_FACTOR    b + 1 or b - 1 is 2^(q-2) u              *)
(*   CATALAN_CONJ_KO_CHAO_LISTS     from the list of the values u to a, b    *)
(*   CATALAN_CONJ_KO_CHAO_SMALL, _LARGE   prime exponents from 5 on, for     *)
(*                                  b^q < 2^132                              *)
(*   CATALAN_CONJ_KO_CHAO_FULL      2^(q-2) a^q is (q-2)-full                *)
(*   CATALAN_CONJ_ABS               the theorem for absolute values          *)
(* and the tactics CATALAN_CONJ_RANGE_TAC and CATALAN_CONJ_ROOT_TAC of the   *)
(* evaluations.                                                              *)
(*                                                                           *)
(* Needs: Beal/beal_primitive_sum.ml (beal_primitive_sum, beal_full,         *)
(* BEAL_FULL_POW_LE), Beal/beal_cyclic_rational.ml                           *)
(* (BEAL_CYCLIC_RATIONAL_BOUNDS, BEAL_CYCLIC_RATIONAL_BITLOG,                *)
(* BEAL_CYCLIC_RATIONAL_LOG2_GT), Beal/pbeal_progression.ml                  *)
(* (PBEAL_AP_DESCENT, PBEAL_AP_INT_COPRIME_CUBE, PBEAL_AP_INT_ODD_CASES,     *)
(* PBEAL_AP_INT_NOT_DIVIDES_SMALL), Extras/beal_fermat_direct.ml             *)
(* (BEAL_FERMAT_DIRECT_VALUES), Baker/catalan_nt.ml (CATALAN_FACTOR_PLUS,    *)
(* CATALAN_FACTOR_PLUS_CASES, CATALAN_GEOM_ODD, CATALAN_FACTOR_ABSTRACT,     *)
(* CATALAN_INT_QUOT_NONNEG), Baker/catalan.ml (CATALAN_EQUAL_EXPONENTS),     *)
(* Baker/kochao.ml (KO_CHAO_X_ODD, KO_CHAO_DESCENT, KO_CHAO_EXP2_SPLIT),     *)
(* Baker/catalan_finite.ml (CATALAN_SOLUTION_GE_2,                           *)
(* CATALAN_ODD_PRIME_FACTOR, CATALAN_EVEN_EXPONENT), Library/prime.ml        *)
(* (ODD_PRIME, PRIME_DIVEXP, PRIME_EXP, INDEX_MUL and the facts on primes    *)
(* and coprime numbers), Library/pocklington.ml (PRIME_CONV),                *)
(* Multivariate/transcendentals.ml (the logarithm and the real powers).      *)
(* Priority: num (integer and real quantities are annotated or forced by     *)
(* log).                                                                     *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Baker/catalan_nt.ml";;
needs "Baker/catalan.ml";;
needs "Baker/kochao.ml";;
needs "Baker/catalan_finite.ml";;
needs "Beal/beal_primitive_sum.ml";;
needs "Beal/beal_cyclic_rational.ml";;
needs "Beal/pbeal_progression.ml";;
needs "Extras/beal_fermat_direct.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The bound for two consecutive numbers, one 3-full and one 5-full.         *)
(*                                                                           *)
(* CATALAN_CONJ_LOG_STEP: y <= x + 1 <= x (1 + 1/31) for x >= 31, and        *)
(* log(1 + 1/31) <= 1/31. It is used for a + 1 and a = u^(1/3), and for u    *)
(* and t.                                                                    *)
(* CATALAN_CONJ_BOUND: if u >= 2^132 then t, u, 1 is a primitive sum with    *)
(* t >= 31. The inequality of the heights for it, the two steps,             *)
(* 132 log 2 <= log u, .693147 < log 2 and 1 + log a <= a contradict each    *)
(* other: this is linear arithmetic in log t, log u, log 2, a and            *)
(* log(a + 1).                                                               *)
(* ------------------------------------------------------------------------- *)

let CATALAN_CONJ_LOG_STEP = prove
 (`!x y. &31 <= x /\ &0 < y /\ y <= x + &1
         ==> log y <= log x + &1 / &31`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`y:real`; `x * (&1 + &1 / &31)`] LOG_MONO_LE_IMP) THEN
  MP_TAC(SPECL [`x:real`; `&1 + &1 / &31`] LOG_MUL) THEN
  MP_TAC(SPEC `&1 / &31` LOG_LE) THEN ASM_REAL_ARITH_TAC);;

let CATALAN_CONJ_BOUND = prove
 (`!t u. beal_full 3 t /\ beal_full 5 u /\ (t = u + 1 \/ u = t + 1)
         ==> u < 2 EXP 132`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[GSYM NOT_LE] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `31 <= t /\ 0 < u /\ u <= t + 1 /\
    beal_primitive_sum t u 1 /\ beal_full 6 1`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_primitive_sum; beal_full; DIVIDES_ONE; COPRIME_1;
      PRIME_1; NUMBER_RULE `!n. coprime(n + 1,n) /\ coprime(n,n + 1)`];
    ALL_TAC] THEN
  MP_TAC(SPECL [`t:num`; `u:num`; `1`]
    (CONJUNCT1(CONJUNCT2 BEAL_CYCLIC_RATIONAL_BOUNDS))) THEN
  MP_TAC(SPECL [`132`; `u:num`] BEAL_CYCLIC_RATIONAL_BITLOG) THEN
  MP_TAC(SPECL [`&t`; `&u`] CATALAN_CONJ_LOG_STEP) THEN
  MP_TAC(SPECL [`&u rpow (&1 / &3)`; `&u rpow (&1 / &3) + &1`]
    CATALAN_CONJ_LOG_STEP) THEN
  MP_TAC(SPEC `log(&u rpow (&1 / &3))` REAL_EXP_LE_X) THEN
  ASM_SIMP_TAC[EXP_LOG; LOG_RPOW; RPOW_POS_LT; RPOW_ONE; REAL_OF_NUM_ADD;
               REAL_OF_NUM_LE; REAL_OF_NUM_LT] THEN
  MP_TAC BEAL_CYCLIC_RATIONAL_LOG2_GT THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The height of a solution with distinct odd prime exponents: both          *)
(* exponents are at least 3 and one of them is at least 5 (an odd number     *)
(* from 3 on other than 3 is at least 5), and x is positive since x^p is.    *)
(* So one of x^p, y^q is 5-full and the other is 3-full.                     *)
(* ------------------------------------------------------------------------- *)

let CATALAN_CONJ_HEIGHT = prove
 (`!p q x y. prime p /\ prime q /\ ODD p /\ ODD q /\ ~(p = q) /\
             1 <= y /\ x EXP p = y EXP q + 1
             ==> y EXP q < 2 EXP 132`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`y EXP q`; `x EXP p`] CATALAN_CONJ_BOUND) THEN
  MP_TAC(SPECL [`x EXP p`; `y EXP q`] CATALAN_CONJ_BOUND) THEN
  ASM_SMT_TAC[BEAL_FULL_POW_LE; ODD_PRIME; NUM_REDUCE_CONV `ODD 4`;
              EXP_LT_0]);;

(* ------------------------------------------------------------------------- *)
(* The shape of y + 1. If q (y + 1) = s^p then q divides s, s = q d and      *)
(* y + 1 = q^(p-1) d^p. The lower bound: y + 1 = s^p with s >= 2 (y >= 1),   *)
(* or y + 1 >= q^(p-1) > 2^(p-1) (q >= 3 and p >= 2).                        *)
(* ------------------------------------------------------------------------- *)

let CATALAN_CONJ_SHAPE = prove
 (`!p q x y. prime q /\ ODD q /\ 2 <= p /\ 1 <= y /\ x EXP p = y EXP q + 1
             ==> ?g c. (g = 1 \/ g = q EXP (p - 1)) /\
                       y + 1 = g * c EXP p /\
                       2 EXP (p - 1) < g * c EXP p`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `q:num`; `x:num`; `y:num`] CATALAN_FACTOR_PLUS) THEN
  ASM_SIMP_TAC[ARITH_RULE `2 <= p ==> 1 <= p`; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `s:num` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC DISJ_CASES_TAC) THENL
   [MAP_EVERY EXISTS_TAC [`1`; `s:num`] THEN
    ASM_REWRITE_TAC[MULT_CLAUSES] THEN
    TRANS_TAC LTE_TRANS `2 EXP p` THEN CONJ_TAC THENL
     [REWRITE_TAC[LT_EXP] THEN ASM_ARITH_TAC;
      MATCH_MP_TAC EXP_MONO_LE_IMP THEN ASM_SMT_TAC[EXP_ONE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `q divides s` MP_TAC THENL
   [ASM_MESON_TAC[PRIME_DIVEXP; divides]; REWRITE_TAC[divides]] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC) THEN
  MAP_EVERY EXISTS_TAC [`q EXP (p - 1)`; `d:num`] THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `y + 1 = q EXP (p - 1) * d EXP p` ASSUME_TAC THENL
   [UNDISCH_TAC `q * (y + 1) = (q * d) EXP p` THEN
    SUBGOAL_THEN `(q * d) EXP p = q * q EXP (p - 1) * d EXP p` SUBST1_TAC
    THENL
     [REWRITE_TAC[MULT_EXP; MULT_ASSOC; GSYM(CONJUNCT2 EXP)] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
      ASM_SIMP_TAC[EQ_MULT_LCANCEL; PRIME_IMP_NZ]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  TRANS_TAC LTE_TRANS `q EXP (p - 1) * 1` THEN CONJ_TAC THENL
   [REWRITE_TAC[MULT_CLAUSES; EXP_MONO_LT] THEN ASM_SMT_TAC[ODD_PRIME];
    REWRITE_TAC[LE_MULT_LCANCEL] THEN DISJ2_TAC THEN
    UNDISCH_TAC `y + 1 = q EXP (p - 1) * d EXP p` THEN
    ASM_CASES_TAC `d EXP p = 0` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN
    ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* One shape y + 1 = g c^p below a height n. If n <= (g m^p - 1)^q then      *)
(* y^q < n leaves the numbers c < m, and for these the statement is the      *)
(* hypothesis: k = (g c^p - 1)^q + 1 lies strictly between r^p and           *)
(* (r + 1)^p. (The number has a name in the hypothesis, so that it is        *)
(* evaluated once.)                                                          *)
(* ------------------------------------------------------------------------- *)

let CATALAN_CONJ_FAMILY = prove
 (`!p q n g.
        (?m. n <= (g * m EXP p - 1) EXP q /\
             !c. c < m
                 ==> !k. 2 <= g * c EXP p /\
                         k = (g * c EXP p - 1) EXP q + 1
                         ==> ?r. r EXP p < k /\ k < (r + 1) EXP p)
        ==> !y c. 1 <= y /\ y + 1 = g * c EXP p /\ y EXP q < n
                  ==> ?r. r EXP p < y EXP q + 1 /\
                          y EXP q + 1 < (r + 1) EXP p`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `g * c EXP p - 1 = y /\ 2 <= g * c EXP p` STRIP_ASSUME_TAC
  THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `c:num`) THEN
  ASM_REWRITE_TAC[FORALL_UNWIND_THM2] THEN
  DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[GSYM NOT_LE] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(g * m EXP p - 1) EXP q <= y EXP q` MP_TAC THENL
   [MATCH_MP_TAC EXP_MONO_LE_IMP THEN
    SUBGOAL_THEN `g * m EXP p <= g * c EXP p` MP_TAC THENL
     [ASM_SIMP_TAC[LE_MULT_LCANCEL; EXP_MONO_LE_IMP]; ASM_ARITH_TAC];
    ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The evaluation. CATALAN_CONJ_RANGE_TAC gives the least m from 1 on for    *)
(* the hypothesis of CATALAN_CONJ_FAMILY: the goal is                        *)
(* ?m. n <= (g * m EXP p - 1) EXP q /\ ... with numerals n, g, p, q.         *)
(* CATALAN_CONJ_ROOT_TAC proves ?r. r EXP p < n /\ n < (r + 1) EXP p for     *)
(* numerals n > 0 and p > 0 when n is no p-th power: r is the largest number *)
(* with r^p < n, found by bisection between 0 and n.                         *)
(*                                                                           *)
(* CATALAN_CONJ_EVAL: the cases p < 45 are expanded and those with p prime   *)
(* are kept; for these the cases q < 66 are expanded, their conditions are   *)
(* evaluated, and 51 pairs p, q remain. For each pair and each g the numbers *)
(* c < m are expanded, and for those with g c^p >= 2 the number k and the    *)
(* two inequalities are evaluated.                                           *)
(* ------------------------------------------------------------------------- *)

let (CATALAN_CONJ_RANGE_TAC:tactic) =
  fun (asl,w) ->
    let le = lhand(body(rand w)) in
    let n = dest_numeral(lhand le)
    and q = rand(rand le) and gm = lhand(lhand(rand le)) in
    let g = dest_numeral(lhand gm) and p = rand(rand gm) in
    let test k =
      n <=/ power_num (g */ power_num (num k) (dest_numeral p) -/ num 1)
                      (dest_numeral q) in
    let rec least k = if test k then k else least (k + 1) in
    EXISTS_TAC (mk_small_numeral(least 1)) (asl,w);;

let (CATALAN_CONJ_ROOT_TAC:tactic) =
  fun (asl,w) ->
    let lt = lhand(body(rand w)) in
    let n = dest_numeral(rand lt) and p = dest_numeral(rand(lhand lt)) in
    let rec root lo hi =
      if hi -/ lo <=/ num 1 then lo else
      let mid = quo_num (lo +/ hi) (num 2) in
      if power_num mid p </ n then root mid hi else root lo mid in
    (EXISTS_TAC (mk_numeral(root (num 0) n)) THEN
     CONV_TAC NUM_REDUCE_CONV) (asl,w);;

let CATALAN_CONJ_EVAL = prove
 (`!p. p < 45
       ==> !q. q < 66
               ==> prime p /\ prime q /\ ODD p /\ ODD q /\ ~(p = q) /\
                   (p - 1) * q < 132
                   ==> !g. g = 1 \/ g = q EXP (p - 1)
                           ==> !y c. 1 <= y /\ y + 1 = g * c EXP p /\
                                     y EXP q < 2 EXP 132
                                     ==> ?r. r EXP p < y EXP q + 1 /\
                                             y EXP q + 1 < (r + 1) EXP p`,
  CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV(LAND_CONV NUM_REDUCE_CONV o check is_imp)) THEN
  CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REPEAT CONJ_TAC THEN X_GEN_TAC `g:num` THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
  MATCH_MP_TAC CATALAN_CONJ_FAMILY THEN CATALAN_CONJ_RANGE_TAC THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[FORALL_UNWIND_THM2] THEN
  REPEAT CONJ_TAC THEN CATALAN_CONJ_ROOT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Odd prime exponents. Equal exponents are CATALAN_EQUAL_EXPONENTS. For     *)
(* distinct ones the height and the shape give 2^((p-1) q) <= y^q < 2^132,   *)
(* so (p - 1) q < 132, p < 45 and q < 66, and CATALAN_CONJ_EVAL puts         *)
(* x^p = y^q + 1 strictly between r^p and (r + 1)^p.                         *)
(* ------------------------------------------------------------------------- *)

let CATALAN_CONJ_ODD_PRIMES = prove
 (`!p q x y. prime p /\ prime q /\ ODD p /\ ODD q /\ 1 <= y
             ==> ~(x EXP p = y EXP q + 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `p:num = q` THENL
   [UNDISCH_TAC `x EXP p = y EXP q + 1` THEN
    ASM_SIMP_TAC[CATALAN_EQUAL_EXPONENTS; PRIME_GE_2];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `q:num`; `x:num`; `y:num`] CATALAN_CONJ_HEIGHT) THEN
  MP_TAC(SPECL [`p:num`; `q:num`; `x:num`; `y:num`] CATALAN_CONJ_SHAPE) THEN
  ASM_SIMP_TAC[PRIME_GE_2; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`g:num`; `c:num`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN DISCH_TAC THEN
  SUBGOAL_THEN `(p - 1) * q < 132 /\ p < 45 /\ q < 66` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`2`; `(p - 1) * q`; `132`] LT_EXP) THEN
    MP_TAC(SPECL [`2 EXP (p - 1)`; `y:num`; `q:num`] EXP_MONO_LE_IMP) THEN
    MP_TAC(SPECL [`44`; `p - 1`; `3`; `q:num`] LE_MULT2) THEN
    MP_TAC(SPECL [`2`; `p - 1`; `66`; `q:num`] LE_MULT2) THEN
    REWRITE_TAC[EXP_EXP] THEN ASM_SMT_TAC[ODD_PRIME];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL
   (REWRITE_RULE[IMP_IMP; RIGHT_IMP_FORALL_THM] CATALAN_CONJ_EVAL)) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `x EXP p = y EXP q + 1` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[EXP_MONO_LT; LEFT_IMP_EXISTS_THM] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A number strictly between two consecutive k-th powers is no k-th power.   *)
(* For numerals k and n the hypothesis is proved by CATALAN_CONJ_ROOT_TAC,   *)
(* which finds r by bisection and evaluates the two inequalities.            *)
(* ------------------------------------------------------------------------- *)

let CATALAN_CONJ_BETWEEN = prove
 (`!k n. (?r. r EXP k < n /\ n < (r + 1) EXP k) ==> !z. ~(z EXP k = n)`,
  SMT_TAC[EXP_MONO_LT]);;

(* ------------------------------------------------------------------------- *)
(* Euler's case: x^2 = y^3 + 1.                                              *)
(*                                                                           *)
(* CATALAN_CONJ_EULER_NONSQUARE: y + 1 is no square for y >= 2. If           *)
(* y + 1 = s^2 then s^2 divides x^2 = (y + 1) (y^2 - y + 1), so x = s t,     *)
(* and with y = v + 2 the number t^2 = v^2 + 3 v + 3 lies strictly between   *)
(* (v + 1)^2 and (v + 2)^2.                                                  *)
(* CATALAN_CONJ_EULER_DESCENT: an integer c with c (2 c + 1) = w^3, for w    *)
(* odd and not divisible by 3, is -1. The factors are coprime, so c = r^3    *)
(* and 2 c + 1 = s^3 with s = 2 j + 1, and r^3 = j (4 j^2 + 6 j + 3): a      *)
(* prime dividing j divides w, so j is odd and not divisible by 3, and       *)
(* (2 j + 1)^3 + (-1)^3 = 2 r^3 contradicts PBEAL_AP_DESCENT unless          *)
(* 2 j + 1 = -1.                                                             *)
(* CATALAN_CONJ_EULER_PRODUCT: k (k + 1) = 2 w^3 gives k = 1 for such w, by  *)
(* the descent for c = k/2 if k is even and for c = -(k + 1)/2 if k is odd.  *)
(* CATALAN_CONJ_EULER: with x = 2 k + 1 and y = 2 w the equation reads       *)
(* k (k + 1) = 2 w^3; y + 1 is no square, so 3 (y + 1) = s^2 and 3 divides   *)
(* y + 1 (CATALAN_FACTOR_PLUS_CASES), which makes w odd and prime to 3.      *)
(* ------------------------------------------------------------------------- *)

let CATALAN_CONJ_EULER_NONSQUARE = prove
 (`!x y s. 2 <= y /\ x EXP 2 = y EXP 3 + 1 ==> ~(y + 1 = s EXP 2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LE_EXISTS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `v:num` SUBST_ALL_TAC) THEN DISCH_TAC THEN
  SUBGOAL_THEN `s divides x` MP_TAC THENL
   [MATCH_MP_TAC DIVIDES_EXP2_REV THEN EXISTS_TAC `2` THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    SPEC_TAC(`2 + v`,`y:num`) THEN CONV_TAC NUMBER_RULE;
    REWRITE_TAC[divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:num` SUBST_ALL_TAC)] THEN
  MP_TAC(SPECL [`2`; `v EXP 2 + 3 * v + 3`] CATALAN_CONJ_BETWEEN) THEN
  ANTS_TAC THENL
   [EXISTS_TAC `v + 1` THEN REWRITE_TAC[EXP_2] THEN ARITH_TAC;
    DISCH_THEN(MP_TAC o SPEC `t:num`) THEN REWRITE_TAC[]] THEN
  MP_TAC(SPECL [`(2 + v) + 1`; `t EXP 2`; `v EXP 2 + 3 * v + 3`]
    EQ_MULT_LCANCEL) THEN
  REWRITE_TAC[ADD_EQ_0; ARITH_EQ] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC NUM_RING);;

let CATALAN_CONJ_EULER_DESCENT = prove
 (`!(c:int) w. ODD w /\ ~(3 divides w) /\ c * (&2 * c + &1) = &w pow 3
               ==> c = -- &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`c:int`; `&2 * c + &1:int`; `&w:int`]
    PBEAL_AP_INT_COPRIME_CUBE) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [CONV_TAC INTEGER_RULE; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`r:int`; `s:int`] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT2 th) THEN SUBST_ALL_TAC(CONJUNCT1 th)) THEN
  MP_TAC(SPEC `s:int` PBEAL_AP_INT_ODD_CASES) THEN ANTS_TAC THENL
   [MP_TAC(SPECL [`s:int`; `3`] INT_2_DIVIDES_POW) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[INT_2_DIVIDES_ADD; INT_2_DIVIDES_MUL; INT_DIVIDES_REFL;
                ARITH_EQ; PBEAL_AP_INT_NOT_DIVIDES_SMALL];
    DISCH_THEN(X_CHOOSE_THEN `j:int` SUBST_ALL_TAC)] THEN
  SUBGOAL_THEN `(r:int) pow 3 = j * (&4 * j pow 2 + &6 * j + &3)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `&2 * r pow 3 + &1:int = (&2 * j + &1) pow 3` THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  ASM_CASES_TAC `j:int = -- &1` THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `!p. prime p /\ (&p:int) divides j ==> p divides w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC PRIME_DIVEXP THEN EXISTS_TAC `3` THEN
    ASM_REWRITE_TAC[num_divides; GSYM INT_OF_NUM_POW] THEN
    MAP_EVERY UNDISCH_TAC
     [`(&p:int) divides j`;
      `(r:int) pow 3 = j * (&4 * j pow 2 + &6 * j + &3)`;
      `r pow 3 * (&2 * r pow 3 + &1):int = &w pow 3`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MP_TAC(SPECL [`j:int`; `&2 * j + &1:int`; `-- &1:int`; `r:int`]
    PBEAL_AP_DESCENT) THEN
  MATCH_MP_TAC(TAUT `p /\ q ==> (p ==> ~q) ==> r`) THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[PRIME_2; DIVIDES_2; NOT_EVEN];
    ASM_MESON_TAC[PRIME_CONV `prime 3`];
    UNDISCH_TAC `~(j:int = -- &1)` THEN INT_ARITH_TAC;
    CONV_TAC INTEGER_RULE;
    INT_ARITH_TAC;
    UNDISCH_TAC `&2 * r pow 3 + &1:int = (&2 * j + &1) pow 3` THEN
    CONV_TAC INT_RING]);;

let CATALAN_CONJ_EULER_PRODUCT = prove
 (`!k w. ODD w /\ ~(3 divides w) /\ k * (k + 1) = 2 * w EXP 3 ==> k = 1`,
  REPEAT STRIP_TAC THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `c:num` SUBST_ALL_TAC)
   (REWRITE_RULE[EVEN_EXISTS; ODD_EXISTS; ADD1] (SPEC `k:num` EVEN_OR_ODD))
  THENL
   [MP_TAC(SPECL [`&c:int`; `w:num`] CATALAN_CONJ_EULER_DESCENT) THEN
    ASM_REWRITE_TAC[INT_ARITH `x:int = -- &1 <=> x + &1 = &0`];
    MP_TAC(SPECL [`-- &c - &1:int`; `w:num`] CATALAN_CONJ_EULER_DESCENT) THEN
    ASM_REWRITE_TAC[INT_ARITH
     `(-- x - &1) * (&2 * (-- x - &1) + &1):int = (x + &1) * (&2 * x + &1)`;
     INT_ARITH `-- x - &1:int = -- &1 <=> x = &0`]] THEN
  REWRITE_TAC[INT_OF_NUM_MUL; INT_OF_NUM_ADD; INT_OF_NUM_POW;
              INT_OF_NUM_EQ] THEN
  ASM_ARITH_TAC);;

let CATALAN_CONJ_EULER = prove
 (`!x y. 1 <= y /\ x EXP 2 = y EXP 3 + 1 ==> x = 3 /\ y = 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`x:num`; `y:num`; `2`; `3`] CATALAN_SOLUTION_GE_2) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ODD x /\ EVEN y` MP_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC KO_CHAO_X_ODD THEN MAP_EVERY EXISTS_TAC [`3`; `y:num`] THEN
      ASM_REWRITE_TAC[ARITH];
      FIRST_X_ASSUM(MP_TAC o AP_TERM `ODD` o check (is_eq o concl)) THEN
      REWRITE_TAC[ODD_EXP; ODD_ADD; ARITH; NOT_ODD] THEN CONV_TAC TAUT];
    REWRITE_TAC[ODD_EXISTS; EVEN_EXISTS; ADD1]] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `k:num` SUBST_ALL_TAC)
   (X_CHOOSE_THEN `w:num` SUBST_ALL_TAC)) THEN
  MP_TAC(SPECL [`2 * k + 1`; `2 * w`] CATALAN_CONJ_EULER_NONSQUARE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`2`; `3`; `2 * k + 1`; `2 * w`] CATALAN_FACTOR_PLUS_CASES) THEN
  ASM_REWRITE_TAC[ARITH] THEN CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN
  REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `s:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ODD w` ASSUME_TAC THENL
   [UNDISCH_TAC `3 * (2 * w + 1) = s EXP 2` THEN
    DISJ_CASES_THEN (X_CHOOSE_THEN `j:num` SUBST1_TAC)
     (REWRITE_RULE[EVEN_EXISTS; ODD_EXISTS; ADD1] (SPEC `s:num` EVEN_OR_ODD))
    THENL
     [DISCH_THEN(MP_TAC o AP_TERM `ODD`);
      DISCH_THEN(MP_TAC o AP_TERM `ODD` o MATCH_MP (ARITH_RULE
       `3 * (2 * w + 1) = (2 * j + 1) EXP 2
        ==> 3 * w + 1 = 2 * (j * j + j)`))] THEN
    REWRITE_TAC[ODD_EXP; ODD_ADD; ODD_MULT; ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(3 divides w)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ARITH_RULE `~(3 = 1)`; NUMBER_RULE
     `!t w. t divides 2 * w + 1 /\ t divides w ==> t = 1`];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:num`; `w:num`] CATALAN_CONJ_EULER_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [UNDISCH_TAC `(2 * k + 1) EXP 2 = (2 * w) EXP 3 + 1` THEN ARITH_TAC;
    DISCH_THEN SUBST_ALL_TAC] THEN
  UNDISCH_TAC `(2 * 1 + 1) EXP 2 = (2 * w) EXP 3 + 1` THEN
  REWRITE_TAC[MULT_EXP] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[ARITH_RULE `9 = 8 * a + 1 <=> a = 1`; EXP_EQ_1; ARITH_EQ] THEN
  DISCH_THEN SUBST1_TAC THEN CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* Ko Chao's case: the factorization.                                        *)
(*                                                                           *)
(* CATALAN_CONJ_KO_CHAO_KEY: let q be an odd prime, z an integer and d an    *)
(* even positive number with z - 1 = e d, e^2 = 1, and                       *)
(* z^q - 1 = e 2^(q-2) a^q. By CATALAN_GEOM_ODD, z^q - 1 = (z - 1) f with    *)
(* f = q modulo z - 1, and modulo q^2 if q divides z - 1; so                 *)
(* d f = 2^(q-2) a^q, and f = m is a natural number. As m = q modulo the     *)
(* even number d, m is odd; hence 2^(q-2) divides d, d = 2^(q-2) u, and      *)
(* u m = a^q, and CATALAN_FACTOR_ABSTRACT gives u = r^q, or q u = r^q with   *)
(* q dividing r.                                                             *)
(* CATALAN_CONJ_KO_CHAO_FACTOR: for b odd this is used with z = -b, e = -1   *)
(* and d = b + 1 if 2^(q-2) a^q = b^q + 1, and with z = b, e = 1 and         *)
(* d = b - 1 if b^q = 2^(q-2) a^q + 1 (then b >= 2, since a >= 1).           *)
(* ------------------------------------------------------------------------- *)

let CATALAN_CONJ_KO_CHAO_KEY = prove
 (`!q a d (z:int) e.
        prime q /\ ODD q /\ EVEN d /\ ~(d = 0) /\ e pow 2 = &1 /\
        z - &1 = e * &d /\
        z pow q - &1 = e * &(2 EXP (q - 2) * a EXP q)
        ==> ?u r. 0 < u /\ d = 2 EXP (q - 2) * u /\
                  (u = r EXP q \/ q * u = r EXP q /\ q divides r)`,
  REPEAT GEN_TAC THEN ABBREV_TAC `t = 2 EXP (q - 2) * a EXP q` THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`z:int`; `q:num`] CATALAN_GEOM_ODD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:int` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `&d * f:int = &t` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(e * &d) * f:int = e * &t`; `(e:int) pow 2 = &1`] THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0:int <= f` MP_TAC THENL
   [MATCH_MP_TAC CATALAN_INT_QUOT_NONNEG THEN
    MAP_EVERY EXISTS_TAC [`&d:int`; `&t:int`] THEN
    ASM_REWRITE_TAC[INT_POS; INT_OF_NUM_LT; LT_NZ];
    REWRITE_TAC[GSYM INT_OF_NUM_EXISTS] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC)] THEN
  SUBGOAL_THEN
   `d * m = t /\ (m == q) (mod d) /\
    (q divides d ==> (m == q) (mod (q EXP 2)))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[num_congruent; num_divides; GSYM INT_OF_NUM_EQ;
                GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_POW] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [UNDISCH_TAC `(&m:int == &q) (mod (e * &d))` THEN
      CONV_TAC INTEGER_RULE;
      DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC `(&q:int) divides &d` THEN CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  SUBGOAL_THEN `2 EXP (q - 2) divides d` MP_TAC THENL
   [MATCH_MP_TAC(NUMBER_RULE
     `!c d m e. coprime(c,m) /\ d * m = c * e ==> c divides d`) THEN
    MAP_EVERY EXISTS_TAC [`m:num`; `a EXP q`] THEN
    ASM_REWRITE_TAC[COPRIME_LEXP] THEN DISJ1_TAC THEN
    MATCH_MP_TAC(NUMBER_RULE
     `!s m q d. (m == q) (mod d) /\ s divides d /\ coprime(s,q)
                ==> coprime(s,m)`) THEN
    MAP_EVERY EXISTS_TAC [`q:num`; `d:num`] THEN
    ASM_REWRITE_TAC[DIVIDES_2; COPRIME_2];
    GEN_REWRITE_TAC LAND_CONV [divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:num` SUBST_ALL_TAC)] THEN
  MP_TAC(SPECL [`q:num`; `q:num`; `u:num`; `m:num`; `a:num`]
    CATALAN_FACTOR_ABSTRACT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(SPECL [`2 EXP (q - 2)`; `u * m`; `a EXP q`] EQ_MULT_LCANCEL) THEN
      ASM_REWRITE_TAC[EXP_EQ_0; ARITH_EQ; MULT_ASSOC];
      UNDISCH_TAC `(m == q) (mod (2 EXP (q - 2) * u))` THEN
      SPEC_TAC(`2 EXP (q - 2)`,`c:num`) THEN CONV_TAC NUMBER_RULE;
      DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[DIVIDES_LMUL]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`u:num`; `r:num`] THEN
  UNDISCH_TAC `~(2 EXP (q - 2) * u = 0)` THEN
  SIMP_TAC[MULT_EQ_0; DE_MORGAN_THM; LT_NZ] THEN DISCH_THEN(K ALL_TAC) THEN
  ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
  MATCH_MP_TAC PRIME_DIVEXP THEN EXISTS_TAC `q:num` THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  CONV_TAC NUMBER_RULE);;

let CATALAN_CONJ_KO_CHAO_FACTOR = prove
 (`!q a b. prime q /\ ODD q /\ 1 <= a /\ ODD b /\
           (2 EXP (q - 2) * a EXP q = b EXP q + 1 \/
            b EXP q = 2 EXP (q - 2) * a EXP q + 1)
           ==> ?u r. 0 < u /\
                     (u = r EXP q \/ q * u = r EXP q /\ q divides r) /\
                     (b + 1 = 2 EXP (q - 2) * u /\
                      2 EXP (q - 2) * a EXP q = b EXP q + 1 \/
                      b = 2 EXP (q - 2) * u + 1 /\
                      b EXP q = 2 EXP (q - 2) * a EXP q + 1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
   [MP_TAC(SPECL [`q:num`; `a:num`; `b + 1`; `-- &b:int`; `-- &1:int`]
      CATALAN_CONJ_KO_CHAO_KEY) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[EVEN_ADD; ARITH; GSYM NOT_ODD; ADD_EQ_0; INT_POW_NEG;
                      INT_POW_ONE; GSYM INT_OF_NUM_ADD;
                      GSYM INT_OF_NUM_POW] THEN
      INT_ARITH_TAC;
      ALL_TAC];
    MP_TAC(SPECL [`b:num`; `2 EXP (q - 2) * a EXP q`; `q:num`; `1`]
      CATALAN_SOLUTION_GE_2) THEN
    ASM_SIMP_TAC[EXP_1; PRIME_GE_2; LE_1; MULT_EQ_0; EXP_EQ_0; ARITH_EQ] THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`q:num`; `a:num`; `b - 1`; `&b:int`; `&1:int`]
      CATALAN_CONJ_KO_CHAO_KEY) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[EVEN_SUB; ARITH; GSYM NOT_ODD; SUB_EQ_0; INT_OF_NUM_POW;
                   INT_POW_ONE; GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_SUB;
                   ARITH_RULE `2 <= b ==> 1 <= b /\ ~(b <= 1)`] THEN
      INT_ARITH_TAC;
      ALL_TAC]] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `u:num` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `r:num` THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* From the factorization to a finite list.                                  *)
(*                                                                           *)
(* CATALAN_CONJ_KO_CHAO_LISTS: let h <= n^q (so b < n below the height h),   *)
(* let n be below 2^(q-2) m^q and below 2^(q-2) q^(q-1) k^q, let the list l  *)
(* have the numbers i^q for 0 < i < m and q^(q-1) j^q for 0 < j < k, and     *)
(* for every u of l let neither 4 ((2^(q-2) u - 1)^q + 1) nor                *)
(* 4 ((2^(q-2) u + 1)^q - 1) be a q-th power; then there are no a >= 1 and   *)
(* b odd with b^q < h and 2^(q-2) a^q, b^q consecutive. Indeed the number u  *)
(* of the factorization is a member of l (BEAL_FERMAT_DIRECT_VALUES), and    *)
(* (2 a)^q = 4 * 2^(q-2) a^q is one of the two numbers for this u.           *)
(* ------------------------------------------------------------------------- *)

let CATALAN_CONJ_KO_CHAO_LISTS = prove
 (`!q h n m k l.
        prime q /\ ODD q /\ h <= n EXP q /\
        n < 2 EXP (q - 2) * m EXP q /\
        n < 2 EXP (q - 2) * q EXP (q - 1) * k EXP q /\
        (!i. 0 < i /\ i < m ==> MEM (i EXP q) l) /\
        (!j. 0 < j /\ j < k ==> MEM (q EXP (q - 1) * j EXP q) l) /\
        ALL (\u. (!z. ~(z EXP q =
                        4 * ((2 EXP (q - 2) * u - 1) EXP q + 1))) /\
                 (!z. ~(z EXP q =
                        4 * ((2 EXP (q - 2) * u + 1) EXP q - 1)))) l
        ==> !a b. 1 <= a /\ ODD b /\ b EXP q < h
                  ==> ~(2 EXP (q - 2) * a EXP q = b EXP q + 1 \/
                        b EXP q = 2 EXP (q - 2) * a EXP q + 1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(SPECL [`q:num`; `a:num`; `b:num`] CATALAN_CONJ_KO_CHAO_FACTOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num` (X_CHOOSE_THEN `r:num`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sign"))))) THEN
  SUBGOAL_THEN `b < n` ASSUME_TAC THENL
   [MP_TAC(SPECL [`b:num`; `n:num`; `q:num`] EXP_MONO_LT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `MEM (u:num) l` ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_FERMAT_DIRECT_VALUES THEN
    MAP_EVERY EXISTS_TAC [`q:num`; `m:num`; `k:num`; `r:num`] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `2 EXP (q - 2) * u < 2 EXP (q - 2) * m EXP q /\
      2 EXP (q - 2) * u < 2 EXP (q - 2) * q EXP (q - 1) * k EXP q`
    MP_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[LT_MULT_LCANCEL]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `u:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN(MP_TAC o SPEC `2 * a`)) THEN
  SUBGOAL_THEN `(2 * a) EXP q = 4 * 2 EXP (q - 2) * a EXP q` SUBST1_TAC THENL
   [REWRITE_TAC[MULT_EXP; MULT_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC KO_CHAO_EXP2_SPLIT THEN ASM_SIMP_TAC[PRIME_GE_2];
    ALL_TAC] THEN
  REMOVE_THEN "sign" (DISJ_CASES_THEN
   (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[ADD_SUB]);;

(* ------------------------------------------------------------------------- *)
(* The exponents 5, 7, 11 and 13: the lists and the evaluation. The          *)
(* exponents from 17 on.                                                     *)
(*                                                                           *)
(* The height is 2^132 for every exponent.                                   *)
(* q = 5: 2^132 <= 90000000^5, so b < 90000000, which is below 2^3 26^5 and  *)
(* below 2^3 5^4 8^5: the list has i^5 for i <= 25 and 5^4 j^5 for j <= 7,   *)
(* 32 values of u, and the 64 numbers 4 ((8 u - 1)^5 + 1) and                *)
(* 4 ((8 u + 1)^5 - 1) are no fifth powers.                                  *)
(* q = 7: 2^132 <= 475000^7, and 475000 is below 2^5 4^7 and below 2^5 7^6:  *)
(* the list is [1; 2^7; 3^7], six numbers.                                   *)
(* q = 11: 2^132 = 4096^11, and 4096 is below 2^9 2^11 and below 2^9 11^10:  *)
(* the list is [1], and the two numbers are 4 (511^11 + 1) and               *)
(* 4 (513^11 - 1).                                                           *)
(* q = 13: 2^132 <= 2047^13, and 2047 is below 2^11: the list is empty.      *)
(* The hypotheses of CATALAN_CONJ_KO_CHAO_LISTS are closed formulas and are  *)
(* evaluated: the bounded quantifiers are expanded, the membership in the    *)
(* list is decided, and each of the 72 numbers is shown to lie strictly      *)
(* between two consecutive q-th powers (CATALAN_CONJ_BETWEEN and             *)
(* CATALAN_CONJ_ROOT_TAC).                                                   *)
(* q >= 17: 2^132 <= (2^(q-3))^q, since 132 <= 14 * 17 <= (q - 3) q, so      *)
(* b < 2^(q-3), which is below 2^(q-2): the list is empty, and nothing is    *)
(* computed.                                                                 *)
(* ------------------------------------------------------------------------- *)

let CATALAN_CONJ_KO_CHAO_SMALL = prove
 (`!q. q = 5 \/ q = 7 \/ q = 11 \/ q = 13
       ==> !a b. 1 <= a /\ ODD b /\ b EXP q < 2 EXP 132
                 ==> ~(2 EXP (q - 2) * a EXP q = b EXP q + 1 \/
                       b EXP q = 2 EXP (q - 2) * a EXP q + 1)`,
  GEN_TAC THEN DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  MATCH_MP_TAC CATALAN_CONJ_KO_CHAO_LISTS THENL
   [MAP_EVERY EXISTS_TAC
     [`90000000`; `26`; `8`;
      `[1; 32; 243; 1024; 3125; 7776; 16807; 32768; 59049; 100000; 161051;
        248832; 371293; 537824; 759375; 1048576; 1419857; 1889568; 2476099;
        3200000; 4084101; 5153632; 6436343; 7962624; 9765625;
        625; 20000; 151875; 640000; 1953125; 4860000; 10504375]`];
    MAP_EVERY EXISTS_TAC [`475000`; `4`; `1`; `[1; 128; 2187]`];
    MAP_EVERY EXISTS_TAC [`4096`; `2`; `1`; `[1]`];
    MAP_EVERY EXISTS_TAC [`2047`; `1`; `1`; `[]:num list`]] THEN
  REWRITE_TAC[TAUT `a /\ b ==> c <=> b ==> a ==> c`] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN
  REWRITE_TAC[ALL; MEM] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC CATALAN_CONJ_BETWEEN THEN
  CATALAN_CONJ_ROOT_TAC);;

let CATALAN_CONJ_KO_CHAO_LARGE = prove
 (`!q. prime q /\ 17 <= q
       ==> !a b. 1 <= a /\ ODD b /\ b EXP q < 2 EXP 132
                 ==> ~(2 EXP (q - 2) * a EXP q = b EXP q + 1 \/
                       b EXP q = 2 EXP (q - 2) * a EXP q + 1)`,
  GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC CATALAN_CONJ_KO_CHAO_LISTS THEN
  MAP_EVERY EXISTS_TAC [`2 EXP (q - 3)`; `1`; `1`; `[]:num list`] THEN
  ASM_REWRITE_TAC[ALL; MEM; EXP_ONE; MULT_CLAUSES; EXP_EXP; LE_EXP; LT_EXP;
                  ARITH_EQ; LE_REFL; ARITH_RULE `~(0 < i /\ i < 1)`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(DISJ_CASES_TAC o MATCH_MP PRIME_ODD) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `14 * 17` THEN
    CONJ_TAC THENL [ARITH_TAC; MATCH_MP_TAC LE_MULT2 THEN ASM_ARITH_TAC];
    ASM_ARITH_TAC;
    MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2 EXP (q - 2) * 1` THEN
    REWRITE_TAC[LE_MULT_LCANCEL; ARITH_RULE `1 <= n <=> ~(n = 0)`;
                EXP_EQ_0] THEN
    REWRITE_TAC[MULT_CLAUSES; LT_EXP] THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Ko Chao's case.                                                           *)
(*                                                                           *)
(* CATALAN_CONJ_KO_CHAO_FULL: 2^(q-2) a^q is k-full for k <= q - 2 (the      *)
(* index of a prime in a product is the sum of the indices).                 *)
(* CATALAN_CONJ_KO_CHAO: for the numbers a, b of KO_CHAO_DESCENT the number  *)
(* 2^(q-2) a^q is 3-full and b^q is 5-full, since q >= 5, so b^q < 2^132     *)
(* (CATALAN_CONJ_BOUND); and a prime q >= 5 is 5, 7, 11, 13 or at least 17.  *)
(* ------------------------------------------------------------------------- *)

let CATALAN_CONJ_KO_CHAO_FULL = prove
 (`!q a k. 1 <= a /\ k + 2 <= q
           ==> beal_full k (2 EXP (q - 2) * a EXP q)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`2`; `k:num`; `q - 2`] BEAL_FULL_POW_LE) THEN
  MP_TAC(SPECL [`a:num`; `k:num`; `q:num`] BEAL_FULL_POW_LE) THEN
  REWRITE_TAC[beal_full] THEN
  ASM_SMT_TAC[INDEX_MUL; PRIME_DIVPROD; EXP_EQ_0]);;

let CATALAN_CONJ_KO_CHAO = prove
 (`!q x y. prime q /\ 5 <= q /\ 1 <= y ==> ~(x EXP 2 = y EXP q + 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `ODD q` ASSUME_TAC THENL
   [FIRST_ASSUM(DISJ_CASES_TAC o MATCH_MP PRIME_ODD) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`x:num`; `y:num`; `2`; `q:num`] CATALAN_SOLUTION_GE_2) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`q:num`; `x:num`; `y:num`] KO_CHAO_DESCENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num`
   (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) THEN
  SUBGOAL_THEN `b EXP q < 2 EXP 132` ASSUME_TAC THENL
   [MATCH_MP_TAC CATALAN_CONJ_BOUND THEN
    EXISTS_TAC `2 EXP (q - 2) * a EXP q` THEN
    ASM_SIMP_TAC[CATALAN_CONJ_KO_CHAO_FULL; BEAL_FULL_POW_LE; LE_1; ARITH];
    ALL_TAC] THEN
  ASM_CASES_TAC `17 <= q` THENL
   [MP_TAC(SPEC `q:num` CATALAN_CONJ_KO_CHAO_LARGE) THEN ASM_REWRITE_TAC[];
    MP_TAC(SPEC `q:num` CATALAN_CONJ_KO_CHAO_SMALL) THEN ANTS_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`prime q`; `5 <= q`; `~(17 <= q)`] THEN
      REWRITE_TAC[NOT_LE] THEN SPEC_TAC(`q:num`,`q:num`) THEN
      CONV_TAC EXPAND_CASES_CONV THEN
      CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC]] THEN
  DISCH_THEN(MP_TAC o SPECL [`a:num`; `b:num`]) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The theorem: the exponent n is even, or n = q n1 with an odd prime q,     *)
(* and m = p m1 with p = 2 or an odd prime p; then x^m1 and y^n1 are a       *)
(* solution for the exponents p and q.                                       *)
(* ------------------------------------------------------------------------- *)

let CATALAN_CONJECTURE = prove
 (`!x y m n. 1 <= y /\ 2 <= m /\ 2 <= n /\ x EXP m = y EXP n + 1
             ==> x = 3 /\ y = 2 /\ m = 2 /\ n = 3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `EVEN n` THENL
   [ASM_MESON_TAC[CATALAN_EVEN_EXPONENT]; ALL_TAC] THEN
  MP_TAC(SPEC `n:num` CATALAN_ODD_PRIME_FACTOR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM NOT_EVEN] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[divides; RIGHT_AND_EXISTS_THM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`q:num`; `n1:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  SUBGOAL_THEN `?p m1. m = p * m1 /\ (p = 2 \/ prime p /\ ODD p)`
  MP_TAC THENL
   [ASM_CASES_TAC `EVEN m` THENL
     [EXISTS_TAC `2` THEN ASM_REWRITE_TAC[GSYM EVEN_EXISTS];
      MP_TAC(SPEC `m:num` CATALAN_ODD_PRIME_FACTOR) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[GSYM NOT_EVEN] THEN ASM_ARITH_TAC;
        REWRITE_TAC[divides] THEN MESON_TAC[]]];
    REWRITE_TAC[LEFT_IMP_EXISTS_THM]] THEN
  MAP_EVERY X_GEN_TAC [`p:num`; `m1:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(x EXP m1) EXP p = (y EXP n1) EXP q + 1 /\ 1 <= y EXP n1`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[EXP_EXP; ARITH_RULE `1 <= a <=> ~(a = 0)`; EXP_EQ_0] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC o
    check (is_disj o concl))
  THENL
   [ASM_CASES_TAC `q = 3` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      MP_TAC(SPECL [`x EXP m1`; `y EXP n1`] CATALAN_CONJ_EULER) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(SPECL [`x:num`; `m1:num`] PRIME_EXP) THEN
      MP_TAC(SPECL [`y:num`; `n1:num`] PRIME_EXP) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN
      REWRITE_TAC[] THEN REPEAT(DISCH_THEN(SUBST_ALL_TAC o CONJUNCT2)) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[EXP_1]) THEN ASM_REWRITE_TAC[ARITH];
      MP_TAC(SPECL [`q:num`; `x EXP m1`; `y EXP n1`] CATALAN_CONJ_KO_CHAO) THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[PRIME_GE_2; ODD_EXISTS; ADD1]];
    MP_TAC(SPECL [`p:num`; `q:num`; `x EXP m1`; `y EXP n1`]
      CATALAN_CONJ_ODD_PRIMES) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The form over the integers. CATALAN_CONJ_ABS: the theorem for the         *)
(* absolute values of two integers, v nonzero. In CATALAN_CONJECTURE_INT     *)
(* it is used for x, y if y^n >= 0 and for y, x if y^n < 0.                  *)
(* ------------------------------------------------------------------------- *)

let CATALAN_CONJ_ABS = prove
 (`!(u:int) (v:int) k l.
        ~(v = &0) /\ 2 <= k /\ 2 <= l /\
        abs(u pow k) = abs(v pow l) + &1
        ==> abs u = &3 /\ abs v = &2 /\ k = 2 /\ l = 3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`num_of_int(abs u)`; `num_of_int(abs v)`; `k:num`; `l:num`]
    CATALAN_CONJECTURE) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_ADD;
              GSYM INT_OF_NUM_POW] THEN
  SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN
  ASM_REWRITE_TAC[GSYM INT_ABS_POW; INT_OF_NUM_EQ] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_INT_ARITH_TAC);;

let CATALAN_CONJECTURE_INT = prove
 (`!(x:int) (y:int) m n.
        ~(x = &0) /\ ~(y = &0) /\ 2 <= m /\ 2 <= n /\
        x pow m - y pow n = &1
        ==> (x = &3 \/ x = -- &3) /\ y = &2 /\ m = 2 /\ n = 3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `&0:int <= y pow n` THENL
   [MP_TAC(SPECL [`x:int`; `y:int`; `m:num`; `n:num`] CATALAN_CONJ_ABS) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 SUBST_ALL_TAC SUBST_ALL_TAC))) THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `y:int = &2 \/ y = -- &2` (DISJ_CASES_THEN SUBST_ALL_TAC)
    THENL
     [ASM_INT_ARITH_TAC;
      REWRITE_TAC[];
      UNDISCH_TAC `&0:int <= (-- &2) pow 3` THEN CONV_TAC INT_REDUCE_CONV];
    MP_TAC(SPECL [`y:int`; `x:int`; `n:num`; `m:num`] CATALAN_CONJ_ABS) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN UNDISCH_TAC `~(&0:int <= y pow n)` THEN
    ASM_REWRITE_TAC[INT_POW_2; INT_LE_SQUARE]]);;

prioritize_real();;
prioritize_num();;
