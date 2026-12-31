(* ========================================================================= *)
(* The density in Artin's conjecture on primitive roots for a base a: the    *)
(* main term of Hooley's sieve as a product over the primes, its limit, and  *)
(* the positivity of the limit.                                              *)
(*                                                                           *)
(*   ARTIN_EULER_PRODUCT_MULTIPLES                                           *)
(*     |- !f m D. real_multiplicative f /\ D divides primorial m             *)
(*                ==> sum {k | k divides primorial m /\ D divides k} f =     *)
(*                    f D *                                                  *)
(*                    product {q | prime q /\ q <= m /\ ~(q divides D)}      *)
(*                            (\q. &1 + f q)                                 *)
(*   ARTIN_MAIN_TERM                                                         *)
(*     |- !h s m.                                                            *)
(*          ODD h /\ squarefree(num_of_int(abs s)) /\                        *)
(*          2 * num_of_int(abs s) <= m                                       *)
(*          ==> sum {k | k divides primorial m}                              *)
(*                  (\k. mobius k * &(gcd(h,k) * eps) / &(k * phi k)) =      *)
(*              E * product {q | prime q /\ q <= m} loc                      *)
(*   ARTIN_CORRECTION_POS                                                    *)
(*     |- !h s. squarefree(num_of_int(abs s)) /\ ~(s = &1) ==> &2 / &3 <= E  *)
(*   ARTIN_LOCAL_PRODUCT                                                     *)
(*     |- !h m. ~(h = 0) /\ h <= m                                           *)
(*              ==> product {q | prime q /\ q <= m} loc =                    *)
(*                  product {q | prime q /\ q divides h}                     *)
(*                          (\q. &q * (&q - &2) / (&q pow 2 - &q - &1)) *    *)
(*                  product {q | prime q /\ q <= m}                          *)
(*                          (\q. &1 - inv(&q * (&q - &1)))                   *)
(*   ARTIN_LOCAL_POS                                                         *)
(*     |- !h. ODD h                                                          *)
(*            ==> &0 < product {q | prime q /\ q divides h}                  *)
(*                             (\q. &q * (&q - &2) / (&q pow 2 - &q - &1))   *)
(*   ARTIN_LOCAL_LIMIT                                                       *)
(*     |- !h A. ~(h = 0) /\                                                  *)
(*              ((\N. product {q | prime q /\ q <= N}                        *)
(*                            (\q. &1 - inv(&q * (&q - &1)))) ---> A)        *)
(*              sequentially                                                 *)
(*              ==> ((\N. product {q | prime q /\ q <= N} loc)               *)
(*                   ---> product {q | prime q /\ q divides h}               *)
(*                                (\q. &q * (&q - &2) /                      *)
(*                                     (&q pow 2 - &q - &1)) * A)            *)
(*                  sequentially                                             *)
(*   ARTIN_DENSITY_CONSTANT                                                  *)
(*     |- !h s. ODD h /\ squarefree(num_of_int(abs s)) /\ ~(s = &1)          *)
(*              ==> ?A B. &0 < A /\                                          *)
(*                        ((\N. E * product {q | prime q /\ q <= N} loc)     *)
(*                         ---> A) sequentially /\                           *)
(*                        !m. h <= m /\ 2 * num_of_int(abs s) <= m           *)
(*                            ==> abs(sum {k | k divides primorial m}        *)
(*                                        (\k. mobius k *                    *)
(*                                             &(gcd(h,k) * eps) /           *)
(*                                             &(k * phi k)) - A)            *)
(*                                <= B / &m                                  *)
(*                                                                           *)
(* In this comment eps stands for the term                                   *)
(*   (if EVEN k /\ (s == &1) (mod &4) /\ s divides &k then 2 else 1),        *)
(* E for                                                                     *)
(*   (if (s == &1) (mod &4)                                                  *)
(*    then &1 - mobius(num_of_int(abs s)) *                                  *)
(*              product {q | prime q /\ &q divides s}                        *)
(*                      (\q. &(gcd(h,q)) / (&q * (&q - &1) - &(gcd(h,q))))   *)
(*    else &1)                                                               *)
(* and loc for (\q. &1 - &(gcd(h,q)) / (&q * (&q - &1))); the theorems have  *)
(* these terms written out.                                                  *)
(*                                                                           *)
(* In the usual notation. Let a be an integer other than -1 that is not a    *)
(* square, h a natural number whose prime divisors are the primes q for      *)
(* which a is a q-th power (h is odd, as a is not a square), and s the       *)
(* squarefree part of a with its sign: a = s c^2 with |s| squarefree (s is   *)
(* not 1). For a squarefree k the field Q(zeta_k, a^(1/k)) has the degree    *)
(* k phi(k) / (gcd(h,k) eps(k)), where eps(k) = 2 if k is even,              *)
(* s == 1 (mod 4) and s divides k, and eps(k) = 1 if not (KUMMER_DEGREE of   *)
(* Extras/kummer_degree.ml). So Hooley's sieve for the primes that have a as *)
(* a primitive root has the main term Li(x) times                            *)
(*                                                                           *)
(*   S(m) = the sum of mu(k) gcd(h,k) eps(k) / (k phi(k)) over the divisors  *)
(*          k of the product of the primes up to m,                          *)
(*                                                                           *)
(* and this file shows what S(m) is and where it tends. For m >= 2 |s|       *)
(*                                                                           *)
(*   S(m) = E L(m),   L(m) = the product of the 1 - gcd(h,q) / (q (q - 1))   *)
(*                           over the primes q <= m.                         *)
(*                                                                           *)
(* The factor of L(m) at q is 1 - 1/(q - 1) if q divides h and               *)
(* 1 - 1/(q (q - 1)) if not. The number E is 1 unless s == 1 (mod 4), when   *)
(*                                                                           *)
(*   E = 1 - mu(|s|) (the product of the g / (q (q - 1) - g), g = gcd(h,q),  *)
(*                    over the primes q that divide s);                      *)
(*                                                                           *)
(* here the factor at q is 1/(q - 2) if q divides h and 1/(q^2 - q - 1) if   *)
(* not. E is at least 2/3 for every s other than 1, and 0 for s = 1. For     *)
(* m >= h the product L(m) is R times the product of the 1 - 1/(q (q - 1))   *)
(* over the primes q <= m, where R is the product of the numbers             *)
(* q (q - 2) / (q^2 - q - 1) over the primes q that divide h; R is positive  *)
(* as h is odd. Those products decrease to Artin's constant                  *)
(* A0 = 0.3739558... and exceed it by at most 1/m (ARTIN_CONSTANT of         *)
(* Extras/hooley_sieve.ml). So S(m) tends to A = E R A0 > 0, a positive      *)
(* rational multiple of Artin's constant, and |S(m) - A| <= E R / m for      *)
(* m >= h and m >= 2 |s|. That a is not a square is used twice: h is odd, so *)
(* that the factor of L(m) at 2 is 1/2 and not 0, and s is not 1, so that E  *)
(* is not 0.                                                                 *)
(*                                                                           *)
(* The sieve is that of C. Hooley ("On Artin's conjecture", Journal fuer die *)
(* reine und angewandte Mathematik 225 (1967), 209-220), who proved Artin's  *)
(* conjecture from the Riemann hypothesis for the Dedekind zeta functions of *)
(* the fields above. The theorem for every base a, that the primes p for     *)
(* which a is a primitive root modulo p have the density A, is in            *)
(* Extras/artin_conjecture.ml, and the sieve in Extras/hooley_sieve.ml and   *)
(* Extras/artin_primitive_roots.ml. This file has the arithmetic of the main *)
(* term, which needs neither a number field nor a zeta function. In the      *)
(* statements:                                                               *)
(*                                                                           *)
(* - h, k, m, q, D, N are natural numbers and s is an integer; no base a     *)
(*   occurs: h and s are any numbers with the properties stated.             *)
(*   num_of_int(abs s) is |s| as a natural number. & embeds the natural      *)
(*   numbers in the integers where s occurs (&q divides s, s divides &k,     *)
(*   s = &1 and (s == &1) (mod &4), the congruence of integers) and in the   *)
(*   real numbers everywhere else.                                           *)
(* - primorial m (Sieve/bernoulli_primorial.ml of HOL Light) is the product  *)
(*   of the primes up to m; its divisors are the squarefree numbers whose    *)
(*   prime factors are all at most m. mobius is the Moebius function with    *)
(*   real values, and real_multiplicative f says that f 1 = &1 and           *)
(*   f(m * n) = f m * f n for coprime m and n (Library/multiplicative.ml).   *)
(*   phi is Euler's function, and squarefree n says that no square other     *)
(*   than 1 divides n, so that 0 is not squarefree (Library/pocklington.ml). *)
(* - product t f is the product of the real numbers f q for q in the finite  *)
(*   set t (Library/products.ml), inv x is 1/x, and (x ---> A) sequentially  *)
(*   is the convergence of a real sequence (Multivariate/realanalysis.ml).   *)
(* - In ARTIN_MAIN_TERM the hypotheses on h and m are used only if           *)
(*   s == 1 (mod 4); the second makes 2 |s| a divisor of primorial m. In     *)
(*   ARTIN_DENSITY_CONSTANT the proof takes A = E R A0 and B = E R.          *)
(*                                                                           *)
(* The proofs, in the order of the file.                                     *)
(*                                                                           *)
(* Multiplicative functions. Let f be multiplicative and P = primorial m. P  *)
(* is squarefree, and the sum of f over the divisors of P is the product of  *)
(* the 1 + f(q) over the primes q <= m (ARTIN_PRIMORIAL_SQUAREFREE and       *)
(* ARTIN_EULER_PRODUCT_GEN of Extras/hooley_sieve.ml). For a divisor D of P  *)
(* the divisors of P that are multiples of D are the numbers D j with j a    *)
(* divisor of P prime to D, and f(D j) = f(D) f(j). The function that is f   *)
(* at the numbers prime to D and 0 at the others is multiplicative too, and  *)
(* its sum over the divisors of P is the product of the 1 + f(q) over the    *)
(* primes q <= m that do not divide D (ARTIN_EULER_PRODUCT_MULTIPLES). At a  *)
(* squarefree number n a multiplicative function is the product of its       *)
(* values at the primes that divide n, by induction on n: n = p r with a     *)
(* prime p that does not divide r (ARTIN_MAIN_SQUAREFREE). Now let c be a    *)
(* function with c(q) (1 + f(q)) = f(q) at the primes q that divide D. Then  *)
(* f(D) is the product of the c(q) times the product of the 1 + f(q) over    *)
(* these q, and the sum of f over the multiples of D is the product of the   *)
(* c(q) times the product of the 1 + f(q) over all primes q <= m. The sum of *)
(* f(k) e(k) over the divisors k of P, with e(k) = 2 for the multiples of D  *)
(* and e(k) = 1 for the others, is the sum of f over all the divisors plus   *)
(* its sum over the multiples of D (ARTIN_MAIN_DOUBLE).                      *)
(*                                                                           *)
(* The function of the main term. f(k) = mu(k) gcd(h,k) / (k phi(k)) is      *)
(* multiplicative, as mu, phi and gcd(h,.) are (ARTIN_MAIN_MULTIPLICATIVE).  *)
(* At a prime q, where mu(q) = -1 and phi(q) = q - 1, the number 1 + f(q) is *)
(* the local factor 1 - g / (q (q - 1)), g = gcd(h,q) (ARTIN_LOCAL_FACTOR).  *)
(* Let c = g / (q (q - 1) - g). For q = 2 and an odd h, g = 1 and c = 1. For *)
(* q >= 3, 1 <= g <= q and q (q - 3) >= 0, so that q (q - 1) - g >= q > 0    *)
(* and 0 < c <= 1; for q >= 5, q (q - 5) >= 0 and c <= 1/3. In both cases    *)
(* -c (1 + f(q)) = f(q) (ARTIN_CORRECTION_FACTOR).                           *)
(*                                                                           *)
(* The integer s. s divides k exactly if |s| does, and q divides s exactly   *)
(* if it divides |s| (ARTIN_CORRECTION_DIVIDES). If s == 1 (mod 4), then s   *)
(* has the remainder 1 modulo 2, so that |s| is odd; and |s| = 1 only for    *)
(* s = 1, as -1 has the remainder 3 modulo 4 (ARTIN_CORRECTION_ODD).         *)
(*                                                                           *)
(* The main term. If s is not 1 modulo 4, then eps = 1 and E = 1, and the    *)
(* statement is the product formula for f. If it is, let n = |s| and         *)
(* D = 2 n. As n is odd, "k is even and s divides k" says that D divides k;  *)
(* and D is squarefree with all its prime factors at most D <= m, so that D  *)
(* divides P (SQUAREFREE_DIVIDES). ARTIN_MAIN_DOUBLE with the function -c    *)
(* gives S(m) as L(m) times 1 + the product of the -c(q) over the primes q   *)
(* that divide 2 n. These are 2, where c = 1 as h is odd, and the primes     *)
(* that divide n; the product of the -c(q) over the latter is (-1)^j times   *)
(* the product of the c(q), j being their number, and (-1)^j is mu(n) by     *)
(* the definition of the Moebius function (ARTIN_MAIN_TERM).                 *)
(*                                                                           *)
(* The correction. Let s == 1 (mod 4), s other than 1, n = |s| and t the set *)
(* of the primes that divide n. They are odd, so that 0 < c(q) <= 1 on t,    *)
(* and c(q) <= 1/3 for q other than 3. If t has a prime p other than 3, the  *)
(* product of c over t is not negative and at most the product of the        *)
(* function that is 1/3 at p and 1 elsewhere, which is 1/3; with             *)
(* |mu(n)| <= 1 this gives E >= 2/3. If not, t is empty or {3}. As n is the  *)
(* product of the primes in t (SQUAREFREE_EXPAND), in the first case n = 1,  *)
(* which cannot be as s is not 1, and in the second mu(n) = -1 and           *)
(* E = 1 + c(3) > 1 (ARTIN_CORRECTION_POS).                                  *)
(*                                                                           *)
(* The local products. For h other than 0 the primes that divide h are at    *)
(* most h. At such a prime q the factor 1 - q / (q (q - 1)) of L(m) is       *)
(* q (q - 2) / (q^2 - q - 1) times 1 - 1/(q (q - 1)), where                  *)
(* q^2 - q - 1 > 0 as q (q - 2) >= 0; at the other primes gcd(h,q) = 1       *)
(* (GCD_PRIME_CASES) and the two factors are the same. So for m >= h the     *)
(* product L(m) is R times the product of the 1 - 1/(q (q - 1))              *)
(* (ARTIN_LOCAL_PRODUCT). For an odd h the primes that divide h are at       *)
(* least 3 and the factors of R are positive (ARTIN_LOCAL_POS). If the       *)
(* products of the 1 - 1/(q (q - 1)) tend to A, then the L(N), which are R   *)
(* times these from N = h on, tend to R A (ARTIN_LOCAL_LIMIT).               *)
(*                                                                           *)
(* The limit. Let A0 be the number of ARTIN_CONSTANT, u(m) the product of    *)
(* the 1 - 1/(q (q - 1)) over the primes q <= m, h odd and E > 0. Then       *)
(* E L(N) tends to E R A0 > 0, and for m >= h, where m >= 1 and              *)
(* A0 <= u(m) <= A0 + 1/m,                                                   *)
(* 0 <= E L(m) - E R A0 = E R (u(m) - A0) <= E R / m (ARTIN_DENSITY_LOCAL).  *)
(* ARTIN_DENSITY_CONSTANT is this for the correction E, which is at least    *)
(* 2/3, with ARTIN_MAIN_TERM for the sums.                                   *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   ARTIN_MAIN_COPRIME_PART     a multiplicative function, put to 0 at the  *)
(*                               numbers that are not prime to D             *)
(*   ARTIN_MAIN_SQUAREFREE       a multiplicative function at a squarefree   *)
(*                               number                                      *)
(*   ARTIN_MAIN_DOUBLE           the sum of f over the divisors of           *)
(*                               primorial m, the multiples of D counted     *)
(*                               twice                                       *)
(*   ARTIN_MAIN_MULTIPLICATIVE   mu(k) gcd(h,k) / (k phi(k)) is              *)
(*                               multiplicative                              *)
(*   ARTIN_LOCAL_FACTOR          1 + f(q) is the local factor at a prime q   *)
(*   ARTIN_CORRECTION_FACTOR     the number g / (q (q - 1) - g),             *)
(*                               g = gcd(h,q), at a prime q                  *)
(*   ARTIN_CORRECTION_DIVIDES    divisibility by s, and of s, through |s|    *)
(*   ARTIN_CORRECTION_ODD        for s == 1 (mod 4): |s| is odd, and         *)
(*                               |s| = 1 only if s = 1                       *)
(*   ARTIN_DENSITY_LOCAL         the limit of E L(N) for E > 0, and how      *)
(*                               near E L(m) is to it                        *)
(*                                                                           *)
(* Needs Extras/hooley_sieve.ml (ARTIN_EULER_PRODUCT_GEN, ARTIN_PRIMORIAL,   *)
(* ARTIN_PRIMORIAL_SQUAREFREE, ARTIN_CONSTANT) and, of HOL Light,            *)
(* Sieve/bernoulli_primorial.ml (primorial, PRIMORIAL_NZ,                    *)
(* PRIME_DIVIDES_PRIMORIAL_EQ), Library/multiplicative.ml (mobius,           *)
(* real_multiplicative, MOBIUS_1, MOBIUS_MULT, MOBIUS_PRIME,                 *)
(* REAL_ABS_MOBIUS), Library/pocklington.ml (squarefree, phi,                *)
(* SQUAREFREE_MUL, SQUAREFREE_DIVISOR, SQUAREFREE_DIVIDES,                   *)
(* SQUAREFREE_EXPAND, SQUAREFREE_IMP_NZ, PRIME_IMP_SQUAREFREE, PHI_1,        *)
(* PHI_PRIME, PHI_MULTIPLICATIVE, PRIME_CONV), Library/prime.ml              *)
(* (PRIME_FACTOR, PRIME_GE_2, PRIME_1, PRIME_2, PRIME_COPRIME_EQ,            *)
(* PRIME_DIVPROD_EQ, DIVIDES_PRIME_PRIME, DIVIDES_MUL, DIVIDES_LMUL,         *)
(* DIVIDES_RMUL, DIVIDES_TRANS, DIVIDES_REFL, DIVIDES_ZERO, DIVIDES_2,       *)
(* COPRIME_2, COPRIME_SYM, COPRIME_LMUL, GCD_1, GCD_ZERO, GCD_LE,            *)
(* GCD_2_CASES, GCD_PRIME_CASES, GCD_MUL_COPRIME, FINITE_SPECIAL_DIVISORS),  *)
(* Library/products.ml (PRODUCT_EQ, PRODUCT_MUL, PRODUCT_NEG, PRODUCT_SING,  *)
(* PRODUCT_DELTA, PRODUCT_LE, PRODUCT_POS_LE, PRODUCT_POS_LT,                *)
(* PRODUCT_RESTRICT_SET) and Multivariate/realanalysis.ml (REALLIM_LMUL,     *)
(* REALLIM_TRANSFORM_EVENTUALLY, and in its load EVENTUALLY_SEQUENTIALLY).   *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/hooley_sieve.ml";;
type_invention_error := false;;
needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/multiplicative.ml";;
needs "Library/products.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Sieve/bernoulli_primorial.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Multiplicative functions on the divisors of primorial m.                  *)
(*                                                                           *)
(* ARTIN_MAIN_COPRIME_PART: if f is multiplicative, so is the function that  *)
(* is f at the numbers prime to D and 0 at the others.                       *)
(* ARTIN_EULER_PRODUCT_MULTIPLES: for a divisor D of primorial m, the sum of *)
(* f over the divisors of primorial m that are multiples of D is f(D) times  *)
(* the product of the 1 + f(q) over the primes q <= m that do not divide D.  *)
(* ARTIN_MAIN_SQUAREFREE: a multiplicative function at a squarefree number n *)
(* is the product of its values at the primes that divide n.                 *)
(* ARTIN_MAIN_DOUBLE: let c(q) (1 + f(q)) = f(q) at the primes q that divide *)
(* D. Then the sum of f over the divisors of primorial m, the multiples of D *)
(* counted twice, is the product of the 1 + f(q) over the primes q <= m,     *)
(* times 1 + the product of the c(q) over the primes q that divide D.        *)
(* ------------------------------------------------------------------------- *)

let ARTIN_MAIN_COPRIME_PART = prove
 (`!f D. real_multiplicative f
         ==> real_multiplicative (\j. if coprime(j,D) then f j else &0)`,
  REWRITE_TAC[real_multiplicative; COPRIME_LMUL] THEN REPEAT STRIP_TAC THENL
   [ASM_REWRITE_TAC[NUMBER_RULE `coprime(1,D)`];
    MAP_EVERY ASM_CASES_TAC [`coprime(m:num,D)`; `coprime(n:num,D)`] THEN
    ASM_SIMP_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO]]);;

let ARTIN_EULER_PRODUCT_MULTIPLES = prove
 (`!f m D. real_multiplicative f /\ D divides primorial m
           ==> sum {k | k divides primorial m /\ D divides k} f =
               f D * product {q | prime q /\ q <= m /\ ~(q divides D)}
                             (\q. &1 + f q)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(D = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_ZERO; PRIMORIAL_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `product {q | prime q /\ q <= m /\ ~(q divides D)} (\q. &1 + f q) =
    sum {j | j divides primorial m} (\j. if coprime(j,D) then f j else &0)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[ARTIN_EULER_PRODUCT_GEN; ARTIN_MAIN_COPRIME_PART] THEN
    SUBGOAL_THEN
     `{q | prime q /\ q <= m /\ ~(q divides D)} =
      {q | q IN {q | prime q /\ q <= m} /\ ~(q divides D)}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; CONJ_ASSOC]; ALL_TAC] THEN
    REWRITE_TAC[PRODUCT_RESTRICT_SET] THEN MATCH_MP_TAC PRODUCT_EQ THEN
    SIMP_TAC[IN_ELIM_THM; PRIME_COPRIME_EQ] THEN GEN_TAC THEN STRIP_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[REAL_ADD_RID];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM SUM_LMUL; GSYM SUM_RESTRICT_SET] THEN
  SUBGOAL_THEN
   `{k | k divides primorial m /\ D divides k} =
    IMAGE (\j. D * j)
          {j | j IN {j | j divides primorial m} /\ coprime(j,D)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `k:num` THEN
    EQ_TAC THENL
     [DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
       (X_CHOOSE_THEN `j:num` SUBST1_TAC o GEN_REWRITE_RULE I [divides])) THEN
      DISCH_TAC THEN EXISTS_TAC `j:num` THEN REWRITE_TAC[] THEN
      ASM_MESON_TAC[ARTIN_PRIMORIAL_SQUAREFREE; SQUAREFREE_DIVISOR;
                    SQUAREFREE_MUL; COPRIME_SYM; DIVIDES_TRANS; DIVIDES_LMUL;
                    DIVIDES_REFL];
      DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
      ASM_MESON_TAC[DIVIDES_MUL; COPRIME_SYM; DIVIDES_RMUL; DIVIDES_REFL]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_IMAGE; EQ_MULT_LCANCEL] THEN
  REWRITE_TAC[SUM_RESTRICT_SET] THEN MATCH_MP_TAC SUM_EQ THEN
  REWRITE_TAC[IN_ELIM_THM; o_THM] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[REAL_MUL_RZERO] THEN
  ASM_MESON_TAC[real_multiplicative; COPRIME_SYM]);;

let ARTIN_MAIN_SQUAREFREE = prove
 (`!f n. real_multiplicative f /\ squarefree n
         ==> f n = product {q | prime q /\ q divides n} f`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  REWRITE_TAC[real_multiplicative] THEN STRIP_TAC THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN REPEAT DISCH_TAC THEN
  ASM_CASES_TAC `n = 1` THENL
   [SUBGOAL_THEN `{q | prime q /\ q divides 1} = {}`
     (fun th -> ASM_REWRITE_TAC[th; PRODUCT_CLAUSES]) THEN
    REWRITE_TAC[DIVIDES_ONE] THEN SET_TAC[PRIME_1];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_FACTOR) THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `r:num` SUBST_ALL_TAC o GEN_REWRITE_RULE I [divides]))) THEN
  UNDISCH_TAC `squarefree(p * r)` THEN REWRITE_TAC[SQUAREFREE_MUL] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(r = 0) /\ ~(p divides r)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SQUAREFREE_IMP_NZ; PRIME_COPRIME_EQ]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `r:num`) THEN ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `r = 1 * r`] THEN
    ASM_REWRITE_TAC[LT_MULT_RCANCEL] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC;
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `{q | prime q /\ q divides p * r} = p INSERT {q | prime q /\ q divides r}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM] THEN
    ASM_MESON_TAC[PRIME_DIVPROD_EQ; DIVIDES_PRIME_PRIME; DIVIDES_REFL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PRODUCT_CLAUSES; FINITE_SPECIAL_DIVISORS; IN_ELIM_THM]);;

let ARTIN_MAIN_DOUBLE = prove
 (`!f c m D.
        real_multiplicative f /\ D divides primorial m /\
        (!q. prime q /\ q divides D ==> c q * (&1 + f q) = f q)
        ==> sum {k | k divides primorial m}
                (\k. f k * &(if D divides k then 2 else 1)) =
            (&1 + product {q | prime q /\ q divides D} c) *
            product {q | prime q /\ q <= m} (\q. &1 + f q)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[REAL_ARITH
   `x * &(if p then 2 else 1) = x + (if p then x else &0)`] THEN
  SIMP_TAC[SUM_ADD; ARTIN_PRIMORIAL; GSYM SUM_RESTRICT_SET; IN_ELIM_THM;
           ETA_AX] THEN
  ASM_SIMP_TAC[ARTIN_EULER_PRODUCT_GEN; ARTIN_EULER_PRODUCT_MULTIPLES] THEN
  MP_TAC(ISPECL [`f:num->real`; `D:num`] ARTIN_MAIN_SQUAREFREE) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[SQUAREFREE_DIVISOR; ARTIN_PRIMORIAL_SQUAREFREE];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `a * b = c * p ==> p + a * b = (&1 + c) * p`) THEN
  SUBGOAL_THEN
   `{q | prime q /\ q divides D} =
    {q | q IN {q | prime q /\ q <= m} /\ q divides D} /\
    {q | prime q /\ q <= m /\ ~(q divides D)} =
    {q | q IN {q | prime q /\ q <= m} /\ ~(q divides D)}`
   (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    ASM_MESON_TAC[PRIME_DIVIDES_PRIMORIAL_EQ; DIVIDES_TRANS];
    ALL_TAC] THEN
  REWRITE_TAC[PRODUCT_RESTRICT_SET] THEN
  SIMP_TAC[GSYM PRODUCT_MUL; ARTIN_PRIMORIAL] THEN
  MATCH_MP_TAC PRODUCT_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `q:num` THEN STRIP_TAC THEN
  ASM_CASES_TAC `(q:num) divides D` THEN
  ASM_REWRITE_TAC[REAL_MUL_LID; REAL_MUL_RID] THEN
  CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The function f(k) = mobius k * gcd(h,k) / (k * phi k) of the main term.   *)
(*                                                                           *)
(* ARTIN_MAIN_MULTIPLICATIVE: f is multiplicative.                           *)
(* ARTIN_LOCAL_FACTOR: at a prime q the number 1 + f(q) is the local factor  *)
(* 1 - gcd(h,q) / (q (q - 1)).                                               *)
(* ARTIN_CORRECTION_FACTOR: let q be a prime, odd if h is even, and          *)
(* c = g / (q (q - 1) - g) with g = gcd(h,q). Then 0 < c <= 1, c <= 1/3 for  *)
(* q other than 2 and 3, and -c (1 + f(q)) = f(q).                           *)
(* ------------------------------------------------------------------------- *)

let ARTIN_MAIN_MULTIPLICATIVE = prove
 (`!h. real_multiplicative (\k. mobius k * &(gcd(h,k)) / (&k * &(phi k)))`,
  GEN_TAC THEN REWRITE_TAC[real_multiplicative; MOBIUS_1; PHI_1; GCD_1] THEN
  CONJ_TAC THENL [CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
  SIMP_TAC[MOBIUS_MULT; PHI_MULTIPLICATIVE; GCD_MUL_COPRIME;
           GSYM REAL_OF_NUM_MUL] THEN
  REWRITE_TAC[real_div; REAL_INV_MUL] THEN REAL_ARITH_TAC);;

let ARTIN_LOCAL_FACTOR = prove
 (`!h q. prime q
         ==> &1 + mobius q * &(gcd(h,q)) / (&q * &(phi q)) =
             &1 - &(gcd(h,q)) / (&q * (&q - &1))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  ASM_SIMP_TAC[MOBIUS_PRIME; PHI_PRIME; GSYM REAL_OF_NUM_SUB;
               ARITH_RULE `2 <= q ==> 1 <= q`] THEN
  REAL_ARITH_TAC);;

let ARTIN_CORRECTION_FACTOR = prove
 (`!h q. prime q /\ (ODD h \/ ~(q = 2))
         ==> &0 < &(gcd(h,q)) / (&q * (&q - &1) - &(gcd(h,q))) /\
             &(gcd(h,q)) / (&q * (&q - &1) - &(gcd(h,q))) <= &1 /\
             (~(q = 2) /\ ~(q = 3)
              ==> &(gcd(h,q)) / (&q * (&q - &1) - &(gcd(h,q))) <= &1 / &3) /\
             --(&(gcd(h,q)) / (&q * (&q - &1) - &(gcd(h,q)))) *
             (&1 + mobius q * &(gcd(h,q)) / (&q * &(phi q))) =
             mobius q * &(gcd(h,q)) / (&q * &(phi q))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  ASM_SIMP_TAC[MOBIUS_PRIME; PHI_PRIME; GSYM REAL_OF_NUM_SUB;
               ARITH_RULE `2 <= q ==> 1 <= q`] THEN
  ASM_CASES_TAC `q = 2` THEN ASM_REWRITE_TAC[] THENL
   [DISCH_TAC THEN ASM_REWRITE_TAC[GCD_2_CASES; GSYM NOT_ODD] THEN
    CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&3 <= &q /\ &1 <= &(gcd(h,q)) /\ &(gcd(h,q)) <= &q /\
    (~(q = 3) ==> &5 <= &q)`
  MP_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LE] THEN
    ASM_SMT_TAC[GCD_LE; GCD_ZERO; EQF_ELIM(PRIME_CONV `prime 4`)];
    ALL_TAC] THEN
  MAP_EVERY SPEC_TAC
   [(`&(gcd(h,q)):real`,`g:real`); (`&q:real`,`x:real`)] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < x * (x - &1) - g` ASSUME_TAC THENL
   [MP_TAC(SPECL [`x:real`; `x - &3`] REAL_LE_MUL) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_LE_LDIV_EQ;
               REAL_ARITH `&1 <= g ==> &0 < g`] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(SPECL [`x:real`; `x - &3`] REAL_LE_MUL) THEN ASM_REAL_ARITH_TAC;
    DISCH_THEN(fun th -> FIRST_X_ASSUM(ASSUME_TAC o C MATCH_MP th)) THEN
    MP_TAC(SPECL [`x:real`; `x - &5`] REAL_LE_MUL) THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC(REAL_FIELD
     `~(x = &0) /\ ~(x = &1) /\ ~(x * (x - &1) - g = &0)
      ==> --(g / (x * (x - &1) - g)) * (&1 + -- &1 * g / (x * (x - &1))) =
          -- &1 * g / (x * (x - &1))`) THEN
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The integer s and the natural number |s| = num_of_int(abs s).             *)
(*                                                                           *)
(* ARTIN_CORRECTION_DIVIDES: s divides k exactly if |s| does, and k divides  *)
(* s exactly if it divides |s|.                                              *)
(* ARTIN_CORRECTION_ODD: if s == 1 (mod 4), then |s| is odd, and |s| = 1     *)
(* only for s = 1.                                                           *)
(* ------------------------------------------------------------------------- *)

let ARTIN_CORRECTION_DIVIDES = prove
 (`!s k. (s divides &k <=> num_of_int(abs s) divides k) /\
         (&k divides s <=> k divides num_of_int(abs s))`,
  REWRITE_TAC[num_divides] THEN
  SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS; INT_DIVIDES_LABS;
           INT_DIVIDES_RABS]);;

let ARTIN_CORRECTION_ODD = prove
 (`!s. (s == &1) (mod &4)
       ==> ODD(num_of_int(abs s)) /\ (num_of_int(abs s) = 1 ==> s = &1)`,
  GEN_TAC THEN REWRITE_TAC[GSYM INT_REM_EQ] THEN
  CONV_TAC INT_REDUCE_CONV THEN DISCH_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM NOT_EVEN; GSYM DIVIDES_2;
                GSYM(CONJUNCT2(SPEC_ALL ARTIN_CORRECTION_DIVIDES));
                GSYM(CONJUNCT2 INT_REM_2_DIVIDES)] THEN
    MP_TAC(SPECL [`s:int`; `&2:int`; `&2:int`]
     (CONJUNCT1 INT_REM_REM_MUL)) THEN
    CONV_TAC INT_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC INT_REDUCE_CONV THEN MESON_TAC[];
    DISCH_THEN(MP_TAC o AP_TERM `int_of_num`) THEN
    SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN
    DISCH_THEN(DISJ_CASES_THEN SUBST_ALL_TAC o MATCH_MP (INT_ARITH
     `abs(s:int) = &1 ==> s = &1 \/ s = -- &1`)) THEN
    REWRITE_TAC[] THEN FIRST_X_ASSUM MP_TAC THEN
    CONV_TAC INT_REDUCE_CONV]);;

(* ------------------------------------------------------------------------- *)
(* The main term: the sum of mobius k * gcd(h,k) * eps / (k * phi k) over    *)
(* the divisors k of primorial m, where eps is 2 if k is even,               *)
(* s == 1 (mod 4) and s divides k, and 1 if not. For an odd h, a squarefree  *)
(* |s| and m >= 2 |s| it is the product of the local factors over the primes *)
(* q <= m, times the correction: 1 if s is not 1 modulo 4; and if it is, 1   *)
(* minus mobius |s| times the product, over the primes q that divide s, of   *)
(* the numbers g / (q (q - 1) - g) with g = gcd(h,q).                        *)
(* ------------------------------------------------------------------------- *)

let ARTIN_MAIN_TERM = prove
 (`!h s m.
        ODD h /\ squarefree(num_of_int(abs s)) /\ 2 * num_of_int(abs s) <= m
        ==> sum {k | k divides primorial m}
                (\k. mobius k *
                     &(gcd(h,k) *
                       (if EVEN k /\ (s == &1) (mod &4) /\ s divides &k
                        then 2 else 1)) /
                     &(k * phi k)) =
            (if (s == &1) (mod &4)
             then &1 - mobius(num_of_int(abs s)) *
                       product {q | prime q /\ &q divides s}
                               (\q. &(gcd(h,q)) /
                                    (&q * (&q - &1) - &(gcd(h,q))))
             else &1) *
            product {q | prime q /\ q <= m}
                    (\q. &1 - &(gcd(h,q)) / (&q * (&q - &1)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ARTIN_CORRECTION_DIVIDES] THEN
  MP_TAC(SPEC `h:num` ARTIN_MAIN_MULTIPLICATIVE) THEN
  ABBREV_TAC `f = \k. mobius k * &(gcd(h,k)) / (&k * &(phi k))` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `product {q | prime q /\ q <= m}
            (\q. &1 - &(gcd(h,q)) / (&q * (&q - &1))) =
    product {q | prime q /\ q <= m} (\q. &1 + f q)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC PRODUCT_EQ THEN EXPAND_TAC "f" THEN
    SIMP_TAC[IN_ELIM_THM; ARTIN_LOCAL_FACTOR];
    ALL_TAC] THEN
  COND_CASES_TAC THEN
  ASM_REWRITE_TAC[MULT_CLAUSES; GSYM REAL_OF_NUM_MUL; REAL_MUL_LID;
                  REAL_MUL_RID] THENL
   [ALL_TAC; ASM_SIMP_TAC[ARTIN_EULER_PRODUCT_GEN]] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP ARTIN_CORRECTION_ODD) THEN
  ABBREV_TAC `n = num_of_int(abs s)` THEN
  SUBGOAL_THEN `!k. EVEN k /\ n divides k <=> (2 * n) divides k`
   (fun th -> REWRITE_TAC[th]) THENL
   [UNDISCH_TAC `ODD n` THEN
    REWRITE_TAC[GSYM DIVIDES_2; GSYM(CONJUNCT1 COPRIME_2)] THEN
    MESON_TAC[NUMBER_RULE
     `!a b k:num. coprime(a,b)
                  ==> (a divides k /\ b divides k <=> (a * b) divides k)`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\k. mobius k * (&(gcd(h,k)) * &(if (2 * n) divides k then 2 else 1)) /
         (&k * &(phi k))) =
    (\k. f k * &(if (2 * n) divides k then 2 else 1))`
  SUBST1_TAC THENL
   [EXPAND_TAC "f" THEN REWRITE_TAC[FUN_EQ_THM; real_div] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f:num->real`;
    `\q. --(&(gcd(h,q)) / (&q * (&q - &1) - &(gcd(h,q))))`;
    `m:num`; `2 * n`] ARTIN_MAIN_DOUBLE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN `squarefree(2 * n)` ASSUME_TAC THENL
       [ASM_SIMP_TAC[SQUAREFREE_MUL; COPRIME_2; PRIME_IMP_SQUAREFREE;
                     PRIME_2];
        ALL_TAC] THEN
      ASM_SIMP_TAC[SQUAREFREE_DIVIDES] THEN X_GEN_TAC `p:num` THEN
      STRIP_TAC THEN ASM_SIMP_TAC[PRIME_DIVIDES_PRIMORIAL_EQ] THEN
      FIRST_X_ASSUM(MP_TAC o MATCH_MP DIVIDES_LE) THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP SQUAREFREE_IMP_NZ) THEN ASM_ARITH_TAC;
      EXPAND_TAC "f" THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[ARTIN_CORRECTION_FACTOR]];
    DISCH_THEN SUBST1_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `{q | prime q /\ q divides 2 * n} = 2 INSERT {q | prime q /\ q divides n}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM] THEN
    ASM_MESON_TAC[PRIME_DIVPROD_EQ; DIVIDES_PRIME_PRIME; PRIME_2;
                  DIVIDES_REFL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PRODUCT_CLAUSES; FINITE_SPECIAL_DIVISORS; SQUAREFREE_IMP_NZ;
               IN_ELIM_THM; DIVIDES_2; GSYM NOT_ODD; PRODUCT_NEG; mobius;
               GCD_2_CASES] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  REWRITE_TAC[REAL_ARITH `&1 + -- &1 * a * b = &1 - a * b`]);;

(* ------------------------------------------------------------------------- *)
(* The correction is at least 2/3 for a squarefree |s| and s other than 1.   *)
(* ------------------------------------------------------------------------- *)

let ARTIN_CORRECTION_POS = prove
 (`!h s. squarefree(num_of_int(abs s)) /\ ~(s = &1)
         ==> &2 / &3 <=
             (if (s == &1) (mod &4)
              then &1 - mobius(num_of_int(abs s)) *
                        product {q | prime q /\ &q divides s}
                                (\q. &(gcd(h,q)) /
                                     (&q * (&q - &1) - &(gcd(h,q))))
              else &1)`,
  REPEAT STRIP_TAC THEN COND_CASES_TAC THENL
   [ALL_TAC; CONV_TAC REAL_RAT_REDUCE_CONV] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ARTIN_CORRECTION_ODD) THEN
  REWRITE_TAC[ARTIN_CORRECTION_DIVIDES] THEN
  ABBREV_TAC `n = num_of_int(abs s)` THEN
  ABBREV_TAC `c = \q. &(gcd(h,q)) / (&q * (&q - &1) - &(gcd(h,q)))` THEN
  ABBREV_TAC `t = {q | prime q /\ q divides n}` THEN
  SUBGOAL_THEN
   `FINITE(t:num->bool) /\
    !q. q IN t
        ==> &0 < c q /\ c q <= &1 /\ (~(q = 3) ==> c q <= &1 / &3)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN EXPAND_TAC "c" THEN
    ASM_SIMP_TAC[FINITE_SPECIAL_DIVISORS; SQUAREFREE_IMP_NZ; IN_ELIM_THM] THEN
    X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`h:num`; `q:num`] ARTIN_CORRECTION_FACTOR) THEN
    ASM_SMT_TAC[DIVIDES_2; NOT_EVEN];
    ALL_TAC] THEN
  ASM_CASES_TAC `?p. p IN t /\ ~(p = 3)` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `&0 <= product t (c:num->real) /\ product t c <= &1 / &3`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC PRODUCT_POS_LE THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
        TRANS_TAC REAL_LE_TRANS
         `product t (\q:num. if q = p then &1 / &3 else &1)` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC PRODUCT_LE THEN ASM_REWRITE_TAC[] THEN
          X_GEN_TAC `q:num` THEN DISCH_TAC THEN COND_CASES_TAC THEN
          ASM_MESON_TAC[REAL_LT_IMP_LE];
          ASM_REWRITE_TAC[PRODUCT_DELTA; REAL_LE_REFL]]];
      ALL_TAC] THEN
    MP_TAC(SPEC `n:num` REAL_ABS_MOBIUS) THEN
    MP_TAC(SPECL [`&1 - mobius n`; `product t (c:num->real)`]
      REAL_LE_MUL) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `t = {} \/ t = {3}` MP_TAC THENL
   [UNDISCH_TAC `~(?p. p IN t /\ ~(p = 3))` THEN SET_TAC[]; ALL_TAC] THEN
  MP_TAC(SPEC `n:num` SQUAREFREE_EXPAND) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN DISCH_THEN(DISJ_CASES_THEN SUBST_ALL_TAC) THENL
   [UNDISCH_TAC `nproduct {} (\p:num. p) = n` THEN
    REWRITE_TAC[NPRODUCT_CLAUSES] THEN ASM_MESON_TAC[];
    ASM_REWRITE_TAC[mobius; PRODUCT_SING; CARD_SING; REAL_POW_1] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `3`) THEN REWRITE_TAC[IN_SING] THEN
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The products of the local factors and the products for Artin's constant.  *)
(*                                                                           *)
(* ARTIN_LOCAL_PRODUCT: for m >= h > 0 the product of the local factors over *)
(* the primes q <= m is the product of the 1 - 1/(q (q - 1)) over the same   *)
(* primes, times the product R of the q (q - 2) / (q^2 - q - 1) over the     *)
(* primes q that divide h.                                                   *)
(* ARTIN_LOCAL_POS: R is positive for an odd h.                              *)
(* ARTIN_LOCAL_LIMIT: for h other than 0, if the products of the             *)
(* 1 - 1/(q (q - 1)) over the primes q <= N tend to A, then the products of  *)
(* the local factors tend to R A.                                            *)
(* ------------------------------------------------------------------------- *)

let ARTIN_LOCAL_PRODUCT = prove
 (`!h m. ~(h = 0) /\ h <= m
         ==> product {q | prime q /\ q <= m}
                     (\q. &1 - &(gcd(h,q)) / (&q * (&q - &1))) =
             product {q | prime q /\ q divides h}
                     (\q. &q * (&q - &2) / (&q pow 2 - &q - &1)) *
             product {q | prime q /\ q <= m} (\q. &1 - inv(&q * (&q - &1)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{q | prime q /\ q divides h} =
    {q | q IN {q | prime q /\ q <= m} /\ q divides h}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    ASM_MESON_TAC[DIVIDES_LE; LE_TRANS];
    ALL_TAC] THEN
  REWRITE_TAC[PRODUCT_RESTRICT_SET] THEN
  SIMP_TAC[GSYM PRODUCT_MUL; ARTIN_PRIMORIAL] THEN
  MATCH_MP_TAC PRODUCT_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `q:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GCD_PRIME_CASES] THEN COND_CASES_TAC THEN
  REWRITE_TAC[REAL_MUL_LID; real_div] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN
  SPEC_TAC(`&q:real`,`x:real`) THEN GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(REAL_FIELD
   `~(x = &0) /\ ~(x = &1) /\ ~(x pow 2 - x - &1 = &0)
    ==> &1 - x * inv(x * (x - &1)) =
        (x * (x - &2) * inv(x pow 2 - x - &1)) *
        (&1 - inv(x * (x - &1)))`) THEN
  MP_TAC(SPECL [`x:real`; `x - &2`] REAL_LE_MUL) THEN ASM_REAL_ARITH_TAC);;

let ARTIN_LOCAL_POS = prove
 (`!h. ODD h
       ==> &0 < product {q | prime q /\ q divides h}
                        (\q. &q * (&q - &2) / (&q pow 2 - &q - &1))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(h = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ODD]; ALL_TAC] THEN
  MATCH_MP_TAC PRODUCT_POS_LT THEN
  ASM_SIMP_TAC[FINITE_SPECIAL_DIVISORS; IN_ELIM_THM] THEN
  X_GEN_TAC `q:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `&3 <= &q` MP_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LE] THEN
    ASM_SMT_TAC[PRIME_GE_2; DIVIDES_2; NOT_EVEN];
    ALL_TAC] THEN
  SPEC_TAC(`&q:real`,`x:real`) THEN GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_LT_DIV] THEN
  MP_TAC(SPECL [`x:real`; `x - &2`] REAL_LE_MUL) THEN ASM_REAL_ARITH_TAC);;

let ARTIN_LOCAL_LIMIT = prove
 (`!h A. ~(h = 0) /\
         ((\N. product {q | prime q /\ q <= N}
                       (\q. &1 - inv(&q * (&q - &1)))) ---> A) sequentially
         ==> ((\N. product {q | prime q /\ q <= N}
                           (\q. &1 - &(gcd(h,q)) / (&q * (&q - &1))))
              ---> product {q | prime q /\ q divides h}
                           (\q. &q * (&q - &2) / (&q pow 2 - &q - &1)) * A)
             sequentially`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC
   `\N. product {q | prime q /\ q divides h}
                (\q. &q * (&q - &2) / (&q pow 2 - &q - &1)) *
        product {q | prime q /\ q <= N} (\q. &1 - inv(&q * (&q - &1)))` THEN
  ASM_SIMP_TAC[REALLIM_LMUL; EVENTUALLY_SEQUENTIALLY] THEN
  EXISTS_TAC `h:num` THEN ASM_SIMP_TAC[ARTIN_LOCAL_PRODUCT]);;

(* ------------------------------------------------------------------------- *)
(* The limit of the main term.                                               *)
(*                                                                           *)
(* ARTIN_DENSITY_LOCAL: for an odd h and E > 0 the numbers E L(N), L(N) the  *)
(* product of the local factors over the primes q <= N, tend to a positive   *)
(* number A, and |E L(m) - A| <= B / m for m >= h.                           *)
(* ARTIN_DENSITY_CONSTANT: for an odd h, a squarefree |s| and s other than 1 *)
(* the correction times L(N) tends to a positive number A, and the main term *)
(* for m differs from A by at most B / m if m >= h and m >= 2 |s|.           *)
(* ------------------------------------------------------------------------- *)

let ARTIN_DENSITY_LOCAL = prove
 (`!h E. ODD h /\ &0 < E
         ==> ?A B. &0 < A /\
                   ((\N. E * product {q | prime q /\ q <= N}
                                     (\q. &1 - &(gcd(h,q)) /
                                               (&q * (&q - &1))))
                    ---> A) sequentially /\
                   !m. h <= m
                       ==> abs(E * product {q | prime q /\ q <= m}
                                           (\q. &1 - &(gcd(h,q)) /
                                                     (&q * (&q - &1))) - A)
                           <= B / &m`,
  REPEAT STRIP_TAC THEN
  X_CHOOSE_THEN `A0:real` STRIP_ASSUME_TAC ARTIN_CONSTANT THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ARTIN_LOCAL_POS) THEN
  SUBGOAL_THEN `~(h = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ODD]; ALL_TAC] THEN
  MP_TAC(SPECL [`h:num`; `A0:real`] ARTIN_LOCAL_LIMIT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `R = product {q | prime q /\ q divides h}
                (\q. &q * (&q - &2) / (&q pow 2 - &q - &1))` THEN
  DISCH_TAC THEN MAP_EVERY EXISTS_TAC [`E * R * A0`; `E * R`] THEN
  ASM_SIMP_TAC[REAL_LT_MUL; REALLIM_LMUL] THEN
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ARTIN_LOCAL_PRODUCT] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m:num`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `p = product {q | prime q /\ q <= m} (\q. &1 - inv(&q * (&q - &1)))` THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`E * R`; `p - A0`] REAL_LE_MUL) THEN
  MP_TAC(SPECL [`E * R`; `p - A0`; `inv(&m)`] REAL_LE_LMUL) THEN
  MP_TAC(SPECL [`E:real`; `R:real`] REAL_LT_MUL) THEN
  REWRITE_TAC[real_div] THEN ASM_REAL_ARITH_TAC);;

let ARTIN_DENSITY_CONSTANT = prove
 (`!h s. ODD h /\ squarefree(num_of_int(abs s)) /\ ~(s = &1)
         ==> ?A B. &0 < A /\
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
                   !m. h <= m /\ 2 * num_of_int(abs s) <= m
                       ==> abs(sum {k | k divides primorial m}
                                   (\k. mobius k *
                                        &(gcd(h,k) *
                                          (if EVEN k /\ (s == &1) (mod &4) /\
                                              s divides &k
                                           then 2 else 1)) /
                                        &(k * phi k)) - A)
                           <= B / &m`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ARTIN_MAIN_TERM] THEN
  MP_TAC(SPECL [`h:num`; `s:int`] ARTIN_CORRECTION_POS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REAL_ARITH `&2 / &3 <= e ==> &0 < e`)) THEN
  UNDISCH_TAC `ODD h` THEN REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP ARTIN_DENSITY_LOCAL) THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN SIMP_TAC[]);;

prioritize_real();;
prioritize_num();;
