(* ========================================================================= *)
(* The values of a polynomial with integer coefficients modulo the squares   *)
(* of the primes, from HOL Light's library alone: the number of its roots    *)
(* modulo p^2, the sieve by the squares of the primes for its values, and    *)
(* the density of the squarefree values of a polynomial of degree at most 2. *)
(*                                                                           *)
(*   INT_POLY_ROOTS_MOD_SQUARE                                               *)
(*     |- !b d p.                                                            *)
(*          prime p /\                                                       *)
(*          (!x. &p divides isum(0..d) (\i. b i * x pow i)                   *)
(*               ==> ~(&p divides                                            *)
(*                     isum(1..d) (\i. &i * b i * x pow (i - 1))))           *)
(*          ==> CARD {r | r < p EXP 2 /\                                     *)
(*                        &p pow 2 divides                                   *)
(*                        isum(0..d) (\i. b i * &r pow i)} <= d              *)
(*   SQUAREFREE_VALUES_SIEVE                                                 *)
(*     |- !a d k.                                                            *)
(*          (!i. integer(a i)) /\ ~(k = 0) /\                                *)
(*          (!x. integer x                                                   *)
(*               ==> ?u v. integer u /\ integer v /\                         *)
(*                         u * sum(0..d) (\i. a i * x pow i) +               *)
(*                         v * sum(1..d) (\i. &i * a i * x pow (i - 1)) =    *)
(*                         &k)                                               *)
(*          ==> ?c. ((\z. product {p | prime p /\ p <= z}                    *)
(*                          (\p. &1 -                                        *)
(*                               &(CARD {r | r < p EXP 2 /\                  *)
(*                                           ?m. &m = abs(sum(0..d)          *)
(*                                                     (\i. a i *            *)
(*                                                          &r pow i)) /\    *)
(*                                               p EXP 2 divides m}) /       *)
(*                               &p pow 2))                                  *)
(*                   ---> c) sequentially /\                                 *)
(*                  ((\N. &(CARD {n | n IN 1..N /\                           *)
(*                                   !p. prime p /\ p EXP 4 <= n EXP 3       *)
(*                                       ==> ~(?m. &m = abs(sum(0..d)        *)
(*                                                     (\i. a i *            *)
(*                                                          &n pow i)) /\    *)
(*                                                 p EXP 2 divides m)}) /    *)
(*                        &N)                                                *)
(*                   ---> c) sequentially /\                                 *)
(*                  (&0 < c <=>                                              *)
(*                   !p. prime p                                             *)
(*                       ==> ?n m. &m = abs(sum(0..d)                        *)
(*                                           (\i. a i * &n pow i)) /\        *)
(*                                 ~(p EXP 2 divides m))                     *)
(*   SQUAREFREE_VALUES_QUADRATIC                                             *)
(*     |- !a d.                                                              *)
(*          d <= 2 /\ (!i. integer(a i)) /\                                  *)
(*          ~(?z. vsum(0..d) (\i. Cx(a i) * z pow i) = Cx(&0) /\             *)
(*                vsum(1..d) (\i. Cx(&i * a i) * z pow (i - 1)) = Cx(&0))    *)
(*          ==> ?c. ((\z. product {p | prime p /\ p <= z}                    *)
(*                          (\p. &1 -                                        *)
(*                               &(CARD {r | r < p EXP 2 /\                  *)
(*                                           ?m. &m = abs(sum(0..d)          *)
(*                                                     (\i. a i *            *)
(*                                                          &r pow i)) /\    *)
(*                                               p EXP 2 divides m}) /       *)
(*                               &p pow 2))                                  *)
(*                   ---> c) sequentially /\                                 *)
(*                  ((\N. &(CARD {n | n IN 1..N /\                           *)
(*                                   ?m. &m = abs(sum(0..d)                  *)
(*                                                 (\i. a i * &n pow i)) /\  *)
(*                                       squarefree m}) / &N)                *)
(*                   ---> c) sequentially /\                                 *)
(*                  (&0 < c <=>                                              *)
(*                   !p. prime p                                             *)
(*                       ==> ?n m. &m = abs(sum(0..d)                        *)
(*                                           (\i. a i * &n pow i)) /\        *)
(*                                 ~(p EXP 2 divides m))                     *)
(*                                                                           *)
(* In the usual notation: let f(x) = a_0 + a_1 x + ... + a_d x^d have        *)
(* integer coefficients, let f' be its derivative, and for a prime p let     *)
(* w(p) be the number of the residues r modulo p^2 with p^2 | f(r).          *)
(* (1) If p is a prime and no integer x has both p | f(x) and p | f'(x),     *)
(*     then w(p) <= d.                                                       *)
(* (2) Let k >= 1 be a natural number such that for every integer x there    *)
(*     are integers u and v with u f(x) + v f'(x) = k. Then the products of  *)
(*     the 1 - w(p) / p^2 over the primes p <= z tend to a number c as z     *)
(*     grows; the proportion of the n in 1, ..., N for which no p^2 with a   *)
(*     prime p <= n^(3/4) divides f(n) tends to c as N grows; and c > 0 if   *)
(*     and only if no square of a prime divides all the values f(n).         *)
(* (3) Let d <= 2 and let f have no multiple root. Then the proportion of    *)
(*     the n in 1, ..., N for which f(n) is squarefree tends, as N grows, to *)
(*     the limit c of the same products, that is, to the product of the      *)
(*     1 - w(p) / p^2 over all the primes; and c > 0 if and only if no       *)
(*     square of a prime divides all the values f(n).                        *)
(*                                                                           *)
(* For the degrees up to 3 the theorem on the squarefree values of a         *)
(* polynomial is known without the abc conjecture: T. Estermann, "Einige     *)
(* Saetze ueber quadratfreie Zahlen", Mathematische Annalen 105 (1931),      *)
(* 653-662 (on the numbers n^2 + h); G. Ricci, "Ricerche aritmetiche sui     *)
(* polinomi", Rendiconti del Circolo Matematico di Palermo 57 (1933),        *)
(* 433-475; P. Erdos, "Arithmetical properties of polynomials", Journal of   *)
(* the London Mathematical Society 28 (1953), 416-425; C. Hooley, "On the    *)
(* power free values of polynomials", Mathematika 14 (1967), 21-26. Of this, *)
(* (3) is what is proved here: the degrees up to 2, with a proof that is not *)
(* said to be that of these papers, and without a rate for the convergence.  *)
(* For every degree Extras/abc_app_squarefree_values.ml takes the density of *)
(* the squarefree values from the abc conjecture, which is a theorem of this *)
(* repository (A. Granville, "ABC allows us to count squarefrees",           *)
(* International Mathematics Research Notices 1998, no. 19, 991-1009); it    *)
(* finds a number k as in (2) for every f without multiple root, and it      *)
(* cites SQUAREFREE_VALUES_SIEVE and SQUAREFREE_VALUES_DENSITY of this file. *)
(* No hypothesis is used here, and this file needs HOL Light's library alone *)
(* and Extras/prime_square_sieve.ml, which needs that library alone: its     *)
(* load reads no other proof of this repository. In the statements:          *)
(*                                                                           *)
(* - a:num->real gives the coefficients, and !i. integer(a i) says that they *)
(*   are integers (only the a i with i <= d occur). d is a bound of the      *)
(*   degree: a d may be 0, and d = 0 is admitted.                            *)
(*   sum(0..d) (\i. a i * x pow i) is f(x) for a real number x and           *)
(*   sum(1..d) (\i. &i * a i * x pow (i - 1)) is f'(x); & embeds the natural *)
(*   numbers in the real numbers, and x pow i is the power with a natural    *)
(*   exponent.                                                               *)
(* - vsum(0..d) (\i. Cx(a i) * z pow i) is f(z) for a complex number z, with *)
(*   Cx the embedding of the real numbers in the complex numbers, and        *)
(*   vsum(1..d) (\i. Cx(&i * a i) * z pow (i - 1)) is f'(z). The hypothesis  *)
(*   of SQUAREFREE_VALUES_QUADRATIC says that no complex z has               *)
(*   f(z) = f'(z) = 0: f has no multiple root. It excludes the polynomial 0  *)
(*   and admits the constants other than 0.                                  *)
(* - ?m. &m = abs(sum(0..d) (\i. a i * &n pow i)) /\ p EXP 2 divides m says  *)
(*   that p^2 divides f(n): m is the natural number |f(n)|, and for f(n) = 0 *)
(*   it is 0, which every p^2 divides. With squarefree m in the place of the *)
(*   divisibility it says that f(n) is squarefree; squarefree is the         *)
(*   predicate of Library/pocklington.ml of HOL Light, for which 0 is not    *)
(*   squarefree. So a zero of f is not a squarefree value, and the sign of   *)
(*   f(n) does not matter.                                                   *)
(* - CARD {r | r < p EXP 2 /\ ...} is w(p), and                              *)
(*   product {p | prime p /\ p <= z} (\p. ...) is the product over the       *)
(*   primes p <= z. (s ---> c) sequentially says that the sequence s of real *)
(*   numbers tends to c. The products do not increase with z and lie between *)
(*   0 and 1, so they have a limit for every f; it is the value of the       *)
(*   infinite product. (The term of the second sequence at N = 0 is 0 / 0,   *)
(*   which is 0 in HOL Light.)                                               *)
(* - p EXP 4 <= n EXP 3 says p <= n^(3/4), and n EXP 3 < q EXP 4 says        *)
(*   q > n^(3/4), in natural numbers.                                        *)
(* - In INT_POLY_ROOTS_MOD_SQUARE the coefficients b i are integers of the   *)
(*   type int, isum is the sum of integers, and & embeds the natural numbers *)
(*   in the integers.                                                        *)
(*                                                                           *)
(* The route.                                                                *)
(* (a) Taylor's formula to the second order: for integers x and h there is   *)
(*     an integer e with f(x + h) = f(x) + h f'(x) + h^2 e                   *)
(*     (INT_POLY_TAYLOR_SQUARE, from the monomials:                          *)
(*     INT_POLY_MONOMIAL_TAYLOR). So q divides f(x + q t) if and only if it  *)
(*     divides f(x) (INT_POLY_PERIODIC).                                     *)
(* (b) The roots modulo p^2. Let p be a prime such that no integer x has     *)
(*     p | f(x) and p | f'(x). If r and r + p t are roots of f modulo p^2,   *)
(*     then p^2 divides p t f'(r) by (a), so p divides t: a root modulo p^2  *)
(*     is determined modulo p^2 by its residue modulo p. So r |-> r mod p is *)
(*     injective on the roots r < p^2 of f modulo p^2, and its values are    *)
(*     roots of f modulo p among 0, ..., p - 1. Of these there are at most d *)
(*     by Lagrange's theorem (INT_POLY_LAGRANGE of Library/primitive.ml),    *)
(*     which asks that not all coefficients are divisible by p; if they      *)
(*     were, p would divide f(0) and f'(0). This is                          *)
(*     INT_POLY_ROOTS_MOD_SQUARE; the prime 2 is not special. (It is the     *)
(*     uniqueness of the lift in Hensel's lemma. ANT/hensel.ml of HOL Light  *)
(*     has that lemma for the polynomials of Library/ringtheory.ml, in       *)
(*     another writing of the polynomials (HENSEL_LEMMA_UNIQUE,              *)
(*     HENSEL_LEMMA_INTEGER); what is needed here is a count, and it is      *)
(*     proved from (a).)                                                     *)
(* (c) Real coefficients that are integers are the images of integers b i,   *)
(*     with the same values of f and of f' and the same divisibility of the  *)
(*     values (POLY_VALUE_INT), and |f(n)| is a natural number v(n)          *)
(*     (POLY_VALUE_NUM). So q | f(n + q) if and only if q | f(n)             *)
(*     (POLY_VALUE_PERIODIC, by (a)); and if u f + v f' = k at the integers, *)
(*     as in (2), then w(p) <= d for every prime p that does not divide k    *)
(*     (POLY_SQUARE_ROOTS_BOUND, by (b): p | f(x) and p | f'(x) would give   *)
(*     p | k).                                                               *)
(* (d) The sieve. PRIME_SQUARE_SIEVE of Extras/prime_square_sieve.ml is (2)  *)
(*     for any sets S(p) of natural numbers that are periodic modulo p^2,    *)
(*     with one bound for the number of their residues modulo p^2 from some  *)
(*     prime on. For S(p) the set of the n with p^2 | f(n) these hypotheses  *)
(*     are (c), with the bound d for the primes p > k, and the conclusion is *)
(*     SQUAREFREE_VALUES_SIEVE.                                              *)
(* (e) From the two densities. f(n) is squarefree if and only if no p^2 with *)
(*     a prime p <= n^(3/4) divides it and no q^2 with a prime q > n^(3/4)   *)
(*     does (SQUAREFREE_PRIME of Library/pocklington.ml). So among 1, ..., N *)
(*     the number of the n of the first kind exceeds the number of the n     *)
(*     with f(n) squarefree by at most the number of the n for which some    *)
(*     q^2 with a prime q > n^(3/4) divides f(n). If these n have the        *)
(*     density 0, the squarefree values have the density of the n of the     *)
(*     first kind (SQUAREFREE_VALUES_DENSITY).                               *)
(* (f) Degree at most 2: the number k. For f(x) = b0 + b1 x + b2 x^2 and     *)
(*     D = b1^2 - 4 b0 b2: (b1 + 2 b2 x) f'(x) - 4 b2 f(x) = D. If D = 0 and *)
(*     f has no multiple root, then b1 = b2 = 0 and f = b0 is not 0.         *)
(*     Multiplied by D, or by b0 in the second case, the identity has the    *)
(*     natural number D^2, or b0^2, on its right side                        *)
(*     (SQUAREFREE_VALUES_QUADRATIC_IDENTITY). The sums up to d = 0, 1, 2    *)
(*     are the cases b1 = b2 = 0, b2 = 0 and the general one                 *)
(*     (SQUAREFREE_VALUES_QUADRATIC_BEZOUT).                                 *)
(* (g) Degree at most 2: the large primes. Let n <= N, and let q be a prime  *)
(*     with q > n^(3/4) and q^2 | f(n); then n < q^2. If f(n) is not 0, then *)
(*     q^2 <= |f(n)| <= A n^2, with A the sum of the |a_i|                   *)
(*     (POLY_VALUE_BOUND), so q <= K n <= K N for a natural number K > A. If *)
(*     f(n) = 0, then q1^2 divides f(n) for a prime q1 > N (EUCLID of        *)
(*     Library/prime.ml), and n < q1^2. If for every prime q at most B       *)
(*     numbers r < q^2 have q^2 | f(r), there are at most B (pi(K N) + 1)    *)
(*     such n, with pi(x) the number of the primes up to x                   *)
(*     (SQUAREFREE_VALUES_LARGE_PRIMES_COUNT). B = d + k^2 serves: by (c)    *)
(*     for the primes that do not divide k, and as q^2 <= k^2 for those that *)
(*     do. As pi(K N) / N tends to 0 (SQUAREFREE_VALUES_PRIMES_THIN, from    *)
(*     the prime number theorem PNT of 100/pnt.ml), these n have the density *)
(*     0 (SQUAREFREE_VALUES_QUADRATIC_LARGE_PRIMES).                         *)
(* (h) SQUAREFREE_VALUES_QUADRATIC is (f), (d), (g) and (e).                 *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   INT_POLY_MONOMIAL_TAYLOR      (x + h)^i = x^i + h i x^(i-1) + h^2 e     *)
(*   INT_POLY_TAYLOR_SQUARE        f(x + h) = f(x) + h f'(x) + h^2 e         *)
(*   INT_POLY_PERIODIC             q | f(x + q t) if and only if q | f(x)    *)
(*   POLY_VALUE_INT                the coefficients as integers of the type  *)
(*                                 int                                       *)
(*   POLY_VALUE_NUM                |f(n)| is a natural number v(n)           *)
(*   POLY_VALUE_PERIODIC           q | f(n + q) if and only if q | f(n)      *)
(*   POLY_SQUARE_ROOTS_BOUND       w(p) <= d if p does not divide k          *)
(*   SQUAREFREE_VALUES_DENSITY     the density of the squarefree values      *)
(*                                 from the two densities of (e)             *)
(*   SQUAREFREE_VALUES_QUADRATIC_IDENTITY                                    *)
(*                                 u f + v f' = k for b0 + b1 x + b2 x^2     *)
(*   SQUAREFREE_VALUES_QUADRATIC_BEZOUT                                      *)
(*                                 the same for the sums up to d <= 2        *)
(*   POLY_VALUE_BOUND              |f(x)| <= A x^d for real x >= 1           *)
(*   SQUAREFREE_VALUES_PRIMES_THIN pi(K N) / N tends to 0                    *)
(*   SQUAREFREE_VALUES_LARGE_PRIMES_COUNT                                    *)
(*                                 the count of (g)                          *)
(*   SQUAREFREE_VALUES_QUADRATIC_LARGE_PRIMES                                *)
(*                                 the density 0 of (g)                      *)
(*                                                                           *)
(* Needs, of this repository, Extras/prime_square_sieve.ml                   *)
(* (PRIME_SQUARE_SIEVE), and of HOL Light: Library/floor.ml (INTEGER_CLOSED, *)
(* INTEGER_SUM, REAL_OF_INT_OF_REAL), Library/prime.ml (DIVIDES_0, EUCLID,   *)
(* PRIME_0), Library/pocklington.ml (squarefree, CONG_IMP_EQ,                *)
(* SQUAREFREE_PRIME), Library/isum.ml (int_isum, ISUM_CLAUSES_NUMSEG,        *)
(* ISUM_CLOSED), Library/primitive.ml (INT_POLY_LAGRANGE, INT_PRIME,         *)
(* FINITE_INTSEG_RESTRICT), Multivariate/transcendentals.ml (LOG_POS_LT),    *)
(* Multivariate/realanalysis.ml (the limits of sequences of real numbers:    *)
(* REALLIM_1_OVER_LOG, REALLIM_1_OVER_N, REALLIM_MUL, REALLIM_NULL_ADD,      *)
(* REALLIM_NULL_COMPARISON, REALLIM_NULL_LMUL, REALLIM_TRANSFORM,            *)
(* REALLIM_TRANSFORM_EVENTUALLY) and 100/pnt.ml (PNT, FINITE_ATMOST); and of *)
(* the files that these read, Library/integer.ml (int_prime,                 *)
(* INT_CONG_0_DIVIDES, INT_DIVIDES_0, INT_DIVIDES_ADD, INT_DIVIDES_LMUL,     *)
(* INT_DIVIDES_RMUL, INT_PRIME_DIVPROD_EQ), Library/card.ml                  *)
(* (CARD_LE_CARD_IMP), Multivariate/vectors.ml (vsum, EXPAND_VSUM_CONV),     *)
(* Multivariate/complex_algebra.ml (Cx, CX_ADD, CX_INJ, CX_MUL, CX_POW,      *)
(* complex_pow, COMPLEX_ADD_LID, COMPLEX_ADD_RID, COMPLEX_MUL_LZERO,         *)
(* COMPLEX_MUL_RID, COMPLEX_POW_1, COMPLEX_VEC_0) and Multivariate/metric.ml *)
(* (sequentially, ALWAYS_EVENTUALLY, EVENTUALLY_SEQUENTIALLY,                *)
(* REALLIM_SEQUENTIALLY). Priority: real (the integers of the type int are   *)
(* annotated).                                                               *)
(* ========================================================================= *)

(* This file reads no file of the repository but                             *)
(* Extras/prime_square_sieve.ml, which reads none. A file that needs it      *)
(* beside other files of the repository names those first: those that read   *)
(* the proof of the Riemann hypothesis read with it                          *)
(* Multivariate/make_complex.ml of HOL Light, which must be read before the  *)
(* files that need parts of it.                                              *)

type_invention_error := false;;
needs "Extras/prime_square_sieve.ml";;
type_invention_error := false;;
needs "Library/floor.ml";;
type_invention_error := false;;
needs "Library/prime.ml";;
type_invention_error := false;;
needs "Library/pocklington.ml";;
type_invention_error := false;;
needs "Library/isum.ml";;
type_invention_error := false;;
needs "Library/primitive.ml";;
type_invention_error := false;;
needs "Multivariate/transcendentals.ml";;
type_invention_error := false;;
needs "Multivariate/realanalysis.ml";;
type_invention_error := false;;
needs "100/pnt.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Taylor's formula to the second order for a polynomial with integer        *)
(* coefficients b i, and the periodicity of its values modulo q.             *)
(*                                                                           *)
(* INT_POLY_MONOMIAL_TAYLOR: (x + h)^i = x^i + h i x^(i-1) + h^2 e for an    *)
(* integer e, by induction on i: if e serves for i, then                     *)
(* i x^(i-1) + x e + h e serves for i + 1.                                   *)
(*                                                                           *)
(* INT_POLY_TAYLOR_SQUARE: f(x + h) = f(x) + h f'(x) + h^2 e for an integer  *)
(* e, by induction on d from the monomials.                                  *)
(*                                                                           *)
(* INT_POLY_PERIODIC: q divides f(x + q t) if and only if it divides f(x),   *)
(* as f(x + q t) = f(x) + q t f'(x) + q^2 t^2 e.                             *)
(* ------------------------------------------------------------------------- *)

let INT_POLY_MONOMIAL_TAYLOR = prove
 (`!i (x:int) h.
        ?e. (x + h) pow i = x pow i + h * &i * x pow (i - 1) + h pow 2 * e`,
  INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [EXISTS_TAC `&0:int` THEN REWRITE_TAC[INT_POW] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `e:int` o SPECL [`x:int`; `h:int`]) THEN
  EXISTS_TAC `&i * x pow (i - 1) + x * e + h * e:int` THEN
  ASM_REWRITE_TAC[INT_POW; SUC_SUB1; GSYM INT_OF_NUM_SUC] THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `j:num` SUBST_ALL_TAC)
   (SPEC `i:num` num_CASES) THEN
  REWRITE_TAC[INT_POW; SUC_SUB1; GSYM INT_OF_NUM_SUC; SUB_0] THEN
  CONV_TAC INT_RING);;

let INT_POLY_TAYLOR_SQUARE = prove
 (`!(b:num->int) d x h.
        ?e. isum(0..d) (\i. b i * (x + h) pow i) =
            isum(0..d) (\i. b i * x pow i) +
            h * isum(1..d) (\i. &i * b i * x pow (i - 1)) + h pow 2 * e`,
  GEN_TAC THEN INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [EXISTS_TAC `&0:int` THEN
    REWRITE_TAC[ISUM_CLAUSES_NUMSEG; ARITH; INT_POW] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `e:int` o SPECL [`x:int`; `h:int`]) THEN
  X_CHOOSE_TAC `e1:int`
   (SPECL [`SUC d`; `x:int`; `h:int`] INT_POLY_MONOMIAL_TAYLOR) THEN
  EXISTS_TAC `e + b(SUC d) * e1:int` THEN
  ASM_REWRITE_TAC[ISUM_CLAUSES_NUMSEG; LE_0; ARITH_RULE `1 <= SUC d`] THEN
  CONV_TAC INT_RING);;

let INT_POLY_PERIODIC = prove
 (`!(b:num->int) d q x t.
        q divides isum(0..d) (\i. b i * (x + q * t) pow i) <=>
        q divides isum(0..d) (\i. b i * x pow i)`,
  REPEAT GEN_TAC THEN
  X_CHOOSE_THEN `e:int` SUBST1_TAC
   (SPECL [`b:num->int`; `d:num`; `x:int`; `q * t:int`]
      INT_POLY_TAYLOR_SQUARE) THEN
  SPEC_TAC(`isum(0..d) (\i. (b:num->int) i * x pow i)`,`A:int`) THEN
  SPEC_TAC(`isum(1..d) (\i. &i * (b:num->int) i * x pow (i - 1))`,`G:int`) THEN
  CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* At most d residues r modulo p^2 with p^2 | f(r), for a prime p such that  *)
(* no integer x has p | f(x) and p | f'(x).                                  *)
(*                                                                           *)
(* INT_POLY_ROOTS_MOD_SQUARE. First the lift is unique: if p^2 divides f(x)  *)
(* and f(x + p t), then by INT_POLY_TAYLOR_SQUARE p^2 divides p t f'(x), so  *)
(* p divides t f'(x), and p divides t as it does not divide f'(x)            *)
(* (INT_PRIME_DIVPROD_EQ). The map r |-> r mod p sends the roots r < p^2 of  *)
(* f modulo p^2 to integers x with 0 <= x <= p - 1 and p | f(x)              *)
(* (INT_POLY_PERIODIC, as r = r mod p + p (r div p)), and it is injective on *)
(* them: if r mod p = s mod p, then s = r + p t for an integer t, p divides  *)
(* t, so r and s are congruent modulo p^2 and below p^2 (CONG_IMP_EQ). So    *)
(* the roots modulo p^2 are at most as many as these x (CARD_LE_CARD_IMP),   *)
(* and these are at most d by INT_POLY_LAGRANGE; its hypothesis, that some   *)
(* b i with i <= d is not divisible by p, holds because otherwise p would    *)
(* divide both sums at x = 0 (ISUM_CLOSED).                                  *)
(* ------------------------------------------------------------------------- *)

let INT_POLY_ROOTS_MOD_SQUARE = prove
 (`!(b:num->int) d p.
        prime p /\
        (!x. (&p:int) divides isum(0..d) (\i. b i * x pow i)
             ==> ~((&p:int) divides isum(1..d) (\i. &i * b i * x pow (i - 1))))
        ==> CARD {r | r < p EXP 2 /\
                      (&p:int) pow 2 divides isum(0..d) (\i. b i * &r pow i)}
            <= d`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ int_prime(&p) /\ ~(&p:int = &0)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_PRIME; INT_OF_NUM_EQ] THEN ASM_MESON_TAC[PRIME_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x t:int. (&p:int) pow 2 divides isum(0..d) (\i. b i * x pow i) /\
              (&p:int) pow 2 divides
              isum(0..d) (\i. b i * (x + &p * t) pow i)
              ==> (&p:int) divides t`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    X_CHOOSE_THEN `e:int` SUBST1_TAC
     (SPECL [`b:num->int`; `d:num`; `x:int`; `&p * t:int`]
        INT_POLY_TAYLOR_SQUARE) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `(&p:int) divides isum(0..d) (\i. b i * x pow i) /\
      (&p:int) divides t * isum(1..d) (\i. &i * b i * x pow (i - 1))`
    MP_TAC THENL
     [POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
      UNDISCH_TAC `~(&p:int = &0)` THEN
      SPEC_TAC(`isum(0..d) (\i. (b:num->int) i * x pow i)`,`A:int`) THEN
      SPEC_TAC(`isum(1..d) (\i. &i * (b:num->int) i * x pow (i - 1))`,
               `G:int`) THEN
      SPEC_TAC(`&p:int`,`q:int`) THEN CONV_TAC INTEGER_RULE;
      ASM_SIMP_TAC[INT_PRIME_DIVPROD_EQ] THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  TRANS_TAC LE_TRANS
   `CARD {x:int | &0 <= x /\ x <= &p - &1 /\
                  (isum(0..d) (\i. b i * x pow i) == &0) (mod &p)}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CARD_LE_CARD_IMP THEN
    REWRITE_TAC[FINITE_INTSEG_RESTRICT; le_c; IN_ELIM_THM] THEN
    EXISTS_TAC `\r. &(r MOD p):int` THEN
    REWRITE_TAC[INT_POS; INT_CONG_0_DIVIDES; INT_OF_NUM_EQ;
                INT_ARITH `x <= p - &1 <=> x < p:int`; INT_OF_NUM_LT] THEN
    ASM_REWRITE_TAC[MOD_LT_EQ] THEN CONJ_TAC THENL
     [X_GEN_TAC `r:num` THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      MP_TAC(SPECL [`b:num->int`; `d:num`; `&p:int`; `&(r MOD p):int`;
                    `&(r DIV p):int`] INT_POLY_PERIODIC) THEN
      REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_MUL] THEN
      ONCE_REWRITE_TAC[ADD_SYM] THEN REWRITE_TAC[DIVISION_SIMP] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      SPEC_TAC(`isum(0..d) (\i. (b:num->int) i * &r pow i)`,`A:int`) THEN
      CONV_TAC INTEGER_RULE;
      MAP_EVERY X_GEN_TAC [`r:num`; `s:num`] THEN STRIP_TAC THEN
      MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `p EXP 2` THEN
      ASM_REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_POW] THEN
      SUBGOAL_THEN `?t:int. &r + &p * t:int = &s` (X_CHOOSE_TAC `t:int`) THENL
       [UNDISCH_TAC `r MOD p = s MOD p` THEN
        REWRITE_TAC[GSYM CONG; num_congruent] THEN CONV_TAC INTEGER_RULE;
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`&r:int`; `t:int`]) THEN
      ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      CONV_TAC INTEGER_RULE];
    MP_TAC(ISPECL [`&p:int`; `&0:int`; `&p - &1:int`] INT_POLY_LAGRANGE) THEN
    ASM_REWRITE_TAC[INT_ARITH `(p - &1) - &0:int < p`] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[INT_CONG_0_DIVIDES] THEN DISCH_TAC THEN
    UNDISCH_TAC
     `!x. (&p:int) divides isum(0..d) (\i. b i * x pow i)
          ==> ~((&p:int) divides
                isum(1..d) (\i. &i * b i * x pow (i - 1)))` THEN
    REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN EXISTS_TAC `&0:int` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`\x:int. (&p:int) divides x`;
                     `\i. (b:num->int) i * &0 pow i`; `0..d`] ISUM_CLOSED);
      MP_TAC(ISPECL [`\x:int. (&p:int) divides x`;
                     `\i. &i * (b:num->int) i * &0 pow (i - 1)`; `1..d`]
        ISUM_CLOSED)] THEN
    REWRITE_TAC[INT_DIVIDES_0; IN_NUMSEG] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[INT_DIVIDES_ADD; INT_DIVIDES_RMUL; INT_DIVIDES_LMUL]]);;

(* ------------------------------------------------------------------------- *)
(* Real coefficients a i that are integers.                                  *)
(*                                                                           *)
(* POLY_VALUE_INT: there are integers b i of the type int with the values of *)
(* f and of f' at every integer x as before, and such that "q divides f(n)", *)
(* written with the natural number |f(n)|, is the divisibility of the sum of *)
(* integers by q. (b i is int_of_real(a i); for an integer w the natural     *)
(* number |w| is divisible by q if and only if w is: INT_DIVIDES_RABS.)      *)
(*                                                                           *)
(* POLY_VALUE_NUM: there is v with v(n) = |f(n)| for every natural number n. *)
(* The proofs below write the values with it.                                *)
(*                                                                           *)
(* POLY_VALUE_PERIODIC: q divides f(n + q) if and only if it divides f(n)    *)
(* (INT_POLY_PERIODIC at t = 1).                                             *)
(*                                                                           *)
(* POLY_SQUARE_ROOTS_BOUND: if for every integer x there are integers u, v   *)
(* with u f(x) + v f'(x) = k, and the prime p does not divide k, then at     *)
(* most d residues r modulo p^2 have p^2 | f(r): INT_POLY_ROOTS_MOD_SQUARE,  *)
(* whose hypothesis holds because p | f(x) and p | f'(x) would give p | k.   *)
(* (For k = 0 no prime is admitted.)                                         *)
(* ------------------------------------------------------------------------- *)

let POLY_VALUE_INT = prove
 (`!a d. (!i. integer(a i))
        ==> ?b:num->int.
               (!x. sum(0..d) (\i. a i * real_of_int x pow i) =
                    real_of_int(isum(0..d) (\i. b i * x pow i))) /\
               (!x. sum(1..d) (\i. &i * a i * real_of_int x pow (i - 1)) =
                    real_of_int(isum(1..d) (\i. &i * b i * x pow (i - 1)))) /\
               (!q n. (?m. &m = abs(sum(0..d) (\i. a i * &n pow i)) /\
                           q divides m) <=>
                      &q divides isum(0..d) (\i. b i * &n pow i))`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `\i. int_of_real((a:num->real) i)` THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(p /\ q) /\ (p ==> r) ==> p /\ q /\ r`) THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[int_isum; int_mul_th; int_pow_th; int_of_num_th;
                 REAL_OF_INT_OF_REAL];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> REPEAT GEN_TAC THEN MP_TAC(SPEC `&n:int` th)) THEN
  REWRITE_TAC[int_of_num_th] THEN DISCH_THEN SUBST1_TAC THEN
  SPEC_TAC(`isum(0..d) (\i. int_of_real(a i) * &n pow i)`,`w:int`) THEN
  X_GEN_TAC `w:int` THEN
  SUBGOAL_THEN `?k. abs(w:int) = &k` (X_CHOOSE_TAC `k:num`) THENL
   [REWRITE_TAC[INT_OF_NUM_EXISTS; INT_ABS_POS]; ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM INT_DIVIDES_RABS] THEN
  ASM_REWRITE_TAC[GSYM int_abs_th; int_of_num_th; GSYM num_divides;
                  REAL_OF_NUM_EQ; UNWIND_THM2]);;

let POLY_VALUE_NUM = prove
 (`!a d. (!i. integer(a i))
        ==> ?v. !n. &(v n) = abs(sum(0..d) (\i. a i * &n pow i))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM SKOLEM_THM] THEN GEN_TAC THEN
  ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN REWRITE_TAC[GSYM integer] THEN
  MATCH_MP_TAC INTEGER_SUM THEN ASM_SIMP_TAC[INTEGER_CLOSED]);;

let POLY_VALUE_PERIODIC = prove
 (`!a d q n.
        (!i. integer(a i))
        ==> ((?m. &m = abs(sum(0..d) (\i. a i * &(n + q) pow i)) /\
                  q divides m) <=>
             (?m. &m = abs(sum(0..d) (\i. a i * &n pow i)) /\ q divides m))`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `b:num->int` STRIP_ASSUME_TAC o
    SPEC `d:num` o MATCH_MP POLY_VALUE_INT) THEN
  ASM_REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
  MP_TAC(SPECL [`b:num->int`; `d:num`; `&q:int`; `&n:int`; `&1:int`]
    INT_POLY_PERIODIC) THEN
  REWRITE_TAC[INT_MUL_RID]);;

let POLY_SQUARE_ROOTS_BOUND = prove
 (`!a d k.
        (!i. integer(a i)) /\
        (!x. integer x
             ==> ?u v. integer u /\ integer v /\
                       u * sum(0..d) (\i. a i * x pow i) +
                       v * sum(1..d) (\i. &i * a i * x pow (i - 1)) = &k)
        ==> !p. prime p /\ ~(p divides k)
                ==> CARD {r | r < p EXP 2 /\
                              ?m. &m = abs(sum(0..d) (\i. a i * &r pow i)) /\
                                  p EXP 2 divides m} <= d`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `b:num->int` STRIP_ASSUME_TAC o
    SPEC `d:num` o MATCH_MP POLY_VALUE_INT) THEN
  ASM_REWRITE_TAC[GSYM INT_OF_NUM_POW] THEN
  MATCH_MP_TAC INT_POLY_ROOTS_MOD_SQUARE THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:int` THEN REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `real_of_int x`) THEN
  ASM_REWRITE_TAC[INTEGER_REAL_OF_INT; NOT_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:real`; `v:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(&p:int) divides &k` MP_TAC THENL
   [SUBGOAL_THEN
     `&k:int = int_of_real u * isum(0..d) (\i. b i * x pow i) +
               int_of_real v * isum(1..d) (\i. &i * b i * x pow (i - 1))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[int_eq; int_add_th; int_mul_th; int_of_num_th;
                   REAL_OF_INT_OF_REAL];
      ASM_SIMP_TAC[INT_DIVIDES_ADD; INT_DIVIDES_LMUL]];
    ASM_REWRITE_TAC[GSYM num_divides]]);;

(* ------------------------------------------------------------------------- *)
(* The sieve by the squares of the primes for the values of f.               *)
(*                                                                           *)
(* SQUAREFREE_VALUES_SIEVE: PRIME_SQUARE_SIEVE of                            *)
(* Extras/prime_square_sieve.ml for S p n = "p^2 divides f(n)" and the bound *)
(* d. The sets are periodic modulo p^2 by POLY_VALUE_PERIODIC, and a prime   *)
(* p >= k + 1 does not divide k, so POLY_SQUARE_ROOTS_BOUND gives the bound. *)
(* In the third clause "some n is not in S p" is "some n has a value |f(n)|  *)
(* that p^2 does not divide", as |f(n)| is a natural number.                 *)
(* ------------------------------------------------------------------------- *)

let SQUAREFREE_VALUES_SIEVE = prove
 (`!a d k.
        (!i. integer(a i)) /\ ~(k = 0) /\
        (!x. integer x
             ==> ?u v. integer u /\ integer v /\
                       u * sum(0..d) (\i. a i * x pow i) +
                       v * sum(1..d) (\i. &i * a i * x pow (i - 1)) = &k)
        ==> ?c. ((\z. product {p | prime p /\ p <= z}
                        (\p. &1 -
                             &(CARD {r | r < p EXP 2 /\
                                         ?m. &m = abs(sum(0..d)
                                                       (\i. a i * &r pow i)) /\
                                             p EXP 2 divides m}) /
                             &p pow 2))
                 ---> c) sequentially /\
                ((\N. &(CARD {n | n IN 1..N /\
                                 !p. prime p /\ p EXP 4 <= n EXP 3
                                     ==> ~(?m. &m = abs(sum(0..d)
                                                   (\i. a i * &n pow i)) /\
                                               p EXP 2 divides m)}) / &N)
                 ---> c) sequentially /\
                (&0 < c <=>
                 !p. prime p
                     ==> ?n m. &m = abs(sum(0..d) (\i. a i * &n pow i)) /\
                               ~(p EXP 2 divides m))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`\p n. ?m. &m = abs(sum(0..d) (\i. a i * &n pow i)) /\
               p EXP 2 divides m`; `d:num`] PRIME_SQUARE_SIEVE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[POLY_VALUE_PERIODIC] THEN EXISTS_TAC `k + 1` THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`a:num->real`; `d:num`; `k:num`]
      POLY_SQUARE_ROOTS_BOUND) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
    ASM_ARITH_TAC;
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:real` THEN
    REPEAT(MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[]) THEN
    DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM(X_CHOOSE_THEN `v:num->num` (fun th -> REWRITE_TAC[GSYM th]) o
      SPEC `d:num` o MATCH_MP POLY_VALUE_NUM) THEN
    REWRITE_TAC[REAL_OF_NUM_EQ; UNWIND_THM2]]);;

(* ------------------------------------------------------------------------- *)
(* From the two densities to the density of the squarefree values.           *)
(*                                                                           *)
(* SQUAREFREE_VALUES_DENSITY: if the n for which no p^2 with a prime p,      *)
(* p^4 <= n^3, divides f(n) have the density c, and the n for which some q^2 *)
(* with a prime q, n^3 < q^4, divides f(n) have the density 0, then the n    *)
(* with f(n) squarefree have the density c. With the values written as v(n): *)
(* in 1, ..., N the third set is in the first, and the first is in the union *)
(* of the third and the second (SQUAREFREE_PRIME), so the first count        *)
(* exceeds the third by at most the second, and the two proportions differ   *)
(* by a sequence that tends to 0 (REALLIM_NULL_COMPARISON,                   *)
(* REALLIM_TRANSFORM).                                                       *)
(* ------------------------------------------------------------------------- *)

let SQUAREFREE_VALUES_DENSITY = prove
 (`!a d c. (!i. integer(a i)) /\
          ((\N. &(CARD {n | n IN 1..N /\
                           !p. prime p /\ p EXP 4 <= n EXP 3
                               ==> ~(?m. &m = abs(sum(0..d)
                                                   (\i. a i * &n pow i)) /\
                                         p EXP 2 divides m)}) / &N)
           ---> c) sequentially /\
          ((\N. &(CARD {n | n IN 1..N /\
                           ?q m. prime q /\ n EXP 3 < q EXP 4 /\
                                 &m = abs(sum(0..d) (\i. a i * &n pow i)) /\
                                 q EXP 2 divides m}) / &N)
           ---> &0) sequentially
          ==> ((\N. &(CARD {n | n IN 1..N /\
                               ?m. &m = abs(sum(0..d) (\i. a i * &n pow i)) /\
                                   squarefree m}) / &N)
               ---> c) sequentially`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `v:num->num` (fun th -> REWRITE_TAC[GSYM th]) o
    SPEC `d:num` o MATCH_MP POLY_VALUE_NUM) THEN
  REWRITE_TAC[REAL_OF_NUM_EQ; UNWIND_THM2] THEN STRIP_TAC THEN
  MATCH_MP_TAC REALLIM_TRANSFORM THEN
  EXISTS_TAC
   `\N. &(CARD {n | n IN 1..N /\
                    !p. prime p /\ p EXP 4 <= n EXP 3
                        ==> ~(p EXP 2 divides v n)}) / &N` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT]
    REALLIM_NULL_COMPARISON)) THEN
  MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `N:num` THEN
  REWRITE_TAC[real_div; GSYM REAL_SUB_RDISTRIB; REAL_ABS_MUL; REAL_ABS_INV;
              REAL_ABS_NUM] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_LE_INV_EQ; REAL_POS] THEN
  MATCH_MP_TAC(REAL_ARITH `a <= u /\ u <= a + l ==> abs(u - a) <= l`) THEN
  REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_LE] THEN CONJ_TAC THENL
   [ALL_TAC;
    W(MP_TAC o PART_MATCH (rand o rand) CARD_UNION_LE o rand o snd) THEN
    SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG] THEN
    MATCH_MP_TAC(ARITH_RULE `(u:num) <= x ==> x <= y ==> u <= y`)] THEN
  MATCH_MP_TAC CARD_SUBSET THEN
  SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG; FINITE_UNION] THEN
  REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM; SQUAREFREE_PRIME] THEN
  MESON_TAC[NOT_LE]);;

(* ------------------------------------------------------------------------- *)
(* Degree at most 2: a natural number k <> 0 with u f + v f' = k at the      *)
(* integers.                                                                 *)
(*                                                                           *)
(* SQUAREFREE_VALUES_QUADRATIC_IDENTITY: for integers b0, b1, b2 such that   *)
(* b0 + b1 z + b2 z^2 and b1 + 2 b2 z have no common complex root. Let       *)
(* D = b1^2 - 4 b0 b2. If D = 0, then b2 = 0 (otherwise -b1 / (2 b2) is a    *)
(* common root), so b1 = 0, and b0 is not 0 (otherwise 0 is a common root):  *)
(* w = b0, u = 1, v = 0. If D is not 0: w = D, u = -4 b2, v = 2 b2 x + b1.   *)
(* In both cases u f + v f' = w, and k = w^2 with w u and w v.               *)
(*                                                                           *)
(* SQUAREFREE_VALUES_QUADRATIC_BEZOUT: the same for the sums up to d <= 2,   *)
(* which are the cases (a 0, 0, 0), (a 0, a 1, 0) and (a 0, a 1, a 2) of the *)
(* identity.                                                                 *)
(* ------------------------------------------------------------------------- *)

let SQUAREFREE_VALUES_QUADRATIC_IDENTITY = prove
 (`!b0 b1 b2.
        integer b0 /\ integer b1 /\ integer b2 /\
        ~(?z. Cx b0 + Cx b1 * z + Cx b2 * z pow 2 = Cx(&0) /\
              Cx b1 + Cx(&2 * b2) * z = Cx(&0))
        ==> ?k. ~(k = 0) /\
                !x. integer x
                    ==> ?u v. integer u /\ integer v /\
                              u * (b0 + b1 * x + b2 * x pow 2) +
                              v * (b1 + &2 * b2 * x) = &k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?w. integer w /\ ~(w = &0) /\
        !x. integer x
            ==> ?u v. integer u /\ integer v /\
                      u * (b0 + b1 * x + b2 * x pow 2) +
                      v * (b1 + &2 * b2 * x) = w`
  MP_TAC THENL
   [ASM_CASES_TAC `b1 pow 2 = &4 * b0 * b2` THENL
     [EXISTS_TAC `b0:real` THEN
      SUBGOAL_THEN `b2 = &0 /\ b1 = &0 /\ ~(b0 = &0)` STRIP_ASSUME_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_EXISTS_THM]) THEN
        DISCH_THEN(fun th -> MP_TAC(SPEC `Cx(&0)` th) THEN
                             MP_TAC(SPEC `Cx(--b1 / (&2 * b2))` th)) THEN
        REWRITE_TAC[GSYM CX_MUL; GSYM CX_ADD; GSYM CX_POW; CX_INJ] THEN
        POP_ASSUM MP_TAC THEN CONV_TAC REAL_FIELD;
        ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
        MAP_EVERY EXISTS_TAC [`&1`; `&0`] THEN
        REWRITE_TAC[INTEGER_CLOSED] THEN REAL_ARITH_TAC];
      EXISTS_TAC `b1 pow 2 - &4 * b0 * b2` THEN
      ASM_SIMP_TAC[INTEGER_CLOSED; REAL_SUB_0] THEN REPEAT STRIP_TAC THEN
      MAP_EVERY EXISTS_TAC [`--(&4 * b2)`; `&2 * b2 * x + b1`] THEN
      ASM_SIMP_TAC[INTEGER_CLOSED] THEN CONV_TAC REAL_RING];
    DISCH_THEN(X_CHOOSE_THEN `w:real` STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(X_CHOOSE_TAC `n:num` o GEN_REWRITE_RULE I [integer]) THEN
    EXISTS_TAC `n EXP 2` THEN CONJ_TAC THENL
     [REWRITE_TAC[EXP_EQ_0; ARITH_EQ; GSYM REAL_OF_NUM_EQ] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `x:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:real`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:real` (X_CHOOSE_THEN `v:real`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`w * u:real`; `w * v:real`] THEN
    ASM_SIMP_TAC[INTEGER_CLOSED; GSYM REAL_OF_NUM_POW] THEN
    UNDISCH_THEN `abs w = &n` (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[REAL_POW2_ABS] THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    CONV_TAC REAL_RING]);;

let SQUAREFREE_VALUES_QUADRATIC_BEZOUT = prove
 (`!a d. d <= 2 /\ (!i. integer(a i)) /\
        ~(?z. vsum(0..d) (\i. Cx(a i) * z pow i) = Cx(&0) /\
              vsum(1..d) (\i. Cx(&i * a i) * z pow (i - 1)) = Cx(&0))
        ==> ?k. ~(k = 0) /\
                !x. integer x
                    ==> ?u v. integer u /\ integer v /\
                              u * sum(0..d) (\i. a i * x pow i) +
                              v * sum(1..d) (\i. &i * a i * x pow (i - 1)) =
                              &k`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `d <= 2 <=> d = 0 \/ d = 1 \/ d = 2`; IMP_CONJ] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN DISCH_TAC THENL
   [MP_TAC(SPECL [`(a:num->real) 0`; `&0`; `&0`]
      SQUAREFREE_VALUES_QUADRATIC_IDENTITY);
    MP_TAC(SPECL [`(a:num->real) 0`; `(a:num->real) 1`; `&0`]
      SQUAREFREE_VALUES_QUADRATIC_IDENTITY);
    MP_TAC(SPECL [`(a:num->real) 0`; `(a:num->real) 1`; `(a:num->real) 2`]
      SQUAREFREE_VALUES_QUADRATIC_IDENTITY)] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_VSUM_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_SUM_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASM_REWRITE_TAC[INTEGER_CLOSED; COMPLEX_VEC_0; complex_pow; real_pow;
                  COMPLEX_POW_1; REAL_POW_1; COMPLEX_MUL_RID; REAL_MUL_RID;
                  REAL_MUL_LID; REAL_MUL_LZERO; REAL_MUL_RZERO;
                  COMPLEX_MUL_LZERO; REAL_ADD_RID; REAL_ADD_LID;
                  COMPLEX_ADD_RID; COMPLEX_ADD_LID]);;

(* ------------------------------------------------------------------------- *)
(* Degree at most 2: the n for which the square of a prime q > n^(3/4)       *)
(* divides f(n) have the density 0.                                          *)
(*                                                                           *)
(* POLY_VALUE_BOUND: |f(x)| <= (|a_0| + ... + |a_d|) x^d for real x >= 1.    *)
(* (ABC_APP_LANGEVIN_FORM_UPPER of ABC/abc_app_langevin.ml has this bound    *)
(* for binary forms; that file reads the proof of abc, which this file does  *)
(* not need.)                                                                *)
(*                                                                           *)
(* SQUAREFREE_VALUES_PRIMES_THIN: for K >= 1 the number of the primes up to  *)
(* K N, divided by N, tends to 0. By PNT of 100/pnt.ml the number pi(n) of   *)
(* the primes up to n, divided by n / log n, tends to 1, and 1 / log n tends *)
(* to 0 (REALLIM_1_OVER_LOG), so pi(n) / n tends to 0; at n = K N this is    *)
(* pi(K N) / N divided by K.                                                 *)
(*                                                                           *)
(* SQUAREFREE_VALUES_LARGE_PRIMES_COUNT, for any v with natural values: if   *)
(* for every prime q at most B numbers r < q^2 have q^2 | v(r), and          *)
(* q^2 | v(n) with v(n) not 0 implies q <= K n, then at most B (pi(K N) + 1) *)
(* of the n in 1, ..., N have q^2 | v(n) for a prime q with n^3 < q^4. Such  *)
(* an n is below q^2 (otherwise q^4 <= n^2 <= n^3). If v(n) is not 0, then   *)
(* q <= K n <= K N. If v(n) = 0, then n is below q1^2 and q1^2 | v(n) for a  *)
(* prime q1 > N (EUCLID). So these n lie in the union, over q1 and the       *)
(* primes q <= K N, of the sets of the r < q^2 with q^2 | v(r)               *)
(* (CARD_UNIONS_LE).                                                         *)
(*                                                                           *)
(* SQUAREFREE_VALUES_QUADRATIC_LARGE_PRIMES: the count with v(n) = |f(n)|,   *)
(* B = d + k^2 and K above the sum A of the |a_i|. For a prime q that does   *)
(* not divide k the bound is POLY_SQUARE_ROOTS_BOUND, and a prime that       *)
(* divides k has q^2 <= k^2. If q^2 divides v(n) <> 0, then                  *)
(* q^2 <= v(n) <= A n^d <= (K n)^2 for n >= 1. Divided by N, the count is at *)
(* most B (pi(K N) / N + 1 / N), which tends to 0.                           *)
(* ------------------------------------------------------------------------- *)

let POLY_VALUE_BOUND = prove
 (`!a d x. &1 <= x
          ==> abs(sum(0..d) (\i. a i * x pow i))
              <= sum(0..d) (\i. abs(a i)) * x pow d`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM SUM_RMUL] THEN
  MATCH_MP_TAC SUM_ABS_LE THEN REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_POW] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
  ASM_SIMP_TAC[REAL_ARITH `&1 <= x ==> abs x = x`] THEN
  MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[]);;

let SQUAREFREE_VALUES_PRIMES_THIN = prove
 (`!K. ~(K = 0)
      ==> ((\N. &(CARD {p | prime p /\ p <= K * N}) / &N) ---> &0)
          sequentially`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `((\n. &(CARD {p | prime p /\ p <= n}) / &n) ---> &0) sequentially`
  MP_TAC THENL
   [MP_TAC(MATCH_MP REALLIM_MUL (CONJ PNT REALLIM_1_OVER_LOG)) THEN
    REWRITE_TAC[REAL_MUL_RZERO] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] REALLIM_TRANSFORM_EVENTUALLY) THEN
    REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `2` THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < log(&n) /\ &0 < &n` MP_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LT] THEN CONJ_TAC THENL
       [MATCH_MP_TAC LOG_POS_LT THEN REWRITE_TAC[REAL_OF_NUM_LT]; ALL_TAC] THEN
      ASM_ARITH_TAC;
      CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  REWRITE_TAC[REALLIM_SEQUENTIALLY; REAL_SUB_RZERO] THEN DISCH_TAC THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / &K`) THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_OF_NUM_LT; LE_1] THEN
  DISCH_THEN(X_CHOOSE_TAC `N0:num`) THEN EXISTS_TAC `N0 + 1` THEN
  X_GEN_TAC `N:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `K * N:num`) THEN ANTS_TAC THENL
   [TRANS_TAC LE_TRANS `1 * N:num` THEN
    ASM_SIMP_TAC[LE_MULT_RCANCEL; LE_1] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &K /\ &0 < &N` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; REAL_ABS_DIV; REAL_ABS_MUL;
              REAL_ABS_NUM] THEN
  ASM_SIMP_TAC[REAL_LT_LDIV_EQ; REAL_LT_MUL;
               REAL_FIELD `&0 < k ==> e / k * k * n = e * n`]);;

let SQUAREFREE_VALUES_LARGE_PRIMES_COUNT = prove
 (`!(v:num->num) B K N.
        (!q. prime q
             ==> CARD {r | r < q EXP 2 /\ q EXP 2 divides v r} <= B) /\
        (!n q. 1 <= n /\ ~(v n = 0) /\ q EXP 2 divides v n ==> q <= K * n)
        ==> CARD {n | n IN 1..N /\
                      ?q. prime q /\ n EXP 3 < q EXP 4 /\ q EXP 2 divides v n}
            <= B * (CARD {p | prime p /\ p <= K * N} + 1)`,
  REPEAT STRIP_TAC THEN
  X_CHOOSE_THEN `q1:num` STRIP_ASSUME_TAC (SPEC `N:num` EUCLID) THEN
  ABBREV_TAC `Q = q1 INSERT {p | prime p /\ p <= K * N}` THEN
  SUBGOAL_THEN
   `FINITE(Q:num->bool) /\
    CARD Q <= CARD {p | prime p /\ p <= K * N} + 1 /\
    (!q. q IN Q ==> prime q) /\ q1 IN Q /\
    (!q. prime q /\ q <= K * N ==> q IN Q)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN
    REWRITE_TAC[FORALL_IN_INSERT; IN_INSERT; IN_ELIM_THM] THEN
    SIMP_TAC[FINITE_INSERT; FINITE_ATMOST; CARD_CLAUSES] THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!q. FINITE {r | r < q EXP 2 /\ q EXP 2 divides v r}`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{r:num | r < q EXP 2}` THEN
    REWRITE_TAC[FINITE_NUMSEG_LT] THEN SET_TAC[];
    ALL_TAC] THEN
  TRANS_TAC LE_TRANS
   `CARD(UNIONS {{r | r < q EXP 2 /\ q EXP 2 divides v r} | q IN Q})` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET THEN
    ASM_SIMP_TAC[FINITE_UNIONS; SIMPLE_IMAGE; FORALL_IN_IMAGE;
                 FINITE_IMAGE] THEN
    REWRITE_TAC[SUBSET; IN_UNIONS; EXISTS_IN_IMAGE; IN_ELIM_THM;
                IN_NUMSEG] THEN
    X_GEN_TAC `n:num` THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
     (X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC)) THEN
    ASM_CASES_TAC `(v:num->num) n = 0` THENL
     [EXISTS_TAC `q1:num` THEN ASM_REWRITE_TAC[DIVIDES_0] THEN
      MP_TAC(SPEC `q1:num` LE_SQUARE_REFL) THEN REWRITE_TAC[EXP_2] THEN
      ASM_ARITH_TAC;
      EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        TRANS_TAC LE_TRANS `K * n:num` THEN ASM_SIMP_TAC[LE_MULT_LCANCEL];
        REWRITE_TAC[GSYM NOT_LE] THEN
        DISCH_THEN(MP_TAC o MATCH_MP
         (SPECL [`q EXP 2`; `n:num`; `2`] EXP_MONO_LE_IMP)) THEN
        REWRITE_TAC[EXP_EXP] THEN CONV_TAC NUM_REDUCE_CONV THEN
        SUBGOAL_THEN `n EXP 2 <= n EXP 3` MP_TAC THENL
         [REWRITE_TAC[LE_EXP; ARITH; COND_ID]; ASM_ARITH_TAC]]];
    TRANS_TAC LE_TRANS `CARD(Q:num->bool) * B` THEN CONJ_TAC THENL
     [MATCH_MP_TAC CARD_UNIONS_LE THEN ASM_SIMP_TAC[HAS_SIZE];
      GEN_REWRITE_TAC RAND_CONV [MULT_SYM] THEN
      ASM_REWRITE_TAC[LE_MULT_RCANCEL]]]);;

let SQUAREFREE_VALUES_QUADRATIC_LARGE_PRIMES = prove
 (`!a d k.
        d <= 2 /\ (!i. integer(a i)) /\ ~(k = 0) /\
        (!x. integer x
             ==> ?u v. integer u /\ integer v /\
                       u * sum(0..d) (\i. a i * x pow i) +
                       v * sum(1..d) (\i. &i * a i * x pow (i - 1)) = &k)
        ==> ((\N. &(CARD {n | n IN 1..N /\
                               ?q m. prime q /\ n EXP 3 < q EXP 4 /\
                                     &m = abs(sum(0..d)
                                               (\i. a i * &n pow i)) /\
                                     q EXP 2 divides m}) / &N)
             ---> &0) sequentially`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:num->real`; `d:num`; `k:num`] POLY_SQUARE_ROOTS_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(X_CHOOSE_TAC `v:num->num` o SPEC `d:num` o
    MATCH_MP POLY_VALUE_NUM) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM th]) THEN
  REWRITE_TAC[REAL_OF_NUM_EQ; RIGHT_EXISTS_AND_THM; UNWIND_THM2] THEN
  DISCH_TAC THEN
  X_CHOOSE_TAC `K:num` (SPEC `sum(0..d) (\i. abs(a i))` REAL_ARCH_SIMPLE) THEN
  MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN
  EXISTS_TAC
   `\N. &(d + k EXP 2) *
        (&(CARD {p | prime p /\ p <= (K + 1) * N}) / &N + inv(&N))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `N:num` THEN
    REWRITE_TAC[real_div; REAL_ABS_MUL; REAL_ABS_INV; REAL_ABS_NUM;
                REAL_ARITH `b * (p * i + i) = (b * (p + &1)) * i`] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_LE_INV_EQ; REAL_POS] THEN
    REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_MUL; REAL_OF_NUM_LE] THEN
    MATCH_MP_TAC SQUAREFREE_VALUES_LARGE_PRIMES_COUNT THEN CONJ_TAC THENL
     [X_GEN_TAC `q:num` THEN DISCH_TAC THEN
      ASM_CASES_TAC `q divides k` THENL
       [TRANS_TAC LE_TRANS `CARD {r:num | r < q EXP 2}` THEN CONJ_TAC THENL
         [MATCH_MP_TAC CARD_SUBSET THEN REWRITE_TAC[FINITE_NUMSEG_LT] THEN
          SET_TAC[];
          REWRITE_TAC[CARD_NUMSEG_LT] THEN
          MATCH_MP_TAC(ARITH_RULE `(y:num) <= z ==> y <= d + z`) THEN
          MATCH_MP_TAC EXP_MONO_LE_IMP THEN ASM_MESON_TAC[DIVIDES_LE]];
        MATCH_MP_TAC(ARITH_RULE `(x:num) <= d ==> x <= d + z`) THEN
        ASM_SIMP_TAC[]];
      MAP_EVERY X_GEN_TAC [`n:num`; `q:num`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `q EXP 2 <= ((K + 1) * n) EXP 2` MP_TAC THENL
       [ALL_TAC; REWRITE_TAC[EXP_MONO_LE; ARITH_EQ]] THEN
      TRANS_TAC LE_TRANS `(v:num->num) n` THEN CONJ_TAC THENL
       [ASM_MESON_TAC[DIVIDES_LE]; ALL_TAC] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_POW;
                  GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_ADD] THEN
      ASM_REWRITE_TAC[REAL_POW_MUL] THEN
      TRANS_TAC REAL_LE_TRANS `sum(0..d) (\i. abs(a i)) * &n pow d` THEN
      ASM_SIMP_TAC[POLY_VALUE_BOUND; REAL_OF_NUM_LE] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_SIMP_TAC[REAL_POW_LE; REAL_POS; REAL_POW_MONO; REAL_OF_NUM_LE;
                   SUM_POS_LE_NUMSEG; REAL_ABS_POS] THEN
      MP_TAC(SPEC `&K` REAL_LE_POW_2) THEN MP_TAC(SPEC `K:num` REAL_POS) THEN
      ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC REALLIM_NULL_LMUL THEN MATCH_MP_TAC REALLIM_NULL_ADD THEN
    SIMP_TAC[SQUAREFREE_VALUES_PRIMES_THIN; REALLIM_1_OVER_N; ADD_EQ_0;
             ARITH_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* The squarefree values of a polynomial of degree at most 2 without         *)
(* multiple root: the number k of SQUAREFREE_VALUES_QUADRATIC_BEZOUT, the    *)
(* limit c and the first density of SQUAREFREE_VALUES_SIEVE, the density 0   *)
(* of SQUAREFREE_VALUES_QUADRATIC_LARGE_PRIMES, and                          *)
(* SQUAREFREE_VALUES_DENSITY.                                                *)
(* ------------------------------------------------------------------------- *)

let SQUAREFREE_VALUES_QUADRATIC = prove
 (`!a d. d <= 2 /\ (!i. integer(a i)) /\
        ~(?z. vsum(0..d) (\i. Cx(a i) * z pow i) = Cx(&0) /\
              vsum(1..d) (\i. Cx(&i * a i) * z pow (i - 1)) = Cx(&0))
        ==> ?c. ((\z. product {p | prime p /\ p <= z}
                        (\p. &1 -
                             &(CARD {r | r < p EXP 2 /\
                                         ?m. &m = abs(sum(0..d)
                                                       (\i. a i * &r pow i)) /\
                                             p EXP 2 divides m}) /
                             &p pow 2))
                 ---> c) sequentially /\
                ((\N. &(CARD {n | n IN 1..N /\
                                 ?m. &m = abs(sum(0..d)
                                               (\i. a i * &n pow i)) /\
                                     squarefree m}) / &N)
                 ---> c) sequentially /\
                (&0 < c <=>
                 !p. prime p
                     ==> ?n m. &m = abs(sum(0..d) (\i. a i * &n pow i)) /\
                               ~(p EXP 2 divides m))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:num->real`; `d:num`]
    SQUAREFREE_VALUES_QUADRATIC_BEZOUT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`a:num->real`; `d:num`; `k:num`] SQUAREFREE_VALUES_SIEVE) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:real` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SQUAREFREE_VALUES_DENSITY THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SQUAREFREE_VALUES_QUADRATIC_LARGE_PRIMES THEN
  EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[]);;

prioritize_real();;
prioritize_num();;
