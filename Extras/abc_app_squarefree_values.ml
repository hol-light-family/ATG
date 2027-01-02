(* ========================================================================= *)
(* Squarefree values of polynomials, from the abc conjecture (a theorem of   *)
(* A. Granville): for a polynomial f with integer coefficients and without   *)
(* multiple root, the proportion of the n <= N for which f(n) is squarefree  *)
(* tends to the product over the primes p of 1 - w(p) / p^2, where w(p) is   *)
(* the number of the residues r modulo p^2 with p^2 | f(r); and f(n) is      *)
(* squarefree for infinitely many n unless the square of a prime divides     *)
(* all the values.                                                           *)
(*                                                                           *)
(*   ABC_APP_SQUAREFREE_VALUES                                               *)
(*     |- !a d. (!i. integer(a i)) /\                                        *)
(*              ~(?z. vsum(0..d) (\i. Cx(a i) * z pow i) = Cx(&0) /\         *)
(*                    vsum(1..d) (\i. Cx(&i * a i) * z pow (i - 1)) =        *)
(*                    Cx(&0))                                                *)
(*              ==> ?c. ((\z. product {p | prime p /\ p <= z}                *)
(*                              (\p. &1 -                                    *)
(*                                   &(CARD {r | r < p EXP 2 /\              *)
(*                                              ?m. &m =                     *)
(*                                                  abs(sum(0..d)            *)
(*                                                       (\i. a i *          *)
(*                                                            &r pow i)) /\  *)
(*                                                  p EXP 2 divides m}) /    *)
(*                                   &p pow 2))                              *)
(*                       ---> c) sequentially /\                             *)
(*                      ((\N. &(CARD {n | n IN 1..N /\                       *)
(*                                       ?m. &m =                            *)
(*                                           abs(sum(0..d)                   *)
(*                                                (\i. a i * &n pow i)) /\   *)
(*                                           squarefree m}) / &N)            *)
(*                       ---> c) sequentially /\                             *)
(*                      (&0 < c <=>                                          *)
(*                       !p. prime p                                         *)
(*                           ==> ?n m. &m =                                  *)
(*                                     abs(sum(0..d)                         *)
(*                                          (\i. a i * &n pow i)) /\         *)
(*                                     ~(p EXP 2 divides m))                 *)
(*                                                                           *)
(*   ABC_APP_SQUAREFREE_VALUES_INFINITE                                      *)
(*     |- !a d. (!i. integer(a i)) /\                                        *)
(*              ~(?z. vsum(0..d) (\i. Cx(a i) * z pow i) = Cx(&0) /\         *)
(*                    vsum(1..d) (\i. Cx(&i * a i) * z pow (i - 1)) =        *)
(*                    Cx(&0)) /\                                             *)
(*              (!p. prime p                                                 *)
(*                   ==> ?n m. &m = abs(sum(0..d) (\i. a i * &n pow i)) /\   *)
(*                             ~(p EXP 2 divides m))                         *)
(*              ==> INFINITE {n | ?m. &m = abs(sum(0..d)                     *)
(*                                           (\i. a i * &n pow i)) /\        *)
(*                                   squarefree m}                           *)
(*                                                                           *)
(* In the usual notation: let f(x) = a_0 + a_1 x + ... + a_d x^d be a        *)
(* polynomial with integer coefficients (d bounds its degree: a_d may be     *)
(* 0, and a constant other than 0 is admitted), and let                      *)
(* f'(z) = a_1 + 2 a_2 z + ... + d a_d z^(d - 1) be its derivative. The      *)
(* hypothesis says that f has no multiple root: no complex number z has      *)
(* f(z) = f'(z) = 0 (so f is not the zero polynomial). For a natural         *)
(* number n the number abs(f(n)) is a natural number m; "f(n) is             *)
(* squarefree" means that m is squarefree (squarefree of                     *)
(* Library/pocklington.ml: no square other than 1 divides m), and "p^2       *)
(* divides f(n)" that p^2 divides m. So the sign of f(n) does not matter,    *)
(* and a zero of f is not a squarefree value. For a prime p let w(p) be      *)
(* the number of the r < p^2 for which p^2 divides f(r). The first           *)
(* theorem: the products of the 1 - w(p) / p^2 over the primes p <= z        *)
(* have a limit c as z grows (the infinite product over the primes is        *)
(* written as this limit, as the Euler products of HOL Light are); the       *)
(* number of the n in 1..N for which f(n) is squarefree, divided by N,       *)
(* tends to c as N grows; and c > 0 if and only if no square of a prime      *)
(* divides all the values f(n), n = 0, 1, 2, ... The second theorem: if      *)
(* no square of a prime divides all the values, then f(n) is squarefree      *)
(* for infinitely many natural numbers n. Nothing else is asked of f: it     *)
(* need not be irreducible or primitive. If p^2 divides all the values,      *)
(* then w(p) = p^2, c = 0, and no value is squarefree.                       *)
(*                                                                           *)
(* Two steps of the proof are stated for themselves. The first,              *)
(* SQUAREFREE_VALUES_SMALL_PRIMES, is the statement of                       *)
(* ABC_APP_SQUAREFREE_VALUES with the set                                    *)
(*                                                                           *)
(*   {n | n IN 1..N /\                                                       *)
(*        !p. prime p /\ p EXP 4 <= n EXP 3                                  *)
(*            ==> ~(?m. &m = abs(sum(0..d) (\i. a i * &n pow i)) /\          *)
(*                      p EXP 2 divides m)}                                  *)
(*                                                                           *)
(* in the place of the set of the n in 1..N with f(n) squarefree; its        *)
(* proof uses no abc conjecture. The second is the step that uses it, and    *)
(* it is for rational coefficients:                                          *)
(*                                                                           *)
(*   ABC_APP_SQUAREFREE_LARGE_SQUARES                                        *)
(*     |- !a d. (!i. rational(a i)) /\                                       *)
(*              ~(?z. vsum(0..d) (\i. Cx(a i) * z pow i) = Cx(&0) /\         *)
(*                    vsum(1..d) (\i. Cx(&i * a i) * z pow (i - 1)) =        *)
(*                    Cx(&0))                                                *)
(*              ==> ((\N. &(CARD {n | n IN 1..N /\                           *)
(*                                   ?q m. n EXP 3 < q EXP 4 /\              *)
(*                                         &m = abs(sum(0..d)                *)
(*                                                   (\i. a i *              *)
(*                                                        &n pow i)) /\      *)
(*                                         q EXP 2 divides m}) / &N)         *)
(*                   ---> &0) sequentially                                   *)
(*                                                                           *)
(* In words: the proportion of the n <= N for which f(n) is divisible by     *)
(* no p^2 with a prime p <= n^(3/4) tends to c; and the n for which f(n)     *)
(* is divisible by q^2 for some natural number q > n^(3/4) have the          *)
(* density 0 (the zeros of f are among them, and q need not be a prime).     *)
(*                                                                           *)
(* The two theorems and ABC_APP_SQUAREFREE_LARGE_SQUARES are consequences of *)
(* the abc conjecture, which is a theorem of this repository; they are       *)
(* stated without hypothesis. The abc conjecture is used through             *)
(* ABC_APP_LANGEVIN, in the proof of ABC_APP_SQUAREFREE_PAIR_BOUND, and      *)
(* nowhere else. No rate is proved for the convergence: the constant of      *)
(* ABC_APP_LANGEVIN is ineffective, and it is used for a family of           *)
(* polynomials that grows as the error shrinks.                              *)
(*                                                                           *)
(* The theorem is due to A. Granville, "ABC allows us to count               *)
(* squarefrees", International Mathematics Research Notices 1998, no. 19,    *)
(* 991-1009. In that paper it is stated for f(n) / B' with a fixed divisor   *)
(* B'; the statement here is for f(n) itself, with the limit 0 when the      *)
(* square of a prime divides all the values. The details of the proof        *)
(* below (the pairs f(x) f(x + j M), the cut at n^(3/4), Bezout's identity   *)
(* in the place of the discriminant) are those of this file and are not      *)
(* said to be his. For the degrees up to 3 the theorem is known without      *)
(* the abc conjecture: T. Estermann, "Einige Saetze ueber quadratfreie       *)
(* Zahlen", Mathematische Annalen 105 (1931), 653-662 (on the numbers        *)
(* n^2 + h); G. Ricci, "Ricerche aritmetiche sui polinomi", Rendiconti del   *)
(* Circolo Matematico di Palermo 57 (1933), 433-475; P. Erdos,               *)
(* "Arithmetical properties of polynomials", Journal of the London           *)
(* Mathematical Society 28 (1953), 416-425; C. Hooley, "On the power free    *)
(* values of polynomials", Mathematika 14 (1967), 21-26. Of this, the        *)
(* theorem for the degrees up to 2 is proved without the abc conjecture in   *)
(* Extras/squarefree_values_sieve.ml (SQUAREFREE_VALUES_QUADRATIC), and      *)
(* nothing else. For the bound of Langevin see the sources at the head of    *)
(* ABC/abc_app_langevin.ml.                                                  *)
(*                                                                           *)
(* Remarks. What this paragraph says is not proved in this file. For         *)
(* f(x) = x the theorem is the density 6 / pi^2 of the squarefree numbers    *)
(* (SQUAREFREE_DENSITY of Extras/kfree_numbers.ml, which needs no            *)
(* conjecture): w(p) = 1 for every prime p. For f(x) = x^2 + 1 one has       *)
(* w(2) = 0, w(p) = 2 for the primes p = 1 modulo 4 and w(p) = 0 for the     *)
(* primes p = 3 modulo 4; the product is 0.89484..., and 894856 of the       *)
(* n <= 10^6 have n^2 + 1 squarefree. For f(x) = x (x + 1) (x + 2) (x + 3)   *)
(* the number 4 divides all the values, and c = 0. For a constant k other    *)
(* than 0 the limit c is 1 if k is squarefree and 0 if not. The set of       *)
(* ABC_APP_SQUAREFREE_LARGE_SQUARES is not finite in general: for x^2 + 1    *)
(* it contains every n with n^2 + 1 = 2 q^2 (7, 41, 239, ...: an equation    *)
(* of Pell's kind with infinitely many solutions), and also 38, as           *)
(* 38^2 + 1 = 5 17^2.                                                        *)
(*                                                                           *)
(* The route. Write rad(m) for the radical of m, the product of the primes   *)
(* that divide m (abc_radical).                                              *)
(* - Bezout's identity. As f has no multiple root, u f + v f' = 1 with       *)
(*   polynomial functions u and v of rational coefficients                   *)
(*   (ABC_APP_SQUAREFREE_BEZOUT_RATPOLY): a polynomial function with         *)
(*   rational coefficients that vanishes at the roots of f and is not zero   *)
(*   has at least the degree of f (ABC_APP_LANGEVIN_SQUAREFREE of            *)
(*   ABC/abc_app_langevin.ml), f' has no zero at a root of f, and            *)
(*   ABC_APP_POWERFUL_BEZOUT of Extras/abc_app_powerful_values.ml gives u    *)
(*   and v. With common denominators of their coefficients there is a        *)
(*   natural number k, not 0, such that for every integer x some integers    *)
(*   u and v have u f(x) + v f'(x) = k (ABC_APP_SQUAREFREE_BEZOUT). The      *)
(*   number k stands where the discriminant of f would.                      *)
(* - The primes up to n^(3/4), without the abc conjecture. For a polynomial  *)
(*   with integer coefficients and such a number k the sieve by the          *)
(*   squares of the primes (SQUAREFREE_VALUES_SIEVE of                       *)
(*   Extras/squarefree_values_sieve.ml) gives the limit c of the products,   *)
(*   the proportion c of the n for which no p^2 with a prime p and           *)
(*   p^4 <= n^3 divides f(n), and the criterion for c > 0. This is           *)
(*   SQUAREFREE_VALUES_SMALL_PRIMES.                                         *)
(* - The polynomial of a pair. Let s be a rational number such that f(z)     *)
(*   and f(z + s) have no common root. Then g(z) = f(z) f(z + s) has no      *)
(*   multiple root, and for some integer K >= 1 the polynomial K g has       *)
(*   integer coefficients b_0, ..., b_k with b_k not 0                       *)
(*   (ABC_APP_SQUAREFREE_PAIR_POLY, with ABC_APP_SQUAREFREE_INTEGER_POLY).   *)
(* - Two large squares at the distance s. Let n and n + s, for a natural     *)
(*   number s as before, not be zeros of f, and let q1^2 divide f(n) and     *)
(*   q2^2 divide f(n + s), where q1^4 > n^3 and q2^4 > n^3. The natural      *)
(*   number m = K abs(f(n)) abs(f(n + s)) is the value of K g at n, so       *)
(*   m <= A n^k with A the sum of the abs(b_i)                               *)
(*   (ABC_APP_LANGEVIN_FORM_UPPER of ABC/abc_app_langevin.ml); (q1 q2)^2     *)
(*   divides m, so rad(m) q1 q2 <= m (ABC_APP_SQUAREFREE_RADICAL); and the   *)
(*   bound of Langevin for the radical of the values of a polynomial         *)
(*   without multiple root (ABC_APP_LANGEVIN of                              *)
(*   Extras/abc_app_restored_belyi.ml, the consequence of the abc            *)
(*   conjecture; here with e = 1/4) gives C > 0, which depends on f and s    *)
(*   only, with C n^(k - 5/4) <= rad(m) if k >= 2; if k <= 1 this holds      *)
(*   with C = 1. In fourth powers, as (q1 q2)^4 > n^6,                       *)
(*     C^4 n^(4 k + 1) < (C n^(k - 5/4) q1 q2)^4 <= A^4 n^(4 k),             *)
(*   so n < (A / C)^4 (ABC_APP_SQUAREFREE_REAL). Hence there is n1 beyond    *)
(*   which n and n + s are not both as above                                 *)
(*   (ABC_APP_SQUAREFREE_PAIR_BOUND).                                        *)
(* - The squares above n^(3/4). The roots of f are finitely many. For a      *)
(*   natural number M above twice their absolute values no natural number    *)
(*   n >= M is a zero of f, and no two roots of f differ by j M with         *)
(*   j = 1, 2, ... (ABC_APP_SQUAREFREE_ROOTS_APART), so that the last step   *)
(*   applies to every s = j M. Let L be the set of the n for which q^2       *)
(*   divides f(n) for some q with q^4 > n^3. Given J, there is n1 (at        *)
(*   least M and the bounds of the last step for s = M, 2 M, ..., J M)       *)
(*   beyond which L has no two elements n and n + j M with 1 <= j <= J; so   *)
(*   L has at most n1 + M (N / (J M) + 1) elements up to N (THIN_SET_COUNT   *)
(*   of Extras/prime_square_sieve.ml), and this is at most e N if            *)
(*   J >= 2 / e and N is large: ABC_APP_SQUAREFREE_LARGE_SQUARES. The        *)
(*   constants of Langevin for the J polynomials need not be uniform: J is   *)
(*   fixed before N grows. This is why no rate comes out.                    *)
(* - The theorems. The number abs(f(n)) is squarefree if and only if no      *)
(*   p^2 with a prime p and p^4 <= n^3 divides it and no q^2 with a prime    *)
(*   q and q^4 > n^3 does. So the n <= N with f(n) squarefree are those of   *)
(*   SQUAREFREE_VALUES_SMALL_PRIMES without some elements of L, and the two  *)
(*   proportions have the same limit (SQUAREFREE_VALUES_DENSITY of           *)
(*   Extras/squarefree_values_sieve.ml): ABC_APP_SQUAREFREE_VALUES. If       *)
(*   c > 0, the set of the n with f(n) squarefree is not finite, as a        *)
(*   finite set of K elements has a proportion of at most K / N              *)
(*   (ABC_APP_SQUAREFREE_VALUES_INFINITE).                                   *)
(*                                                                           *)
(* Lemmas (the abc conjecture is used in ABC_APP_SQUAREFREE_PAIR_BOUND and,  *)
(* through it, in ABC_APP_SQUAREFREE_LARGE_SQUARES and the two theorems):    *)
(*   ABC_APP_SQUAREFREE_NONZERO         a function without a common zero     *)
(*                                      of itself and its derivative is      *)
(*                                      not the zero function                *)
(*   ABC_APP_SQUAREFREE_BEZOUT_RATPOLY  u f + v f' = 1 with u and v of       *)
(*                                      rational coefficients, for f         *)
(*                                      without multiple root                *)
(*   ABC_APP_SQUAREFREE_BEZOUT          u f(x) + v f'(x) = k with integers   *)
(*                                      u and v, at every integer x          *)
(*   ABC_APP_SQUAREFREE_ROOTS_APART     a number M beyond which f has no     *)
(*                                      zero and such that no two roots      *)
(*                                      differ by a multiple of M            *)
(*   ABC_APP_SQUAREFREE_INTEGER_POLY    a polynomial function with           *)
(*                                      rational coefficients and without    *)
(*                                      multiple root, times an integer      *)
(*                                      K >= 1: integer coefficients and     *)
(*                                      an exact degree                      *)
(*   ABC_APP_SQUAREFREE_PAIR_POLY       the polynomial K f(z) f(z + s)       *)
(*   ABC_APP_SQUAREFREE_RADICAL         rad(m) q <= m if q^2 divides m       *)
(*   ABC_APP_SQUAREFREE_REAL            from C n^(k - 5/4) <= R and          *)
(*                                      R q1 q2 <= A n^k to n < (A / C)^4    *)
(*   ABC_APP_SQUAREFREE_PAIR_BOUND      beyond a bound, f(n) and f(n + s)    *)
(*                                      do not both have a square factor     *)
(*                                      q^2 with q^4 > n^3                   *)
(*                                                                           *)
(* Needs: ABC/abc_basic.ml (abc_radical, ABC_RADICAL_POS),                   *)
(* ABC/abc_app_belyi_lib.ml (abc_app_ratpoly with ABC_APP_RATPOLY_POLY,      *)
(* _CONST, _ID, _ADD, _MUL, _COMPOSE, _DEGREE, _HOLOMORPHIC and              *)
(* _DERIVATIVE_COMPOSE, ABC_APP_POLY_DERIVATIVE, ABC_APP_POLY_CX,            *)
(* ABC_APP_POLY_CLEAR_DENOMINATORS), ABC/abc_app_langevin.ml                 *)
(* (ABC_APP_LANGEVIN_FORM_UPPER, ABC_APP_LANGEVIN_SQUAREFREE),               *)
(* Extras/abc_app_restored.ml (ABC_APP_RADICAL_EQ, ABC_APP_RADICAL_LE),      *)
(* Extras/abc_app_restored_belyi.ml (ABC_APP_LANGEVIN,                       *)
(* ABC_APP_RATPOLY_COMPLEX_DERIVATIVE), Extras/abc_app_powerful_values.ml    *)
(* (ABC_APP_POWERFUL_BEZOUT); and Extras/prime_square_sieve.ml               *)
(* (THIN_SET_COUNT) and Extras/squarefree_values_sieve.ml                    *)
(* (SQUAREFREE_VALUES_SIEVE, SQUAREFREE_VALUES_DENSITY), which read no file  *)
(* of the proof of the abc conjecture and are named after the files that     *)
(* do. Of HOL Light: Library/floor.ml (rational, INTEGER_CLOSED,             *)
(* INTEGER_POS, INTEGER_SUM, RATIONAL_INTEGER, RATIONAL_NUM),                *)
(* Library/prime.ml (PRIME_DIVPROD_EQ, PRIME_DIVEXP_EQ),                     *)
(* Library/pocklington.ml (squarefree), Multivariate/transcendentals.ml      *)
(* (rpow, RPOW_ADD, RPOW_MONO_LE, RPOW_POS_LT, RPOW_POW, RPOW_RPOW) and      *)
(* Multivariate/realanalysis.ml (the limits of real sequences:               *)
(* REALLIM_SEQUENTIALLY, REALLIM_NULL_COMPARISON, REALLIM_NULL_LMUL,         *)
(* REALLIM_1_OVER_N, REALLIM_UNIQUE), with the files below them:             *)
(* Multivariate/canal.ml (COMPLEX_DERIVATIVE_CONST, COMPLEX_DERIVATIVE_MUL,  *)
(* COMPLEX_DERIVATIVE_LMUL, HAS_COMPLEX_DERIVATIVE_DERIVATIVE,               *)
(* HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT, COMPLEX_DIFF_TAC),                  *)
(* Multivariate/complex_algebra.ml (Cx, CX_INJ, COMPLEX_ENTIRE,              *)
(* COMPLEX_NORM_CX, COMPLEX_POLYFUN_EQ_0, COMPLEX_POLYFUN_FINITE_ROOTS,      *)
(* VSUM_CX, VSUM_COMPLEX_LMUL, COMPLEX_RING), Multivariate/topology.ml       *)
(* (BOUNDED_POS, FINITE_IMP_BOUNDED, OPEN_UNIV), Multivariate/metric.ml      *)
(* (sequentially, ALWAYS_EVENTUALLY, TRIVIAL_LIMIT_SEQUENTIALLY) and         *)
(* Multivariate/vectors.ml (vsum, VSUM_EQ_NUMSEG, NORM_ARITH); and of the    *)
(* core the natural and the real numbers (CARD_SUBSET, FINITE_RESTRICT,      *)
(* DIV_MUL_LE, EXP_MONO_LE, REAL_ARCH_SIMPLE, REAL_POW_LE2, NUMBER_RULE,     *)
(* REAL_RING, ASM_SMT_TAC).                                                  *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_basic.ml";;
type_invention_error := false;;
needs "ABC/abc_app_belyi_lib.ml";;
type_invention_error := false;;
needs "ABC/abc_app_langevin.ml";;
type_invention_error := false;;
needs "Extras/abc_app_restored.ml";;
type_invention_error := false;;
needs "Extras/abc_app_restored_belyi.ml";;
type_invention_error := false;;
needs "Extras/abc_app_powerful_values.ml";;
type_invention_error := false;;
needs "Extras/prime_square_sieve.ml";;
type_invention_error := false;;
needs "Extras/squarefree_values_sieve.ml";;
type_invention_error := false;;
needs "Library/floor.ml";;
type_invention_error := false;;
needs "Library/prime.ml";;
type_invention_error := false;;
needs "Library/pocklington.ml";;
type_invention_error := false;;
needs "Multivariate/transcendentals.ml";;
type_invention_error := false;;
needs "Multivariate/realanalysis.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A function that has no common zero with its derivative is not the zero    *)
(* function: the derivative of the zero function is zero.                    *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_SQUAREFREE_NONZERO = prove
 (`!f. ~(?z. f z = Cx(&0) /\ complex_derivative f z = Cx(&0))
       ==> ~(!z. f z = Cx(&0))`,
  GEN_TAC THEN REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_TAC THEN
  EXISTS_TAC `Cx(&0)` THEN
  SUBGOAL_THEN `f = \z:complex. Cx(&0)` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM]; REWRITE_TAC[COMPLEX_DERIVATIVE_CONST]]);;

(* ------------------------------------------------------------------------- *)
(* Bezout's identity for f and f'. Let f have rational coefficients and no   *)
(* multiple root. Then u f + v f' = 1 with polynomial functions u and v of   *)
(* rational coefficients. Write f in its exact degree N. A polynomial        *)
(* function h with rational coefficients that vanishes at the roots of f and *)
(* is not zero has a degree of at least N (ABC_APP_LANGEVIN_SQUAREFREE: f    *)
(* divides h). So f is of least degree among these functions, f' has no zero *)
(* at a root of f, and ABC_APP_POWERFUL_BEZOUT gives u and v.                *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_SQUAREFREE_BEZOUT_RATPOLY = prove
 (`!(a:num->real) d.
        (!i. rational(a i)) /\
        ~(?z. vsum(0..d) (\i. Cx(a i) * z pow i) = Cx(&0) /\
              vsum(1..d) (\i. Cx(&i * a i) * z pow (i - 1)) = Cx(&0))
        ==> ?u v l. abc_app_ratpoly l u /\ abc_app_ratpoly l v /\
                    !z. u z * vsum(0..d) (\i. Cx(a i) * z pow i) +
                        v z * vsum(1..d) (\i. Cx(&i * a i) * z pow (i - 1)) =
                        Cx(&1)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM ABC_APP_POLY_DERIVATIVE] THEN
  ABBREV_TAC `f = \z. vsum(0..d) (\i. Cx((a:num->real) i) * z pow i)` THEN
  SUBGOAL_THEN `!z. vsum(0..d) (\i. Cx((a:num->real) i) * z pow i) = f z`
   (fun th -> REWRITE_TAC[th]) THENL
   [EXPAND_TAC "f" THEN REWRITE_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `abc_app_ratpoly d f` ASSUME_TAC THENL
   [EXPAND_TAC "f" THEN ASM_SIMP_TAC[ABC_APP_RATPOLY_POLY]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ABC_APP_SQUAREFREE_NONZERO) THEN
  MP_TAC(SPECL [`d:num`; `f:complex->complex`] ABC_APP_RATPOLY_DEGREE) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`N:num`; `c:num->real`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o GSYM)))) THEN
  MP_TAC(ISPECL [`{z | (f:complex->complex) z = Cx(&0)}`; `N:num`;
                 `f:complex->complex`] ABC_APP_POWERFUL_BEZOUT) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[abc_app_ratpoly] THEN EXISTS_TAC `c:num->real` THEN
      ASM_REWRITE_TAC[];
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`n:num`; `h:complex->complex`] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`n:num`; `h:complex->complex`] ABC_APP_RATPOLY_DEGREE) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`n':num`; `e:num->real`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o GSYM)))) THEN
    MP_TAC(SPECL [`e:num->real`; `n':num`; `c:num->real`; `N:num`;
                  `n' - N:num`] ABC_APP_LANGEVIN_SQUAREFREE) THEN
    ASM_REWRITE_TAC[GSYM ABC_APP_POLY_DERIVATIVE; ETA_AX; LE_REFL] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`d - 1`; `complex_derivative (f:complex->complex)`]) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[ABC_APP_RATPOLY_COMPLEX_DERIVATIVE]; REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Bezout's identity at the integers: there is a natural number k, not 0,    *)
(* such that for every integer x there are integers u and v with             *)
(* u f(x) + v f'(x) = k. With a common denominator D of the coefficients of  *)
(* the u of the last lemma and a common denominator E of those of the v,     *)
(* the integers are E (D u(x)) and D (E v(x)), and k = D E.                  *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_SQUAREFREE_BEZOUT = prove
 (`!(a:num->real) d.
        (!i. rational(a i)) /\
        ~(?z. vsum(0..d) (\i. Cx(a i) * z pow i) = Cx(&0) /\
              vsum(1..d) (\i. Cx(&i * a i) * z pow (i - 1)) = Cx(&0))
        ==> ?k. ~(k = 0) /\
                !x. integer x
                    ==> ?u v. integer u /\ integer v /\
                              u * sum(0..d) (\i. a i * x pow i) +
                              v * sum(1..d) (\i. &i * a i * x pow (i - 1)) =
                              &k`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP ABC_APP_SQUAREFREE_BEZOUT_RATPOLY) THEN
  REWRITE_TAC[abc_app_ratpoly; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`U:complex->complex`; `V:complex->complex`; `l:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `b:num->real` STRIP_ASSUME_TAC)
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `c:num->real` STRIP_ASSUME_TAC)
     MP_TAC)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "id") THEN
  MP_TAC(SPECL [`c:num->real`; `l:num`] ABC_APP_POLY_CLEAR_DENOMINATORS) THEN
  MP_TAC(SPECL [`b:num->real`; `l:num`] ABC_APP_POLY_CLEAR_DENOMINATORS) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `D:real` THEN STRIP_TAC THEN X_GEN_TAC `E:real` THEN STRIP_TAC THEN
  MP_TAC(SPEC `D * E:real` INTEGER_POS) THEN
  ASM_SIMP_TAC[INTEGER_CLOSED; REAL_LE_MUL;
               REAL_ARITH `&1 <= x ==> &0 <= x`] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  CONJ_TAC THENL [ASM_SMT_TAC[REAL_ENTIRE]; ALL_TAC] THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`sum(0..l) (\i. (E * D * b i) * x pow i)`;
    `sum(0..l) (\i. (D * E * c i) * x pow i)`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC INTEGER_SUM THEN ASM_SIMP_TAC[IN_NUMSEG; INTEGER_CLOSED];
    MATCH_MP_TAC INTEGER_SUM THEN ASM_SIMP_TAC[IN_NUMSEG; INTEGER_CLOSED];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REMOVE_THEN "id" (MP_TAC o SPEC `Cx x`) THEN
  REWRITE_TAC[GSYM CX_POW; GSYM CX_MUL; VSUM_CX; GSYM CX_ADD; CX_INJ] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC; SUM_LMUL] THEN CONV_TAC REAL_RING);;

(* ------------------------------------------------------------------------- *)
(* The primes up to n^(3/4), without the abc conjecture: the proportion of   *)
(* the n <= N for which no p^2 with a prime p and p^4 <= n^3 divides f(n)    *)
(* tends to the product over the primes of the 1 - w(p) / p^2, where w(p) is *)
(* the number of the r < p^2 with p^2 | f(r), and the product is positive if *)
(* and only if no square of a prime divides all the values. This is the      *)
(* sieve of Extras/squarefree_values_sieve.ml with Bezout's identity.        *)
(* ------------------------------------------------------------------------- *)

let SQUAREFREE_VALUES_SMALL_PRIMES = prove
 (`!a d. (!i. integer(a i)) /\
         ~(?z. vsum(0..d) (\i. Cx(a i) * z pow i) = Cx(&0) /\
               vsum(1..d) (\i. Cx(&i * a i) * z pow (i - 1)) = Cx(&0))
         ==> ?c. ((\z. product {p | prime p /\ p <= z}
                         (\p. &1 - &(CARD {r | r < p EXP 2 /\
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
  MP_TAC(SPECL [`a:num->real`; `d:num`] ABC_APP_SQUAREFREE_BEZOUT) THEN
  ASM_SIMP_TAC[RATIONAL_INTEGER] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC SQUAREFREE_VALUES_SIEVE THEN EXISTS_TAC `k:num` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The roots kept apart. A polynomial that is not zero has finitely many     *)
(* complex roots, all of absolute value at most b, say. For a natural number *)
(* M > 2 b no natural number n >= M is a root, and no two roots differ by    *)
(* j M with j = 1, 2, ...                                                    *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_SQUAREFREE_ROOTS_APART = prove
 (`!(a:num->real) d.
        ~(!z. vsum(0..d) (\i. Cx(a i) * z pow i) = Cx(&0))
        ==> ?M. ~(M = 0) /\
                (!n. M <= n ==> ~(sum(0..d) (\i. a i * &n pow i) = &0)) /\
                !j z. ~(j = 0)
                      ==> ~(vsum(0..d) (\i. Cx(a i) * z pow i) = Cx(&0) /\
                            vsum(0..d)
                              (\i. Cx(a i) * (z + Cx(&(j * M))) pow i) =
                            Cx(&0))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `bounded {z | vsum(0..d) (\i. Cx((a:num->real) i) * z pow i) = Cx(&0)}`
  MP_TAC THENL
   [MATCH_MP_TAC FINITE_IMP_BOUNDED THEN
    MP_TAC(ISPECL [`d:num`; `\i. Cx((a:num->real) i)`]
      COMPLEX_POLYFUN_FINITE_ROOTS) THEN
    REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL [`d:num`; `\i. Cx((a:num->real) i)`]
      COMPLEX_POLYFUN_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[BOUNDED_POS; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:real` STRIP_ASSUME_TAC) THEN
  X_CHOOSE_TAC `m:num` (SPEC `&2 * b` REAL_ARCH_SIMPLE) THEN
  EXISTS_TAC `m + 1` THEN REWRITE_TAC[ADD_EQ_0; ARITH_EQ] THEN CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM CX_INJ] THEN
    REWRITE_TAC[GSYM ABC_APP_POLY_CX] THEN
    DISCH_THEN(ANTE_RES_THEN MP_TAC) THEN
    REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM REAL_OF_NUM_LE]) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN ASM_REAL_ARITH_TAC;
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(fun th ->
      MP_TAC(SPEC `z:complex` th) THEN
      MP_TAC(SPEC `z + Cx(&(j * (m + 1)))` th)) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&2 * b < norm(Cx(&(j * (m + 1))))` MP_TAC THENL
     [REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
      TRANS_TAC REAL_LET_TRANS `&m` THEN ASM_REWRITE_TAC[REAL_OF_NUM_LT] THEN
      MATCH_MP_TAC(ARITH_RULE `m + 1 <= x ==> m < x`) THEN
      GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `m + 1 = 1 * (m + 1)`] THEN
      REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC;
      CONV_TAC NORM_ARITH]]);;

(* ------------------------------------------------------------------------- *)
(* Integer coefficients. A polynomial function g with rational coefficients  *)
(* that has no common zero with its derivative is, up to an integer factor   *)
(* K >= 1, a polynomial with integer coefficients b_0, ..., b_N, b_N not 0,  *)
(* and this polynomial has no multiple root: write g in its exact degree N   *)
(* (ABC_APP_RATPOLY_DEGREE) and let K be a common denominator of its         *)
(* coefficients (ABC_APP_POLY_CLEAR_DENOMINATORS).                           *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_SQUAREFREE_INTEGER_POLY = prove
 (`!n (g:complex->complex).
        abc_app_ratpoly n g /\
        ~(?z. g z = Cx(&0) /\ complex_derivative g z = Cx(&0))
        ==> ?(b:num->real) N K.
                (!i. integer(b i)) /\ ~(b N = &0) /\ integer K /\ &1 <= K /\
                (!z. vsum(0..N) (\i. Cx(b i) * z pow i) = Cx K * g z) /\
                ~(?z. vsum(0..N) (\i. Cx(b i) * z pow i) = Cx(&0) /\
                      vsum(1..N) (\i. Cx(&i * b i) * z pow (i - 1)) = Cx(&0))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ABC_APP_SQUAREFREE_NONZERO) THEN
  MP_TAC(SPECL [`n:num`; `g:complex->complex`] ABC_APP_RATPOLY_DEGREE) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`N:num`; `c:num->real`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "g" o GSYM)))) THEN
  MP_TAC(SPECL [`c:num->real`; `N:num`] ABC_APP_POLY_CLEAR_DENOMINATORS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `K:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(K = &0)` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. vsum(0..N) (\i. Cx(if i <= N then K * c i else &0) * z pow i) =
        Cx K * (g:complex->complex) z`
  (LABEL_TAC "b") THENL
   [GEN_TAC THEN USE_THEN "g" (fun th -> REWRITE_TAC[GSYM th]) THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
    MATCH_MP_TAC VSUM_EQ_NUMSEG THEN SIMP_TAC[CX_MUL; COMPLEX_MUL_ASSOC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z. (g:complex->complex) complex_differentiable at z`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[ABC_APP_RATPOLY_HOLOMORPHIC; OPEN_UNIV; IN_UNIV;
                  HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`\i. if i <= N then K * (c:num->real) i else &0`; `N:num`; `K:real`] THEN
  REWRITE_TAC[GSYM ABC_APP_POLY_DERIVATIVE] THEN
  USE_THEN "b" (fun th -> REWRITE_TAC[th]) THEN
  ASM_SIMP_TAC[COMPLEX_DERIVATIVE_LMUL; COMPLEX_ENTIRE; CX_INJ; LE_REFL;
               REAL_ENTIRE] THEN
  GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[INTEGER_CLOSED]);;

(* ------------------------------------------------------------------------- *)
(* The polynomial of a pair. Let f have rational coefficients and no         *)
(* multiple root, and let s be a rational number such that f(z) and f(z + s) *)
(* have no common root. Then g(z) = f(z) f(z + s) has no multiple root: its  *)
(* derivative is f(z) f'(z + s) + f'(z) f(z + s), and at a root of g exactly *)
(* one of f(z), f(z + s) is 0. By the last lemma there are an integer K >= 1 *)
(* and integers b_0, ..., b_n with b_n not 0 such that K g is the polynomial *)
(* with these coefficients; the degree n is not computed.                    *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_SQUAREFREE_PAIR_POLY = prove
 (`!(a:num->real) d s.
        (!i. rational(a i)) /\ rational s /\
        ~(?z. vsum(0..d) (\i. Cx(a i) * z pow i) = Cx(&0) /\
              vsum(1..d) (\i. Cx(&i * a i) * z pow (i - 1)) = Cx(&0)) /\
        ~(?z. vsum(0..d) (\i. Cx(a i) * z pow i) = Cx(&0) /\
              vsum(0..d) (\i. Cx(a i) * (z + Cx s) pow i) = Cx(&0))
        ==> ?(b:num->real) n K.
                (!i. integer(b i)) /\ ~(b n = &0) /\ integer K /\ &1 <= K /\
                (!z. vsum(0..n) (\i. Cx(b i) * z pow i) =
                     Cx K * vsum(0..d) (\i. Cx(a i) * z pow i) *
                            vsum(0..d) (\i. Cx(a i) * (z + Cx s) pow i)) /\
                ~(?z. vsum(0..n) (\i. Cx(b i) * z pow i) = Cx(&0) /\
                      vsum(1..n) (\i. Cx(&i * b i) * z pow (i - 1)) = Cx(&0))`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV)
   [GSYM ABC_APP_POLY_DERIVATIVE] THEN
  ABBREV_TAC `f = \z. vsum(0..d) (\i. Cx((a:num->real) i) * z pow i)` THEN
  SUBGOAL_THEN `!z. vsum(0..d) (\i. Cx((a:num->real) i) * z pow i) = f z`
   (fun th -> REWRITE_TAC[th]) THENL
   [EXPAND_TAC "f" THEN REWRITE_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `abc_app_ratpoly d f` ASSUME_TAC THENL
   [EXPAND_TAC "f" THEN ASM_SIMP_TAC[ABC_APP_RATPOLY_POLY]; ALL_TAC] THEN
  SUBGOAL_THEN `abc_app_ratpoly 1 (\z. z + Cx s)` ASSUME_TAC THENL
   [MATCH_MP_TAC ABC_APP_RATPOLY_ADD THEN
    ASM_SIMP_TAC[ABC_APP_RATPOLY_ID; ABC_APP_RATPOLY_CONST; LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `abc_app_ratpoly (d * 1) (\z. (f:complex->complex)(z + Cx s))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`d:num`; `1`; `f:complex->complex`; `\z. z + Cx s`]
      ABC_APP_RATPOLY_COMPOSE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`d + d * 1`; `\z. (f:complex->complex) z * f(z + Cx s)`]
    ABC_APP_SQUAREFREE_INTEGER_POLY) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[ABC_APP_RATPOLY_MUL] THEN
  SUBGOAL_THEN
   `!z. complex_derivative (\z. f z * f(z + Cx s)) z =
        f z * complex_derivative f (z + Cx s) +
        complex_derivative f z * f(z + Cx s)`
   (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`d:num`; `1`; `f:complex->complex`; `\z. z + Cx s`;
                   `z:complex`] ABC_APP_RATPOLY_DERIVATIVE_COMPOSE) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `complex_derivative (\z. z + Cx s) z = Cx(&1)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_DERIVATIVE THEN
      COMPLEX_DIFF_TAC THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_MUL_RID] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC COMPLEX_DERIVATIVE_MUL THEN CONJ_TAC THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
    EXISTS_TAC `(:complex)` THEN REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN
    ASM_MESON_TAC[ABC_APP_RATPOLY_HOLOMORPHIC];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_ENTIRE; NOT_EXISTS_THM] THEN X_GEN_TAC `z:complex` THEN
  ASM_CASES_TAC `(f:complex->complex) z = Cx(&0)` THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; COMPLEX_ENTIRE] THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `(f:complex->complex) (z + Cx s) = Cx(&0)` THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_ADD_RID; COMPLEX_ENTIRE] THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The radical of a number with a square factor: if q^2 divides m and m is   *)
(* not 0, then rad(m) q <= m. With m = q^2 t the numbers m and q t have the  *)
(* same prime divisors, so rad(m) = rad(q t) <= q t.                         *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_SQUAREFREE_RADICAL = prove
 (`!m q. q EXP 2 divides m /\ ~(m = 0) ==> abc_radical m * q <= m`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `t:num` SUBST_ALL_TAC o
    REWRITE_RULE[divides]) THEN
  SUBGOAL_THEN `abc_radical(q EXP 2 * t) = abc_radical(q * t)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC ABC_APP_RADICAL_EQ THEN
    SIMP_TAC[PRIME_DIVPROD_EQ; PRIME_DIVEXP_EQ; ARITH_EQ];
    ASM_SMT_TAC[ABC_APP_RADICAL_LE; EXP_2; MULT_AC; MULT_EQ_0;
                LE_MULT_RCANCEL]]);;

(* ------------------------------------------------------------------------- *)
(* The step of real algebra: if c n^(k - 5/4) <= R and R q1 q2 <= A n^k,     *)
(* where c > 0, n > 0 and q1, q2 >= 0 with q1^4 > n^3 and q2^4 > n^3, then   *)
(* n < (A / c)^4. The fourth powers give                                     *)
(*   c^4 n^(4 k - 5) n^6 < (c n^(k - 5/4) q1 q2)^4 <= A^4 n^(4 k),           *)
(* that is, c^4 n^(4 k + 1) < A^4 n^(4 k). There is no hypothesis on k.      *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_SQUAREFREE_REAL = prove
 (`!c A n q1 q2 R (k:num).
        &0 < c /\ &0 < n /\ &0 <= q1 /\ &0 <= q2 /\
        n pow 3 < q1 pow 4 /\ n pow 3 < q2 pow 4 /\
        c * n rpow (&k - &1 - &1 / &4) <= R /\ R * q1 * q2 <= A * n pow k
        ==> n < (A / c) pow 4`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `X = n rpow (&k - &1 - &1 / &4)` THEN
  SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL
   [EXPAND_TAC "X" THEN ASM_SIMP_TAC[RPOW_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `X pow 4 * n pow 3 * n pow 3 = n pow (4 * k) * n`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS `n rpow (&4 * &k + &1)` THEN CONJ_TAC THENL
     [EXPAND_TAC "X" THEN REWRITE_TAC[GSYM RPOW_POW] THEN
      ASM_SIMP_TAC[RPOW_RPOW; REAL_LT_IMP_LE; GSYM RPOW_ADD] THEN
      AP_TERM_TAC THEN REAL_ARITH_TAC;
      GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [GSYM REAL_POW_1] THEN
      REWRITE_TAC[GSYM RPOW_POW] THEN ASM_SIMP_TAC[GSYM RPOW_ADD] THEN
      AP_TERM_TAC THEN REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(c * X * q1 * q2) pow 4 <= (A * n pow k) pow 4` MP_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL
     [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC;
      TRANS_TAC REAL_LE_TRANS `R * q1 * q2` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[REAL_MUL_ASSOC] THEN
      REPEAT(MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_MUL; REAL_POW_POW] THEN DISCH_TAC THEN
  SUBGOAL_THEN `n pow 3 * n pow 3 < q1 pow 4 * q2 pow 4` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL2 THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `c pow 4 * n pow (4 * k) * n < A pow 4 * n pow (k * 4)`
  MP_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
     `a <= b ==> x < a ==> x < b`)) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[REAL_ARITH
     `c4 * X4 * n3 * n3' < c4 * X4 * q1 * q2 <=>
      (c4 * X4) * (n3 * n3') < (c4 * X4) * (q1 * q2)`] THEN
    MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[REAL_POW_LT];
    ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `k * 4 = 4 * k`] THEN
  REWRITE_TAC[REAL_ARITH `c4 * N * n < A4 * N <=> (c4 * n) * N < A4 * N`] THEN
  ASM_SIMP_TAC[REAL_LT_RMUL_EQ; REAL_POW_LT; REAL_POW_DIV;
               REAL_LT_RDIV_EQ] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Two large square factors at the distance s: the place of the abc          *)
(* conjecture. Let f have rational coefficients and no multiple root, and    *)
(* let f(z) and f(z + s) have no common root. Then there is n1 such that     *)
(* for n >= n1 the values f(n) and f(n + s), if they are not 0, are not      *)
(* divisible the one by q1^2 and the other by q2^2 with q1^4 > n^3 and       *)
(* q2^4 > n^3. Let K g, with g(z) = f(z) f(z + s), be the polynomial of      *)
(* ABC_APP_SQUAREFREE_PAIR_POLY, of degree k with the coefficients b_i, and  *)
(* m = K abs(f(n)) abs(f(n + s)) its value at n. Then (q1 q2)^2 divides m,   *)
(* so rad(m) q1 q2 <= m (ABC_APP_SQUAREFREE_RADICAL); m <= A n^k with A the  *)
(* sum of the abs(b_i) (ABC_APP_LANGEVIN_FORM_UPPER); and                    *)
(* c n^(k - 5/4) <= rad(m): for k >= 2 by the bound of Langevin              *)
(* (ABC_APP_LANGEVIN, the consequence of the abc conjecture, with e = 1/4),  *)
(* for k <= 1 with c = 1, as rad(m) >= 1. So n < (A / c)^4 by the last       *)
(* lemma.                                                                    *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_SQUAREFREE_PAIR_BOUND = prove
 (`!(a:num->real) d s.
        (!i. rational(a i)) /\
        ~(?z. vsum(0..d) (\i. Cx(a i) * z pow i) = Cx(&0) /\
              vsum(1..d) (\i. Cx(&i * a i) * z pow (i - 1)) = Cx(&0)) /\
        ~(?z. vsum(0..d) (\i. Cx(a i) * z pow i) = Cx(&0) /\
              vsum(0..d) (\i. Cx(a i) * (z + Cx(&s)) pow i) = Cx(&0))
        ==> ?n1. !n q1 q2 m1 m2.
                   n1 <= n /\ n EXP 3 < q1 EXP 4 /\ n EXP 3 < q2 EXP 4 /\
                   &m1 = abs(sum(0..d) (\i. a i * &n pow i)) /\ ~(m1 = 0) /\
                   q1 EXP 2 divides m1 /\
                   &m2 = abs(sum(0..d) (\i. a i * &(n + s) pow i)) /\
                   ~(m2 = 0) /\ q2 EXP 2 divides m2
                   ==> F`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:num->real`; `d:num`; `&s:real`]
    ABC_APP_SQUAREFREE_PAIR_POLY) THEN
  ASM_REWRITE_TAC[RATIONAL_NUM] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num->real` (X_CHOOSE_THEN `N:num`
   (X_CHOOSE_THEN `K:real` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `?k. K = &k /\ ~(k = 0)`
   (X_CHOOSE_THEN `k:num` (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THENL
   [ASM_SMT_TAC[INTEGER_POS; REAL_OF_NUM_LE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n m1 m2. &m1 = abs(sum(0..d) (\i. a i * &n pow i)) /\
              &m2 = abs(sum(0..d) (\i. a i * &(n + s) pow i))
              ==> &(k * m1 * m2) = abs(sum(0..N) (\i. b i * &n pow i))`
  (LABEL_TAC "val") THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `Cx(&n)`) THEN
    REWRITE_TAC[GSYM CX_ADD; ABC_APP_POLY_CX; GSYM CX_MUL; CX_INJ] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_ADD; REAL_ABS_MUL;
                    REAL_ABS_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?c. &0 < c /\
        !n m. 1 <= n /\ &m = abs(sum(0..N) (\i. b i * &n pow i)) /\ ~(m = 0)
              ==> c * &n rpow (&N - &1 - &1 / &4) <= &(abc_radical m)`
   (X_CHOOSE_THEN `c:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lan")))
  THENL
   [ASM_CASES_TAC `2 <= N` THENL
     [MP_TAC(SPECL [`b:num->real`; `N:num`; `&1 / &4`] ABC_APP_LANGEVIN) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN MESON_TAC[];
      EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_LT_01; REAL_MUL_LID] THEN
      REPEAT STRIP_TAC THEN TRANS_TAC REAL_LE_TRANS `&1` THEN CONJ_TAC THENL
       [TRANS_TAC REAL_LE_TRANS `&n rpow (&0)` THEN CONJ_TAC THENL
         [MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN
          SUBGOAL_THEN `&N <= &1` MP_TAC THENL
           [REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC; REAL_ARITH_TAC];
          REWRITE_TAC[RPOW_POW; real_pow; REAL_LE_REFL]];
        REWRITE_TAC[REAL_OF_NUM_LE; ARITH_RULE `1 <= r <=> 0 < r`;
                    ABC_RADICAL_POS]]];
    ALL_TAC] THEN
  ABBREV_TAC `A = sum(0..N) (\i. abs((b:num->real) i))` THEN
  X_CHOOSE_TAC `n0:num` (SPEC `(A / c) pow 4` REAL_ARCH_SIMPLE) THEN
  EXISTS_TAC `n0 + 1` THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `1 <= n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`c:real`; `A:real`; `&n:real`; `&q1:real`; `&q2:real`;
                `&(abc_radical(k * m1 * m2)):real`; `N:num`]
    ABC_APP_SQUAREFREE_REAL) THEN
  MATCH_MP_TAC(TAUT `~b /\ a ==> (a ==> b) ==> F`) THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_NOT_LT] THEN TRANS_TAC REAL_LE_TRANS `&n0` THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[REAL_POS; REAL_OF_NUM_POW; REAL_OF_NUM_LT;
                  ARITH_RULE `0 < n <=> 1 <= n`] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_POW] THEN CONJ_TAC THENL
   [USE_THEN "lan" MATCH_MP_TAC THEN ASM_REWRITE_TAC[MULT_EQ_0] THEN
    USE_THEN "val" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `&(k * m1 * m2)` THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_LE] THEN
    MATCH_MP_TAC ABC_APP_SQUAREFREE_RADICAL THEN
    ASM_REWRITE_TAC[MULT_EQ_0] THEN
    MAP_EVERY UNDISCH_TAC
     [`q1 EXP 2 divides m1`; `q2 EXP 2 divides m2`] THEN
    CONV_TAC NUMBER_RULE;
    REMOVE_THEN "val" (MP_TAC o SPECL [`n:num`; `m1:num`; `m2:num`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`b:num->real`; `N:num`; `&n:real`; `&1:real`]
      ABC_APP_LANGEVIN_FORM_UPPER) THEN
    REWRITE_TAC[REAL_POW_ONE; REAL_MUL_RID; REAL_ABS_NUM] THEN
    ASM_SIMP_TAC[REAL_ARITH `&1 <= x ==> max x (&1) = x`; REAL_OF_NUM_LE]]);;

(* ------------------------------------------------------------------------- *)
(* The squares q^2 with q above n^(3/4), from the abc conjecture: the n for  *)
(* which q^2 divides f(n) for some q with q^4 > n^3 have the density 0 (the  *)
(* zeros of f are among them). Let L be the set of these n and M the number  *)
(* of ABC_APP_SQUAREFREE_ROOTS_APART. For every J there is n1 such that L    *)
(* has no two elements n >= n1 and n + j M with 1 <= j <= J: by induction on *)
(* J, with the last lemma for s = J M, as f has no zero n >= M. Hence L has  *)
(* at most n1 + M (N / (J M) + 1) elements up to N (THIN_SET_COUNT of        *)
(* Extras/prime_square_sieve.ml), which is at most e N for J >= 2 / e and    *)
(* large N. The number J is fixed before N grows, and each J has a constant  *)
(* of its own.                                                               *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_SQUAREFREE_LARGE_SQUARES = prove
 (`!a d. (!i. rational(a i)) /\
         ~(?z. vsum(0..d) (\i. Cx(a i) * z pow i) = Cx(&0) /\
               vsum(1..d) (\i. Cx(&i * a i) * z pow (i - 1)) = Cx(&0))
         ==> ((\N. &(CARD {n | n IN 1..N /\
                                ?q m. n EXP 3 < q EXP 4 /\
                                      &m = abs(sum(0..d)
                                                 (\i. a i * &n pow i)) /\
                                      q EXP 2 divides m}) / &N)
              ---> &0) sequentially`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:num->real`; `d:num`] ABC_APP_SQUAREFREE_ROOTS_APART) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPEC `\z. vsum(0..d) (\i. Cx((a:num->real) i) * z pow i)`
      ABC_APP_SQUAREFREE_NONZERO) THEN
    ASM_REWRITE_TAC[ABC_APP_POLY_DERIVATIVE];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:num` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "zero") (LABEL_TAC "apart")))) THEN
  ABBREV_TAC
   `L = {n | ?q m. n EXP 3 < q EXP 4 /\
                   &m = abs(sum(0..d) (\i. a i * &n pow i)) /\
                   q EXP 2 divides m}` THEN
  SUBGOAL_THEN
   `!J. ?n1. !n j. n1 <= n /\ n IN L /\ 1 <= j /\ j <= J
                   ==> ~(n + j * M IN (L:num->bool))`
  (LABEL_TAC "thin") THENL
   [INDUCT_TAC THENL
     [EXISTS_TAC `0` THEN MESON_TAC[ARITH_RULE `~(1 <= j /\ j <= 0)`];
      ALL_TAC] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `n1:num` (LABEL_TAC "IH")) THEN
    MP_TAC(SPECL [`a:num->real`; `d:num`; `SUC J * M`]
      ABC_APP_SQUAREFREE_PAIR_BOUND) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      USE_THEN "apart" (MP_TAC o SPEC `SUC J`) THEN
      REWRITE_TAC[NOT_SUC] THEN MESON_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `n2:num` (LABEL_TAC "pair")) THEN
    EXISTS_TAC `M + n1 + n2:num` THEN
    MAP_EVERY X_GEN_TAC [`n:num`; `j:num`] THEN STRIP_TAC THEN
    ASM_CASES_TAC `j = SUC J` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      UNDISCH_TAC `(n:num) IN L` THEN EXPAND_TAC "L" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `q1:num` (X_CHOOSE_THEN `m1:num`
        STRIP_ASSUME_TAC)) THEN
      DISCH_THEN(X_CHOOSE_THEN `q2:num` (X_CHOOSE_THEN `m2:num`
        STRIP_ASSUME_TAC)) THEN
      SUBGOAL_THEN `~(m1 = 0) /\ ~(m2 = 0)` STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      REMOVE_THEN "pair" (MP_TAC o SPECL
       [`n:num`; `q1:num`; `q2:num`; `m1:num`; `m2:num`]) THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      TRANS_TAC LET_TRANS `(n + SUC J * M) EXP 3` THEN
      ASM_REWRITE_TAC[EXP_MONO_LE; LE_ADD];
      REMOVE_THEN "IH" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[REALLIM_SEQUENTIALLY; REAL_SUB_RZERO] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  X_CHOOSE_TAC `J0:num` (SPEC `&2 / e` REAL_ARCH_SIMPLE) THEN
  REMOVE_THEN "thin" (MP_TAC o SPEC `J0 + 1`) THEN
  DISCH_THEN(X_CHOOSE_THEN `n1:num` (LABEL_TAC "thin")) THEN
  X_CHOOSE_TAC `N1:num` (SPEC `(&2 * &(n1 + M)) / e` REAL_ARCH_SIMPLE) THEN
  EXISTS_TAC `N1 + 1` THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < &N` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ABS_NUM; REAL_LT_LDIV_EQ] THEN
  TRANS_TAC REAL_LET_TRANS `&(n1 + M * (N DIV ((J0 + 1) * M) + 1))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LE] THEN
    MP_TAC(SPECL [`L:num->bool`; `M:num`; `J0 + 1`; `n1:num`; `N:num`]
      THIN_SET_COUNT) THEN
    ASM_REWRITE_TAC[ADD_EQ_0; ARITH_EQ] THEN
    EXPAND_TAC "L" THEN REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `&2 * (&n1 + &M) < e * &N` MP_TAC THENL
   [TRANS_TAC REAL_LET_TRANS `e * &N1` THEN CONJ_TAC THENL
     [UNDISCH_TAC `(&2 * &(n1 + M)) / e <= &N1` THEN
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ; GSYM REAL_OF_NUM_ADD; REAL_MUL_SYM];
      ASM_SIMP_TAC[REAL_LT_LMUL_EQ; REAL_OF_NUM_LT] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&2 * &M * &(N DIV ((J0 + 1) * M)) <= e * &N` MP_TAC THENL
   [TRANS_TAC REAL_LE_TRANS
     `(e * (&J0 + &1)) * &M * &(N DIV ((J0 + 1) * M))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN
      SIMP_TAC[REAL_LE_MUL; REAL_POS] THEN
      UNDISCH_TAC `&2 / e <= &J0` THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
      UNDISCH_TAC `&0 < e` THEN REAL_ARITH_TAC;
      REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_MUL; REAL_OF_NUM_LE] THEN
      REWRITE_TAC[MULT_ASSOC; DIV_MUL_LE]];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Squarefree values of polynomials: the proportion of the n <= N with f(n)  *)
(* squarefree tends to the product over the primes of the 1 - w(p) / p^2,    *)
(* and the product is positive if and only if no square of a prime divides   *)
(* all the values. The n with f(n) squarefree are those of                   *)
(* SQUAREFREE_VALUES_SMALL_PRIMES without the n for which q^2 divides f(n)   *)
(* for a prime q with q^4 > n^3; these are among the n of                    *)
(* ABC_APP_SQUAREFREE_LARGE_SQUARES and so have the density 0, and the       *)
(* proportions of the first two sets have the same limit                     *)
(* (SQUAREFREE_VALUES_DENSITY of Extras/squarefree_values_sieve.ml).         *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_SQUAREFREE_VALUES = prove
 (`!a d. (!i. integer(a i)) /\
         ~(?z. vsum(0..d) (\i. Cx(a i) * z pow i) = Cx(&0) /\
               vsum(1..d) (\i. Cx(&i * a i) * z pow (i - 1)) = Cx(&0))
         ==> ?c. ((\z. product {p | prime p /\ p <= z}
                         (\p. &1 - &(CARD {r | r < p EXP 2 /\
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
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SQUAREFREE_VALUES_SMALL_PRIMES) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:real` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SQUAREFREE_VALUES_DENSITY THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`a:num->real`; `d:num`] ABC_APP_SQUAREFREE_LARGE_SQUARES) THEN
  ASM_SIMP_TAC[RATIONAL_INTEGER] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] REALLIM_NULL_COMPARISON) THEN
  MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `N:num` THEN
  REWRITE_TAC[real_div; REAL_ABS_MUL; REAL_ABS_INV; REAL_ABS_NUM] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN
  REWRITE_TAC[REAL_LE_INV_EQ; REAL_POS; REAL_OF_NUM_LE] THEN
  MATCH_MP_TAC CARD_SUBSET THEN SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Infinitely many squarefree values: if no square of a prime divides all    *)
(* the values f(n), the limit c of the last theorem is positive; were the    *)
(* set of the n with f(n) squarefree finite, of K elements, the proportion   *)
(* would be at most K / N and would tend to 0.                               *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_SQUAREFREE_VALUES_INFINITE = prove
 (`!a d. (!i. integer(a i)) /\
         ~(?z. vsum(0..d) (\i. Cx(a i) * z pow i) = Cx(&0) /\
               vsum(1..d) (\i. Cx(&i * a i) * z pow (i - 1)) = Cx(&0)) /\
         (!p. prime p
              ==> ?n m. &m = abs(sum(0..d) (\i. a i * &n pow i)) /\
                        ~(p EXP 2 divides m))
         ==> INFINITE {n | ?m. &m = abs(sum(0..d) (\i. a i * &n pow i)) /\
                               squarefree m}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    ASSUME_TAC)) THEN
  MP_TAC(SPECL [`a:num->real`; `d:num`] ABC_APP_SQUAREFREE_VALUES) THEN
  ASM_REWRITE_TAC[INFINITE] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real` (STRIP_ASSUME_TAC o CONJUNCT2)) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `c = &0` (fun th -> ASM_MESON_TAC[th; REAL_LT_REFL]) THEN
  MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UNIQUE) THEN
  EXISTS_TAC
   `\N. &(CARD {n | n IN 1..N /\
                    ?m. &m = abs(sum(0..d) (\i. a i * &n pow i)) /\
                        squarefree m}) / &N` THEN
  ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN
  MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN
  EXISTS_TAC
   `\N. &(CARD {n | ?m. &m = abs(sum(0..d) (\i. a i * &n pow i)) /\
                        squarefree m}) * inv(&N)` THEN
  SIMP_TAC[REALLIM_NULL_LMUL; REALLIM_1_OVER_N] THEN
  MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `N:num` THEN
  REWRITE_TAC[real_div; REAL_ABS_MUL; REAL_ABS_INV; REAL_ABS_NUM] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN
  REWRITE_TAC[REAL_LE_INV_EQ; REAL_POS; REAL_OF_NUM_LE] THEN
  MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[] THEN SET_TAC[]);;

prioritize_real();;
prioritize_num();;
