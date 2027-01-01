(* ========================================================================= *)
(* Partial sums of a sequence whose Dirichlet series continues to the        *)
(* half-plane Re s > 1/2 with the growth O(|t|^e) there, and the pole of the *)
(* powers of the zeta function taken away by derivatives of zeta: the        *)
(* lemmas for the divisor problem of Piltz.                                  *)
(*                                                                           *)
(*   PD_PARTIAL_SUMS_GROWTH                                                  *)
(*     |- !a G.                                                              *)
(*         (!e. &0 < e ==> ?B. !n. 1 <= n ==> norm(a n) <= B * &n rpow e) /\ *)
(*         G holomorphic_on {s | Re s > &1 / &2} /\                          *)
(*         (!s. &1 < Re s ==> G s = dseries a s) /\                          *)
(*         (!e d. &0 < e /\ &0 < d                                           *)
(*                ==> ?B. !s. &1 / &2 + d <= Re s                            *)
(*                            ==> norm(G s)                                  *)
(*                                <= B * (abs(Im s) + &2) rpow e)            *)
(*         ==> !e. &0 < e                                                    *)
(*                 ==> ?C. !x. &1 <= x                                       *)
(*                             ==> norm(vsum {n | 1 <= n /\ &n <= x} a)      *)
(*                                 <= C * x rpow (&1 / &2 + e)               *)
(*   PD_LOG_POWER_SUM                                                        *)
(*     |- !j. ?c C. c j = &1 /\                                              *)
(*                  !x. &1 <= x                                              *)
(*                      ==> abs(sum {n | 1 <= n /\ &n <= x}                  *)
(*                                  (\n. log(&n) pow j) -                    *)
(*                              x * sum(0..j) (\i. c i * log x pow i))       *)
(*                          <= C * (&1 + log x) pow j                        *)
(*   PD_ZETA_DERIVATIVE_DSERIES                                              *)
(*     |- !j s. &1 < Re s                                                    *)
(*              ==> higher_complex_derivative j riemann_zeta s =             *)
(*                  dseries (\n. Cx(--(&1) pow j * log(&n) pow j)) s         *)
(*   PD_POLAR_PART                                                           *)
(*     |- !k. 1 <= k                                                         *)
(*            ==> ?b G. G holomorphic_on (:complex) /\                       *)
(*                      b(k - 1) =                                           *)
(*                      Cx(--(&1) pow (k - 1) / &(FACT(k - 1))) /\           *)
(*                      (!s. ~(s = Cx(&1))                                   *)
(*                           ==> riemann_zeta s pow k =                      *)
(*                               G s +                                       *)
(*                               vsum(0..k-1)                                *)
(*                                 (\j. b j * higher_complex_derivative j    *)
(*                                              riemann_zeta s))             *)
(*   PD_POLAR_GROWTH                                                         *)
(*     |- !k b G.                                                            *)
(*          G holomorphic_on (:complex) /\                                   *)
(*          (!s. ~(s = Cx(&1))                                               *)
(*               ==> riemann_zeta s pow k =                                  *)
(*                   G s +                                                   *)
(*                   vsum(0..k-1)                                            *)
(*                     (\j. b j * higher_complex_derivative j                *)
(*                                  riemann_zeta s))                         *)
(*          ==> !e d. &0 < e /\ &0 < d                                       *)
(*                    ==> ?B. !s. &1 / &2 + d <= Re s                        *)
(*                                ==> norm(G s)                              *)
(*                                    <= B * (abs(Im s) + &2) rpow e         *)
(*                                                                           *)
(* In the usual notation, with s = sigma + i t and the natural logarithm:    *)
(*                                                                           *)
(* - PD_PARTIAL_SUMS_GROWTH. Let a(1), a(2), ... be complex numbers with     *)
(*   a(n) = O(n^e) for every e > 0, and let G be holomorphic in the          *)
(*   half-plane sigma > 1/2, equal to the Dirichlet series of a for          *)
(*   sigma > 1 (dseries a s, Sieve/dseries.ml of HOL Light), and             *)
(*   O((|t| + 2)^e) in each half-plane sigma >= 1/2 + d, for every e > 0.    *)
(*   Then the sum of the a(n) over the n <= x is O(x^(1/2 + e)) for every    *)
(*   e > 0. This is MF_PARTIAL_SUMS_HALFPLANE of Extras/mertens_function.ml, *)
(*   which asks for |a(n)| <= 1, for sequences that are not bounded, such    *)
(*   as the number of the divisors of n. It is a general lemma: its          *)
(*   hypotheses are on the variables a and G.                                *)
(* - PD_LOG_POWER_SUM. For every j there is a polynomial Q of degree j with  *)
(*   the leading coefficient 1 such that the sum of the (log n)^j over the   *)
(*   n <= x is x Q(log x) + O((1 + log x)^j) for x >= 1. The polynomial is   *)
(*   written as the sequence c of its coefficients.                          *)
(* - PD_ZETA_DERIVATIVE_DSERIES. For sigma > 1 the j-th derivative of zeta   *)
(*   is the Dirichlet series with the coefficients (-1)^j (log n)^j.         *)
(* - PD_POLAR_PART. For k >= 1 there are complex numbers b(0), ..., b(k - 1) *)
(*   and an entire function G such that                                      *)
(*     zeta(s)^k = G(s) + the sum of the b(j) zeta^(j)(s) over j < k         *)
(*   for all s other than 1, where zeta^(j) is the j-th derivative: the      *)
(*   pole of order k of zeta^k at 1 is taken away by derivatives of zeta.    *)
(*   The last coefficient is b(k - 1) = (-1)^(k-1) / (k - 1)!. (The          *)
(*   condition k >= 1 is needed: for k = 0 the set 0..k-1 is {0}, and the    *)
(*   statement would say that 1 - zeta is entire.)                           *)
(* - PD_POLAR_GROWTH. A function G as in PD_POLAR_PART is O((|t| + 2)^e)     *)
(*   in each half-plane sigma >= 1/2 + d, for every e > 0: this is the       *)
(*   fourth hypothesis of PD_PARTIAL_SUMS_GROWTH. It is stated for all k,    *)
(*   b and G that satisfy the equation of PD_POLAR_PART.                     *)
(*                                                                           *)
(* What they are for. Let d_k(n) be the number of the ways to write n as a   *)
(* product of k positive integers, in order. Its Dirichlet series is         *)
(* zeta^k. With b and G as in PD_POLAR_PART the numbers                      *)
(*   a(n) = d_k(n) - the sum of the b(j) (-1)^j (log n)^j over j < k         *)
(* have the Dirichlet series G for sigma > 1 (PD_ZETA_DERIVATIVE_DSERIES),   *)
(* and G is entire with the growth of PD_POLAR_GROWTH, so that the sum of    *)
(* the a(n) over the n <= x is O(x^(1/2 + e)) (PD_PARTIAL_SUMS_GROWTH). The  *)
(* sums of the (log n)^j are x Q_j(log x) + O((1 + log x)^j)                 *)
(* (PD_LOG_POWER_SUM), and so the sum of the d_k(n) over the n <= x is       *)
(* x P(log x) + O(x^(1/2 + e)) with a polynomial P of degree k - 1: the      *)
(* divisor problem of Piltz with the exponent 1/2, which is proved from      *)
(* these lemmas in Extras/piltz_divisor_problem.ml.                          *)
(*                                                                           *)
(* The divisor problem for k factors is named after A. Piltz. For its        *)
(* connection with the Lindelof hypothesis see G. H. Hardy and               *)
(* J. E. Littlewood, "The approximate functional equation in the theory of   *)
(* the zeta-function, with applications to the divisor-problems of           *)
(* Dirichlet and Piltz", Proceedings of the London Mathematical Society      *)
(* (2) 21 (1923), 39-74, and E. C. Titchmarsh, The theory of the Riemann     *)
(* zeta-function, chapters XII and XIII. In the books the sum of the         *)
(* d_k(n) is reached from the integral of zeta(s)^k x^s / s over a           *)
(* vertical line, which is moved to the left across the pole at 1; the       *)
(* residue there is the main term. Here the pole is taken away first, and    *)
(* the theorem for partial sums of Extras/mertens_function.ml, whose         *)
(* contour meets no pole, is applied to what is left. What is known of the   *)
(* divisor problem without a hypothesis is not proved here.                  *)
(*                                                                           *)
(* PD_POLAR_GROWTH and the lemma on the derivatives of zeta from which it    *)
(* comes, PD_ZETA_DERIVATIVE_HALFPLANE, are consequences of the Riemann      *)
(* hypothesis, which is a theorem of this repository                         *)
(* (RH_MAIN_RIEMANN_HYPOTHESIS, RH/riemann_hypothesis.ml), so they are       *)
(* stated without a hypothesis. That theorem enters through                  *)
(* ZH_XI_OVER_S_BOUND of Extras/zeta_halfplane.ml: (s - 1) zeta(s) / s is    *)
(* O((|t| + 2)^e) in each half-plane sigma >= 1/2 + d, which is the bound    *)
(* of the Lindelof hypothesis to the right of the critical line. The other   *)
(* statements use no hypothesis. The constants are only said to exist.       *)
(*                                                                           *)
(* In the statements riemann_zeta is the zeta function of HOL Light          *)
(* (Multivariate/zeta.ml), a function on the whole plane;                    *)
(* higher_complex_derivative j f s is the j-th derivative of f at s; norm    *)
(* is the absolute value of a complex number, Cx embeds the real numbers     *)
(* and rpow is the power with a real exponent; vsum and sum are finite       *)
(* sums of complex and of real numbers, and m..n is the set of the natural   *)
(* numbers from m to n.                                                      *)
(*                                                                           *)
(* The proofs, in the order of the file.                                     *)
(*                                                                           *)
(* The twist. dseries a s is by definition the sum of the a(n) / n^s over    *)
(* n >= 1, so for every complex w the series of the a(n) n^(-w) at s is      *)
(* the series of a at s + w, term by term, whether they converge or not      *)
(* (PD_DSERIES_TWIST).                                                       *)
(*                                                                           *)
(* The partial sums. Let e > 0 and h = min(e, 1) / 16. There are B > 0       *)
(* with |a(n)| <= B n^(4h) for n >= 1 and B1 with |G(s)| <= B1 (|t| + 2)^h   *)
(* for sigma >= 1/2 + 4h. The numbers t(n) = a(n) n^(-4h) / B are at most    *)
(* 1 in modulus, and their Dirichlet series is G(s + 4h) / B for sigma > 1   *)
(* (the twist; DSERIES_LMUL of Sieve/dseries.ml for the bounded sequence     *)
(* a(n) n^(-4h)), a function that is holomorphic for sigma > 1/2 and at      *)
(* most (|B1| / B) (|t| + 2)^h in modulus for sigma >= 1/2 + 4h. By          *)
(* MF_PARTIAL_SUMS_HALFPLANE the sum of the t(n) over the n <= y is at       *)
(* most K (y + 1)^(1/2 + 8h) in modulus for y >= 1, with                     *)
(* K = 129 + 30 (|B1| / B) / h. Now a(n) = B t(n) n^(4h), and the weights    *)
(* n^(4h) increase. Let N be the integer part of x >= 1                      *)
(* (KFREE_RANGE_NUMSEG of Extras/kfree_numbers.ml). By partial summation     *)
(* (ABEL_BOUND of Sieve/expsum.ml) the sum of the a(n) over the n <= x is    *)
(* at most                                                                   *)
(*   2 B K (N + 1)^(1/2 + 8h) (N + 1)^(4h) <= 2 B K (2x)^(1/2 + 12h)         *)
(* in modulus, as N + 1 <= 2x, and x^(1/2 + 12h) <= x^(1/2 + e).             *)
(*                                                                           *)
(* The powers of the logarithm. By induction on j there are c(0), ..., c(j)  *)
(* with c(j) = 1 such that, with Q(u) the sum of the c(i) u^i, the function  *)
(* x Q(log x) has the derivative (log x)^j for x > 0                         *)
(* (PD_LOG_POWER_PRIMITIVE): Q = 1 for j = 0, and u^(j+1) - (j + 1) Q(u)     *)
(* for j + 1, as x (log x)^(j+1) has the derivative                          *)
(* (log x)^(j+1) + (j + 1) (log x)^j. Let x >= 1, N its integer part,        *)
(* f(y) = (log y)^j, which is not negative and increases for y >= 1, and     *)
(* g(y) = y Q(log y). The sum is compared with the integral on [1, N + 1]    *)
(* (REAL_SUM_INTEGRAL_UBOUND_INCREASING and                                  *)
(* REAL_SUM_INTEGRAL_LBOUND_INCREASING of Multivariate/realanalysis.ml):     *)
(*   f(1) + ... + f(N) <= g(N + 1) - g(1) <= f(2) + ... + f(N + 1),          *)
(* so the sum S of the f(n) over n <= N is between                           *)
(* g(N + 1) - g(1) - f(N + 1) and g(N + 1) - g(1). By the mean value         *)
(* theorem (REAL_MVT_SIMPLE) g(N + 1) - g(x) = f(u) (N + 1 - x) for a u      *)
(* between x and N + 1, which is between 0 and f(N + 1). So                  *)
(* |S - g(x)| <= |g(1)| + f(N + 1), and f(N + 1) <= (1 + log x)^j, as        *)
(* N + 1 <= 2x and log 2 <= 1 (LOG_LE).                                      *)
(*                                                                           *)
(* The derivatives of zeta as Dirichlet series. HIGHER_DSERIES of            *)
(* Sieve/dseries.ml for the sequence 1, 1, ..., whose series is zeta for     *)
(* sigma > 1 (DSERIES_ZETA of Sieve/lfun.ml); the derivatives of two         *)
(* functions that agree on an open set agree there                           *)
(* (HIGHER_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN).                        *)
(*                                                                           *)
(* The pole. zeta(s) - 1 / (s - 1) is an entire function                     *)
(* (HOLOMORPHIC_ON_RIEMANN_ZETA_MINUS_POLE of Multivariate/zeta.ml). By      *)
(* induction on j there is an entire function e_j with                       *)
(*   zeta^(j)(s) = (-1)^j j! / (s - 1)^(j+1) + e_j(s)                        *)
(* for all s other than 1 (PD_ZETA_DERIVATIVE_POLE): e_(j+1) is the          *)
(* derivative of e_j. So a pole of any order at 1 is a combination of        *)
(* derivatives of zeta, up to an entire function: for every entire           *)
(* function f and every k there are b(1), ..., b(k) and an entire function   *)
(* g with                                                                    *)
(*   f(s) / (s - 1)^k = g(s) + the sum of the b(j) zeta^(j-1)(s), j = 1..k,  *)
(* for all s other than 1, and b(k) = ((-1)^(k-1) / (k - 1)!) f(1)           *)
(* (PD_POLE_BY_ZETA_DERIVATIVES). For k = 0 the sum is empty and g = f.      *)
(* From k to k + 1:                                                          *)
(*   f(s) / (s - 1)^(k+1) = f1(s) / (s - 1)^k + f(1) / (s - 1)^(k+1),        *)
(* where f1(s) = (f(s) - f(1)) / (s - 1) is entire (POLE_LEMMA_OPEN of       *)
(* Multivariate/cauchy.ml); the first term is as the induction hypothesis    *)
(* for f1 says, and the second is ((-1)^k / k!) f(1) (zeta^(k)(s) - e_k(s)). *)
(* PD_POLAR_PART is the case f = Z^k, with the indices moved by 1: here      *)
(* Z(s) = (s - 1) zeta(s) is the entire function rh_zeta_continuation of     *)
(* the repository, and Z(1) = 1 (RH_PRIMES_ZETA_XI_EQ,                       *)
(* RH_PRIMES_ZETA_XI_HOLOMORPHIC and RH_PRIMES_ZETA_XI_ONE of                *)
(* RH/rh_primes_zeta.ml).                                                    *)
(*                                                                           *)
(* The growth. Let e > 0 and d > 0. By ZH_XI_OVER_S_BOUND there is C with    *)
(* |Z(z) / z| <= C (|Im z| + 2)^e for Re z >= 1/2 + d / 2. If moreover       *)
(* |z - 1| >= 1/2, then zeta(z) = (Z(z) / z) (z / (z - 1)) and               *)
(* |z / (z - 1)| <= 3. Let sigma >= 1/2 + d and |s - 1| >= 1, and let        *)
(* r = min(d / 2, 1/2). The points z of the circle of radius r about s have  *)
(* Re z >= 1/2 + d / 2, |z - 1| >= 1/2 and |Im z| + 2 <= 2 (|t| + 2), so     *)
(* that |zeta(z)| <= 3 |C| 2^e (|t| + 2)^e, and by Cauchy's inequality       *)
(* (CAUCHY_INEQUALITY of Multivariate/cauchy.ml)                             *)
(*   |zeta^(j)(s)| <= j! 3 |C| 2^e (|t| + 2)^e / r^j                         *)
(* (PD_ZETA_DERIVATIVE_HALFPLANE: the half-plane without the disc            *)
(* |s - 1| < 1, with no condition on t). For G as in PD_POLAR_PART and       *)
(* sigma >= 1/2 + d: outside of the disc |s - 1| < 1,                        *)
(*   G(s) = zeta(s)^k - the sum of the b(j) zeta^(j)(s) over j < k,          *)
(* where every zeta^(j)(s) is O((|t| + 2)^e) and, with e / (k + 1) for e,    *)
(* |zeta(s)|^k <= A^k ((|t| + 2)^(e / (k + 1)))^k <= A^k (|t| + 2)^e; on the *)
(* closed disc |s - 1| <= 1, which is compact, the continuous function G     *)
(* is bounded, and (|t| + 2)^e >= 1 (PD_POLAR_GROWTH).                       *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   PD_DSERIES_TWIST              the Dirichlet series of a(n) n^(-w) at s  *)
(*                                 is that of a at s + w                     *)
(*   PD_LOG_POWER_PRIMITIVE        a polynomial Q with leading coefficient 1 *)
(*                                 such that x Q(log x) has the derivative   *)
(*                                 (log x)^j                                 *)
(*   PD_ZETA_DERIVATIVE_POLE       the j-th derivative of zeta is            *)
(*                                 (-1)^j j! / (s - 1)^(j+1) plus an entire  *)
(*                                 function                                  *)
(*   PD_POLE_BY_ZETA_DERIVATIVES   f(s) / (s - 1)^k for an entire function f *)
(*                                 is a combination of derivatives of zeta   *)
(*                                 plus an entire function                   *)
(*   PD_ZETA_DERIVATIVE_HALFPLANE  the derivatives of zeta are               *)
(*                                 O((|t| + 2)^e) for sigma >= 1/2 + d and   *)
(*                                 |s - 1| >= 1                              *)
(*                                                                           *)
(* Needs: Extras/mertens_function.ml (MF_PARTIAL_SUMS_HALFPLANE),            *)
(* Extras/zeta_halfplane.ml (ZH_XI_OVER_S_BOUND), RH/rh_primes_zeta.ml       *)
(* (RH_PRIMES_ZETA_XI_EQ, RH_PRIMES_ZETA_XI_HOLOMORPHIC,                     *)
(* RH_PRIMES_ZETA_XI_ONE; rh_zeta_continuation is defined in                 *)
(* RH/rh_rational.ml) and Extras/kfree_numbers.ml (KFREE_RANGE_NUMSEG), a    *)
(* file on HOL Light's library alone. Of HOL Light: Sieve/expsum.ml          *)
(* (ABEL_BOUND), which the load of Extras/mertens_function.ml does not       *)
(* read, and, all in that load, Sieve/dseries.ml (dseries,                   *)
(* NORM_DIV_CPOW_NUM, CPOW_NUM_NZ, DSERIES_LMUL, HIGHER_DSERIES),            *)
(* Sieve/lfun.ml (DSERIES_ZETA), Multivariate/zeta.ml                        *)
(* (HOLOMORPHIC_ON_RIEMANN_ZETA_MINUS_POLE, HOLOMORPHIC_ON_RIEMANN_ZETA,     *)
(* CONTINUOUS_ON_RIEMANN_ZETA), Multivariate/cauchy.ml (CAUCHY_INEQUALITY,   *)
(* POLE_LEMMA_OPEN, HIGHER_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN,         *)
(* HOLOMORPHIC_COMPLEX_DERIVATIVE), the holomorphic functions and the        *)
(* complex derivatives of Multivariate/canal.ml, Multivariate/topology.ml    *)
(* (COMPACT_CONTINUOUS_IMAGE, COMPACT_IMP_BOUNDED), Multivariate/vectors.ml  *)
(* (VSUM_NORM_LE, VSUM_OFFSET), Multivariate/realanalysis.ml                 *)
(* (REAL_SUM_INTEGRAL_UBOUND_INCREASING,                                     *)
(* REAL_SUM_INTEGRAL_LBOUND_INCREASING, REAL_MVT_SIMPLE),                    *)
(* Multivariate/transcendentals.ml (the logarithm and the real powers;       *)
(* CX_RPOW, RPOW_LE2, RPOW_MONO_LE, LOG_LE), Library/floor.ml (FLOOR) and    *)
(* the core (SUM_DIFFS_ALT, SUM_CLAUSES_LEFT).                               *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/mertens_function.ml";;
type_invention_error := false;;
needs "Extras/zeta_halfplane.ml";;
type_invention_error := false;;
needs "RH/rh_primes_zeta.ml";;
type_invention_error := false;;
needs "Library/floor.ml";;
type_invention_error := false;;
needs "Multivariate/transcendentals.ml";;
type_invention_error := false;;
needs "Multivariate/realanalysis.ml";;
type_invention_error := false;;
needs "Multivariate/cauchy.ml";;
type_invention_error := false;;
needs "Multivariate/zeta.ml";;
type_invention_error := false;;
needs "Sieve/dseries.ml";;
type_invention_error := false;;
needs "Sieve/lfun.ml";;
type_invention_error := false;;
needs "Sieve/expsum.ml";;
type_invention_error := false;;
needs "Extras/kfree_numbers.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The twist: for every complex w the Dirichlet series of the sequence       *)
(* a(n) n^(-w) at s is the Dirichlet series of a at s + w. Both are the      *)
(* infsum of the same terms, as n^(s + w) = n^s n^w (CPOW_ADD), so that      *)
(* nothing is asked of their convergence. (LW_TWIST_DSERIES of               *)
(* Extras/littlewood_line_one.ml is the case w = i Im s at the point Re s;   *)
(* the load of this file does not read that file.)                           *)
(* ------------------------------------------------------------------------- *)

let PD_DSERIES_TWIST = prove
 (`!a w s. dseries (\n. a n / Cx(&n) cpow w) s = dseries a (s + w)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[dseries; infsum] THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `l:complex` THEN EQ_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
  REWRITE_TAC[IN_FROM; CPOW_ADD; complex_div; COMPLEX_INV_MUL] THEN
  REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The partial sums of a sequence a with a(n) = O(n^e) for every e > 0       *)
(* whose Dirichlet series continues to a function G that is holomorphic      *)
(* for Re s > 1/2 and O((|t| + 2)^e) in each half-plane Re s >= 1/2 + d:     *)
(* they are O(x^(1/2 + e)) for every e > 0.                                  *)
(*                                                                           *)
(* Let e0 > 0 be given and e = min(e0, 1) / 16, so that 0 < e <= 1 and       *)
(* 16 e <= e0. There are B0 with |a(n)| <= B0 n^(4e) and B1 with             *)
(* |G(s)| <= B1 (|t| + 2)^e for Re s >= 1/2 + 4e; let B = |B0| + 1 > 0.      *)
(* Then |a(n) n^(-4e)| <= B for n >= 1 (NORM_DIV_CPOW_NUM). The sequence     *)
(* t(n) = a(n) n^(-4e) / B and the function G(s + 4e) / B satisfy the        *)
(* hypotheses of MF_PARTIAL_SUMS_HALFPLANE of Extras/mertens_function.ml     *)
(* with the constant |B1| / B and e, d = 4e: |t(n)| <= 1; the function is    *)
(* holomorphic for Re s > 1/2; for Re s > 1 it is the Dirichlet series of    *)
(* t (DSERIES_LMUL of Sieve/dseries.ml for the sequence a(n) n^(-4e), which  *)
(* is bounded by B, and PD_DSERIES_TWIST); and the bound for G at s + 4e,    *)
(* whose imaginary part is that of s. So with K = 129 + 30 (|B1| / B) / e    *)
(*   |t(1) + ... + t(n)| <= K (n + 1)^(1/2 + 8e)   for n >= 1,               *)
(* the n with 1 <= n <= x being 1, ..., N for x = N. Let x >= 1 and N its    *)
(* integer part (KFREE_RANGE_NUMSEG of Extras/kfree_numbers.ml, FLOOR), so   *)
(* that N <= x < N + 1. As a(n) = B t(n) n^(4e) for n >= 1 (CX_RPOW), the    *)
(* sum of the a(n) over n <= N is at most                                    *)
(*   B 2 K (N + 1)^(1/2 + 8e) (N + 1)^(4e)                                   *)
(* in modulus by partial summation (ABEL_BOUND of Sieve/expsum.ml of HOL     *)
(* Light) with the bound K (N + 1)^(1/2 + 8e) for the sums of t up to N:     *)
(* the weights n^(4e) are real and increase, so that N^(4e) plus the sum of  *)
(* the |(n + 1)^(4e) - n^(4e)| over 1 <= n < N, which is N^(4e) - 1 or 0     *)
(* (SUM_DIFFS_ALT), is at most 2 (N + 1)^(4e). Finally                       *)
(* (N + 1)^(1/2 + 12e) <= (2x)^(1/2 + 12e) = 2^(1/2 + 12e) x^(1/2 + 12e) and *)
(* x^(1/2 + 12e) <= x^(1/2 + e0).                                            *)
(* ------------------------------------------------------------------------- *)

let PD_PARTIAL_SUMS_GROWTH = prove
 (`!a G.
      (!e. &0 < e ==> ?B. !n. 1 <= n ==> norm(a n) <= B * &n rpow e) /\
      G holomorphic_on {s | Re s > &1 / &2} /\
      (!s. &1 < Re s ==> G s = dseries a s) /\
      (!e d. &0 < e /\ &0 < d
             ==> ?B. !s. &1 / &2 + d <= Re s
                         ==> norm(G s) <= B * (abs(Im s) + &2) rpow e)
      ==> !e. &0 < e
              ==> ?C. !x. &1 <= x
                          ==> norm(vsum {n | 1 <= n /\ &n <= x} a)
                              <= C * x rpow (&1 / &2 + e)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "a") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "d") (LABEL_TAC "g")))) THEN
  X_GEN_TAC `e0:real` THEN DISCH_TAC THEN
  ABBREV_TAC `e = min e0 (&1) / &16` THEN
  SUBGOAL_THEN `&0 < e /\ e <= &1 /\ &16 * e <= e0` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REMOVE_THEN "a" (MP_TAC o SPEC `&4 * e`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(X_CHOOSE_TAC `B0:real`)] THEN
  REMOVE_THEN "g" (MP_TAC o SPECL [`e:real`; `&4 * e`]) THEN
  ANTS_TAC THENL
   [ASM_REAL_ARITH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `B1:real` (LABEL_TAC "g"))] THEN
  ABBREV_TAC `B = abs B0 + &1` THEN
  SUBGOAL_THEN `&0 < B` ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. 1 <= n ==> norm((a:num->complex) n / Cx(&n) cpow Cx(&4 * e)) <= B`
  (LABEL_TAC "u") THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[NORM_DIV_CPOW_NUM; RE_CX] THEN
    TRANS_TAC REAL_LE_TRANS
     `(B * &n rpow (&4 * e)) * &n rpow (--(&4 * e))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN
      SIMP_TAC[RPOW_POS_LE; REAL_POS] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "B" THEN
      MATCH_MP_TAC(REAL_ARITH
       `b * w <= (abs b + &1) * w
        ==> x <= b * w ==> x <= (abs b + &1) * w`) THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN
      SIMP_TAC[RPOW_POS_LE; REAL_POS] THEN REAL_ARITH_TAC;
      ASM_SIMP_TAC[GSYM REAL_MUL_ASSOC; GSYM RPOW_ADD; REAL_OF_NUM_LT;
                   ARITH_RULE `1 <= n ==> 0 < n`; REAL_ADD_RINV; RPOW_POW;
                   real_pow; REAL_MUL_RID; REAL_LE_REFL]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\n. Cx(inv B) * (a:num->complex) n / Cx(&n) cpow Cx(&4 * e)`;
    `\s. Cx(inv B) * (G:complex->complex)(s + Cx(&4 * e))`;
    `inv B * abs B1`; `e:real`; `&4 * e`] MF_PARTIAL_SUMS_HALFPLANE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_INV] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < b ==> abs b = b`] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
      ASM_SIMP_TAC[GSYM real_div; REAL_LE_LDIV_EQ; REAL_MUL_LID];
      MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
      REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
      MATCH_MP_TAC(REWRITE_RULE[o_DEF] HOLOMORPHIC_ON_COMPOSE_GEN) THEN
      EXISTS_TAC `{s | Re s > &1 / &2}` THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [SIMP_TAC[HOLOMORPHIC_ON_ADD; HOLOMORPHIC_ON_ID;
                 HOLOMORPHIC_ON_CONST];
        REWRITE_TAC[IN_ELIM_THM; RE_ADD; RE_CX] THEN ASM_REAL_ARITH_TAC];
      X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`\n. (a:num->complex) n / Cx(&n) cpow Cx(&4 * e)`; `Cx(inv B)`;
        `B:real`; `0`; `s:complex`] DSERIES_LMUL) THEN
      ASM_REWRITE_TAC[real_pow; REAL_MUL_RID] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[PD_DSERIES_TWIST] THEN
      AP_TERM_TAC THEN REMOVE_THEN "d" MATCH_MP_TAC THEN
      REWRITE_TAC[RE_ADD; RE_CX] THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_INV_EQ; REAL_ABS_POS;
                   REAL_LT_IMP_LE];
      X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
      REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN
      REMOVE_THEN "g" (MP_TAC o SPEC `s + Cx(&4 * e)`) THEN
      REWRITE_TAC[RE_ADD; RE_CX; IM_ADD; IM_CX; REAL_ADD_RID] THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH
       `b * w <= abs b * w ==> x <= b * w ==> x <= abs b * w`) THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_LE] THEN
      MATCH_MP_TAC RPOW_POS_LE THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `K = &129 + &30 * (inv B * abs B1) / e` THEN
  SUBGOAL_THEN `&0 <= K` ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN MATCH_MP_TAC REAL_LE_ADD THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN
    ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_INV_EQ; REAL_ABS_POS; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "t") THEN
  EXISTS_TAC `&2 * B * K * &2 rpow (&1 / &2 + &12 * e)` THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  MP_TAC(SPEC `x:real` KFREE_RANGE_NUMSEG) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  MP_TAC(SPEC `x:real` FLOOR) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `&0 < &N + &1` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `vsum(1..N) a =
    Cx B * vsum(1..N) (\n. (Cx(inv B) * a n / Cx(&n) cpow Cx(&4 * e)) *
                           Cx(&n rpow (&4 * e)))`
  SUBST1_TAC THENL
   [SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
    MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `n:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN
    ASM_SIMP_TAC[CX_RPOW; REAL_OF_NUM_LT; ARITH_RULE `1 <= n ==> 0 < n`] THEN
    MP_TAC(SPECL [`n:num`; `Cx(&4 * e)`] CPOW_NUM_NZ) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `Cx B * Cx(inv B) = Cx(&1)` MP_TAC THENL
     [ASM_SIMP_TAC[GSYM CX_MUL; REAL_MUL_RINV; REAL_LT_IMP_NZ];
      CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < b ==> abs b = b`] THEN
  SUBGOAL_THEN
   `(!n. abs(&n rpow (&4 * e)) = &n rpow (&4 * e)) /\
    (!n. abs(&(n + 1) rpow (&4 * e) - &n rpow (&4 * e)) =
         &(n + 1) rpow (&4 * e) - &n rpow (&4 * e)) /\
    &0 <= &1 rpow (&4 * e) /\ &0 <= &N rpow (&4 * e) /\
    &N rpow (&4 * e) <= (&N + &1) rpow (&4 * e) /\
    &0 <= K * (&N + &1) rpow (&1 / &2 + &4 * e + &4 * e)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ABS_REFL; REAL_SUB_LE] THEN
    ASM_SIMP_TAC[RPOW_POS_LE; REAL_POS; REAL_LE_MUL; REAL_LT_IMP_LE] THEN
    CONJ_TAC THENL [GEN_TAC; ALL_TAC] THEN MATCH_MP_TAC RPOW_LE2 THEN
    REWRITE_TAC[REAL_POS; REAL_OF_NUM_LE; LE_ADD] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `norm(vsum(1..N) (\n. (Cx(inv B) * a n / Cx(&n) cpow Cx(&4 * e)) *
                         Cx(&n rpow (&4 * e)))) <=
    &2 * (K * (&N + &1) rpow (&1 / &2 + &4 * e + &4 * e)) *
    (&N + &1) rpow (&4 * e)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`\n. Cx(inv B) * (a:num->complex) n / Cx(&n) cpow Cx(&4 * e)`;
      `\n. Cx(&n rpow (&4 * e))`; `N:num`;
      `K * (&N + &1) rpow (&1 / &2 + &4 * e + &4 * e)`] ABEL_BOUND) THEN
    ASM_REWRITE_TAC[GSYM CX_SUB; COMPLEX_NORM_CX; REWRITE_RULE[]
     (INST [`\n. &n rpow (&4 * e)`,`f:num->real`] SUM_DIFFS_ALT)] THEN
    ANTS_TAC THENL
     [X_GEN_TAC `n:num` THEN STRIP_TAC THEN
      REMOVE_THEN "t" (MP_TAC o SPEC `&n`) THEN
      REWRITE_TAC[REAL_OF_NUM_LE] THEN
      SUBGOAL_THEN `{m | 1 <= m /\ m <= n} = 1..n` SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_NUMSEG]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REAL_ARITH `a <= b ==> x <= a ==> x <= b`) THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RPOW_LE2 THEN
      ASM_REWRITE_TAC[REAL_LE_RADD; REAL_OF_NUM_LE] THEN
      MP_TAC(SPEC `n:num` REAL_POS) THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH
     `m * s <= m * &2 * q ==> x <= m * s ==> x <= &2 * m * q`) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN
    ASM_SIMP_TAC[SUB_ADD; ARITH_RULE `1 <= N - 1 ==> 1 <= N`] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `B * &2 * (K * (&N + &1) rpow (&1 / &2 + &4 * e + &4 * e)) *
    (&N + &1) rpow (&4 * e)` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[REAL_LE_LMUL; REAL_LT_IMP_LE]; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `(&2 * b * k) * (u * v) <= (&2 * b * k) * (t * y)
    ==> b * &2 * (k * u) * v <= (&2 * b * k * t) * y`) THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RPOW_ADD] THEN
  TRANS_TAC REAL_LE_TRANS `(&2 * x) rpow (&1 / &2 + &12 * e)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[REAL_ARITH
     `(&1 / &2 + &4 * e + &4 * e) + &4 * e = &1 / &2 + &12 * e`] THEN
    MATCH_MP_TAC RPOW_LE2 THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[RPOW_MUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_POS_LE THEN REAL_ARITH_TAC;
      MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REAL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* A primitive of the powers of the logarithm: for every j there are         *)
(* c(0), ..., c(j) with c(j) = 1 such that the function x Q(log x), where    *)
(* Q(u) is the sum of the c(i) u^i over i <= j, has the derivative           *)
(* (log x)^j at every x > 0. Induction on j. For j = 0 take c = 1: the       *)
(* function is x. From j to j + 1 take c'(j + 1) = 1 and                     *)
(* c'(i) = -(j + 1) c(i) for i <= j: the function is                         *)
(*   x (log x)^(j+1) - (j + 1) x Q(log x),                                   *)
(* and x (log x)^(j+1) has the derivative (log x)^(j+1) + (j + 1) (log x)^j. *)
(* ------------------------------------------------------------------------- *)

let PD_LOG_POWER_PRIMITIVE = prove
 (`!j. ?c. c j = &1 /\
           !x. &0 < x
               ==> ((\x. x * sum(0..j) (\i. c i * log x pow i))
                    has_real_derivative log x pow j) (atreal x)`,
  INDUCT_TAC THENL
   [EXISTS_TAC `\i:num. &1` THEN
    REWRITE_TAC[SUM_SING_NUMSEG; real_pow; REAL_MUL_LID; REAL_MUL_RID;
                HAS_REAL_DERIVATIVE_ID];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `c:num->real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\i. if i = SUC j then &1 else --(&(SUC j)) * c i` THEN
  REWRITE_TAC[] THEN X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(\x. x * sum(0..SUC j)
               (\i. (if i = SUC j then &1 else --(&(SUC j)) * c i) *
                    log x pow i)) =
    (\x. x * log x pow (SUC j) -
         &(SUC j) * (x * sum(0..j) (\i. c i * log x pow i)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; SUM_CLAUSES_NUMSEG; LE_0] THEN
    X_GEN_TAC `y:real` THEN
    SUBGOAL_THEN
     `sum(0..j) (\i. (if i = SUC j then &1 else --(&(SUC j)) * c i) *
                     log y pow i) =
      --(&(SUC j)) * sum(0..j) (\i. c i * log y pow i)`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN
      SIMP_TAC[ARITH_RULE `i <= j ==> ~(i = SUC j)`; REAL_MUL_ASSOC];
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `log x pow SUC j =
    (log x pow SUC j + &(SUC j) * log x pow j) - &(SUC j) * log x pow j`
  SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_SUB THEN CONJ_TAC THENL
   [REAL_DIFF_TAC THEN ASM_REWRITE_TAC[SUC_SUB1] THEN
    UNDISCH_TAC `&0 < x` THEN CONV_TAC REAL_FIELD;
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The sum of the (log n)^j over the n <= x is x Q(log x) + O((1 + log x)^j) *)
(* for x >= 1, where Q is the polynomial of degree j with the leading        *)
(* coefficient 1 of PD_LOG_POWER_PRIMITIVE, written as the sequence c.       *)
(*                                                                           *)
(* Let g(y) = y Q(log y) and f(y) = (log y)^j. For y >= 1, g has the         *)
(* derivative f(y), and f(y) >= 0 and f increases (LOG_POS,                  *)
(* LOG_MONO_LE_IMP). Let x >= 1 and N its integer part (KFREE_RANGE_NUMSEG   *)
(* of Extras/kfree_numbers.ml, FLOOR): N >= 1 and N <= x < N + 1, and the    *)
(* sum is S = f(1) + ... + f(N). On the interval [1, N + 1]                  *)
(*   S <= g(N + 1) - g(1)          (REAL_SUM_INTEGRAL_UBOUND_INCREASING),    *)
(*   g(N + 1) - g(1) <= f(2) + ... + f(N + 1) = S + f(N + 1) - f(1)          *)
(*                                 (REAL_SUM_INTEGRAL_LBOUND_INCREASING),    *)
(* both of Multivariate/realanalysis.ml, and by the mean value theorem       *)
(* (REAL_MVT_SIMPLE) there is u with x < u < N + 1 and                       *)
(* g(N + 1) - g(x) = f(u) (N + 1 - x), which is between 0 and f(N + 1). So   *)
(*   -f(N + 1) - g(1) <= S - g(x) <= f(N + 1) - g(1).                        *)
(* Now f(N + 1) <= (1 + log x)^j, as N + 1 <= 2x and log 2 <= 1 (LOG_LE),    *)
(* and (1 + log x)^j >= 1, so that the constant C = |g(1)| + 1 serves; g(1)  *)
(* is written with log 1.                                                    *)
(* ------------------------------------------------------------------------- *)

let PD_LOG_POWER_SUM = prove
 (`!j. ?c C. c j = &1 /\
             !x. &1 <= x
                 ==> abs(sum {n | 1 <= n /\ &n <= x} (\n. log(&n) pow j) -
                         x * sum(0..j) (\i. c i * log x pow i))
                     <= C * (&1 + log x) pow j`,
  GEN_TAC THEN
  X_CHOOSE_THEN `c:num->real` STRIP_ASSUME_TAC
   (SPEC `j:num` PD_LOG_POWER_PRIMITIVE) THEN
  MAP_EVERY EXISTS_TAC
   [`c:num->real`; `abs(sum(0..j) (\i. c i * log(&1) pow i)) + &1`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  MP_TAC(SPEC `x:real` KFREE_RANGE_NUMSEG) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  MP_TAC(SPEC `x:real` FLOOR) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `1 <= N` ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `1 <= N <=> 0 < N`; GSYM REAL_OF_NUM_LT] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!y s. &1 <= y
           ==> ((\x. x * sum(0..j) (\i. c i * log x pow i))
                has_real_derivative log y pow j) (atreal y within s)) /\
    (!y. &1 <= y ==> &0 <= log y pow j) /\
    (!y z. &1 <= y /\ y <= z ==> log y pow j <= log z pow j)`
  STRIP_ASSUME_TAC THENL
   [REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_POW_LE; LOG_POS];
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC[LOG_POS] THEN
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\x. x * sum(0..j) (\i. c i * log x pow i)`; `\x. log x pow j`;
    `x:real`; `&N + &1`] REAL_MVT_SIMPLE) THEN
  REWRITE_TAC[IN_REAL_INTERVAL] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `&1 <= u /\ u <= &N + &1` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= (&N + &1) * sum(0..j) (\i. c i * log(&N + &1) pow i) -
          x * sum(0..j) (\i. c i * log x pow i) /\
    (&N + &1) * sum(0..j) (\i. c i * log(&N + &1) pow i) -
    x * sum(0..j) (\i. c i * log x pow i) <= log(&N + &1) pow j`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC;
      TRANS_TAC REAL_LE_TRANS `log u pow j * &1` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[] THEN
        ASM_REAL_ARITH_TAC;
        ASM_SIMP_TAC[REAL_MUL_RID]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum(1..N) (\n. log(&n) pow j) <=
    (&N + &1) * sum(0..j) (\i. c i * log(&N + &1) pow i) -
    &1 * sum(0..j) (\i. c i * log(&1) pow i) /\
    (&N + &1) * sum(0..j) (\i. c i * log(&N + &1) pow i) -
    &1 * sum(0..j) (\i. c i * log(&1) pow i) <=
    sum(1..N) (\n. log(&n) pow j) + log(&N + &1) pow j - log(&1) pow j`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`\x. log x pow j`; `\x. x * sum(0..j) (\i. c i * log x pow i)`;
        `1`; `N:num`] REAL_SUM_INTEGRAL_UBOUND_INCREASING) THEN
      REWRITE_TAC[IN_REAL_INTERVAL] THEN DISCH_THEN MATCH_MP_TAC THEN
      CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      CONJ_TAC THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`\x. log x pow j`; `\x. x * sum(0..j) (\i. c i * log x pow i)`;
        `2`; `N + 1`] REAL_SUM_INTEGRAL_LBOUND_INCREASING) THEN
      REWRITE_TAC[IN_REAL_INTERVAL; GSYM REAL_OF_NUM_ADD;
                  REAL_ARITH `&2 - &1 = &1`] THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
        CONJ_TAC THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH
       `s + a = b + s2 ==> g <= s2 ==> g <= s + a - b`) THEN
      MP_TAC(ISPECL [`\n. log(&n) pow j`; `1`; `N + 1`] SUM_CLAUSES_LEFT) THEN
      REWRITE_TAC[ARITH_RULE `1 <= N + 1`] THEN CONV_TAC NUM_REDUCE_CONV THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[GSYM ADD1; SUM_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC N`;
                  GSYM REAL_OF_NUM_SUC]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `log(&N + &1) pow j <= (&1 + log x) pow j /\ &1 <= (&1 + log x) pow j`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL
       [MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      TRANS_TAC REAL_LE_TRANS `log(&2 * x)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC;
        ASM_SIMP_TAC[LOG_MUL; REAL_ARITH `&1 <= x ==> &0 < x`;
                     REAL_OF_NUM_LT; ARITH] THEN
        MP_TAC(SPEC `&1` LOG_LE) THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
        REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_POW_LE_1 THEN MP_TAC(SPEC `x:real` LOG_POS) THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abs(sum(0..j) (\i. c i * log(&1) pow i)) <=
    abs(sum(0..j) (\i. c i * log(&1) pow i)) * (&1 + log x) pow j /\
    &0 <= log(&1) pow j`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS];
      ASM_SIMP_TAC[REAL_LE_REFL]];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ADD_RDISTRIB] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* For Re s > 1 the j-th derivative of zeta is the Dirichlet series with     *)
(* the coefficients (-1)^j (log n)^j. HIGHER_DSERIES of Sieve/dseries.ml     *)
(* for the sequence 1, 1, ... says this of the derivative of its Dirichlet   *)
(* series, which is zeta in the open half-plane Re s > 1 (DSERIES_ZETA of    *)
(* Sieve/lfun.ml), and the derivatives of two holomorphic functions that     *)
(* agree on an open set agree there                                          *)
(* (HIGHER_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN).                        *)
(* ------------------------------------------------------------------------- *)

let PD_ZETA_DERIVATIVE_DSERIES = prove
 (`!j s. &1 < Re s
         ==> higher_complex_derivative j riemann_zeta s =
             dseries (\n. Cx(--(&1) pow j * log(&n) pow j)) s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\n:num. Cx(&1)`; `&1`; `0`; `j:num`; `s:complex`]
    HIGHER_DSERIES) THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_CX; real_pow; REAL_MUL_LID; REAL_ABS_NUM;
                  REAL_LE_REFL; COMPLEX_MUL_RID] THEN
  SUBGOAL_THEN
   `!n. --Cx(log(&n)) pow j = Cx(--(&1) pow j * log(&n) pow j)`
   (fun th -> REWRITE_TAC[th])
  THENL
   [REWRITE_TAC[CX_MUL; CX_POW; CX_NEG; GSYM COMPLEX_POW_MUL] THEN
    GEN_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC HIGHER_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
  EXISTS_TAC `{s | Re s > &1}` THEN
  ASM_REWRITE_TAC[OPEN_HALFSPACE_RE_GT; IN_ELIM_THM; real_gt] THEN
  SIMP_TAC[DSERIES_ZETA] THEN
  SUBGOAL_THEN `riemann_zeta holomorphic_on {s | &1 < Re s}` ASSUME_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_RIEMANN_ZETA THEN
    REWRITE_TAC[IN_ELIM_THM; RE_CX; REAL_LT_REFL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HOLOMORPHIC_TRANSFORM THEN
  EXISTS_TAC `riemann_zeta` THEN
  ASM_SIMP_TAC[IN_ELIM_THM; DSERIES_ZETA]);;

(* ------------------------------------------------------------------------- *)
(* The j-th derivative of zeta at s, for s other than 1, is                  *)
(* (-1)^j j! / (s - 1)^(j+1) + e(s) with an entire function e. Induction on  *)
(* j. For j = 0, e(s) = zeta(s) - 1 / (s - 1) is entire                      *)
(* (HOLOMORPHIC_ON_RIEMANN_ZETA_MINUS_POLE of Multivariate/zeta.ml). From j  *)
(* to j + 1: the j-th derivative agrees on the open set of the s other       *)
(* than 1 with the function (-1)^j j! / (s - 1)^(j+1) + e(s), whose          *)
(* derivative is (-1)^(j+1) (j + 1)! / (s - 1)^(j+2) + e'(s)                 *)
(* (HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN), and e' is entire          *)
(* (HOLOMORPHIC_COMPLEX_DERIVATIVE).                                         *)
(* ------------------------------------------------------------------------- *)

let PD_ZETA_DERIVATIVE_POLE = prove
 (`!j. ?e. e holomorphic_on (:complex) /\
           !s. ~(s = Cx(&1))
               ==> higher_complex_derivative j riemann_zeta s =
                   Cx(--(&1) pow j * &(FACT j)) / (s - Cx(&1)) pow (j + 1) +
                   e s`,
  INDUCT_TAC THENL
   [EXISTS_TAC `\s. riemann_zeta s - inv(s - Cx(&1))` THEN
    REWRITE_TAC[HOLOMORPHIC_ON_RIEMANN_ZETA_MINUS_POLE;
                higher_complex_derivative; FACT; real_pow; ADD_CLAUSES;
                REAL_MUL_LID; COMPLEX_POW_1; complex_div; COMPLEX_MUL_LID] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `e:complex->complex` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `complex_derivative e` THEN
  ASM_SIMP_TAC[HOLOMORPHIC_COMPLEX_DERIVATIVE; OPEN_UNIV] THEN
  X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
  REWRITE_TAC[higher_complex_derivative] THEN
  MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_DERIVATIVE THEN
  MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
  EXISTS_TAC
   `\s. Cx(--(&1) pow j * &(FACT j)) / (s - Cx(&1)) pow (j + 1) + e s` THEN
  EXISTS_TAC `(:complex) DELETE Cx(&1)` THEN
  ASM_SIMP_TAC[OPEN_DELETE; OPEN_UNIV; IN_DELETE; IN_UNIV] THEN
  MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_ADD THEN CONJ_TAC THENL
   [COMPLEX_DIFF_TAC THEN
    SUBGOAL_THEN `~((s - Cx(&1)) pow j = Cx(&0))` MP_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_POW_EQ_0; COMPLEX_SUB_0]; ALL_TAC] THEN
    UNDISCH_TAC `~(s = Cx(&1))` THEN
    REWRITE_TAC[ADD_SUB; GSYM ADD1; FACT; real_pow; complex_pow;
                GSYM REAL_OF_NUM_MUL; CX_MUL; CX_NEG] THEN
    CONV_TAC COMPLEX_FIELD;
    REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
    ASM_MESON_TAC[HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT; OPEN_UNIV;
                  IN_UNIV]]);;

(* ------------------------------------------------------------------------- *)
(* A pole of order k at 1 is a combination of derivatives of zeta, up to     *)
(* an entire function: for every entire function f and every k there are     *)
(* complex numbers b(1), ..., b(k) and an entire function g such that        *)
(*   f(s) / (s - 1)^k = g(s) + the sum of the b(j) zeta^(j-1)(s), j = 1..k,  *)
(* for all s other than 1, where zeta^(j-1) is the (j - 1)-th derivative,    *)
(* and b(k) = ((-1)^(k-1) / (k - 1)!) f(1). (For k = 0 the clause on b(k)    *)
(* says nothing of the sum, which is empty.)                                 *)
(*                                                                           *)
(* Induction on k, for all f. For k = 0 take g = f. From k to k + 1: the     *)
(* function f1(s) = (f(s) - f(1)) / (s - 1), with the value f'(1) at 1, is   *)
(* entire (POLE_LEMMA_OPEN of Multivariate/cauchy.ml); let b and g be as     *)
(* the induction hypothesis gives them for f1, and let e be the entire       *)
(* function of PD_ZETA_DERIVATIVE_POLE for the k-th derivative. With         *)
(* c = ((-1)^k / k!) f(1), take b(k + 1) = c and the entire function         *)
(* g - c e. For s other than 1                                               *)
(*   f(s) / (s - 1)^(k+1) = f1(s) / (s - 1)^k + f(1) / (s - 1)^(k+1),        *)
(* the first term is g(s) + the sum for f1, and c (zeta^(k)(s) - e(s)) is    *)
(* c (-1)^k k! / (s - 1)^(k+1) = f(1) / (s - 1)^(k+1).                       *)
(* ------------------------------------------------------------------------- *)

let PD_POLE_BY_ZETA_DERIVATIVES = prove
 (`!k f. f holomorphic_on (:complex)
         ==> ?b g. g holomorphic_on (:complex) /\
                   b k = Cx(--(&1) pow (k - 1) / &(FACT(k - 1))) *
                         f(Cx(&1)) /\
                   !s. ~(s = Cx(&1))
                       ==> f s / (s - Cx(&1)) pow k =
                           g s +
                           vsum(1..k)
                             (\j. b j * higher_complex_derivative (j - 1)
                                          riemann_zeta s)`,
  INDUCT_TAC THEN X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THENL
   [MAP_EVERY EXISTS_TAC
     [`\j:num. Cx(--(&1) pow (0 - 1) / &(FACT(0 - 1))) * f(Cx(&1))`;
      `f:complex->complex`] THEN
    ASM_REWRITE_TAC[VSUM_CLAUSES_NUMSEG; ARITH; complex_pow; COMPLEX_DIV_1;
                    VECTOR_ADD_RID];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `\z. if z = Cx(&1) then complex_derivative f (Cx(&1))
        else (f z - f(Cx(&1))) / (z - Cx(&1))`) THEN
  ASM_SIMP_TAC[POLE_LEMMA_OPEN; OPEN_UNIV; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`b:num->complex`; `g:complex->complex`] THEN
  STRIP_TAC THEN
  X_CHOOSE_THEN `e:complex->complex` STRIP_ASSUME_TAC
   (SPEC `k:num` PD_ZETA_DERIVATIVE_POLE) THEN
  MAP_EVERY EXISTS_TAC
   [`\j. if j = SUC k then Cx(--(&1) pow k / &(FACT k)) * f(Cx(&1))
         else (b:num->complex) j`;
    `\s. (g:complex->complex) s -
         Cx(--(&1) pow k / &(FACT k)) * f(Cx(&1)) * e s`] THEN
  REWRITE_TAC[SUC_SUB1] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN ASM_REWRITE_TAC[ETA_AX] THEN
    REPEAT(MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
           ASM_REWRITE_TAC[HOLOMORPHIC_ON_CONST; ETA_AX]);
    ALL_TAC] THEN
  X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
  REWRITE_TAC[VSUM_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC k`; SUC_SUB1] THEN
  SUBGOAL_THEN
   `vsum(1..k) (\j. (if j = SUC k
                     then Cx(--(&1) pow k / &(FACT k)) * f(Cx(&1))
                     else b j) *
                    higher_complex_derivative (j - 1) riemann_zeta s) =
    vsum(1..k) (\j. b j *
                    higher_complex_derivative (j - 1) riemann_zeta s)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC VSUM_EQ_NUMSEG THEN
    SIMP_TAC[ARITH_RULE `j <= k ==> ~(j = SUC k)`];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `s:complex`)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP (COMPLEX_RING
   `a:complex = g + v ==> v = a - g`)) THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `Cx(--(&1) pow k / &(FACT k)) * Cx(--(&1) pow k * &(FACT k)) = Cx(&1)`
  MP_TAC THENL
   [REWRITE_TAC[GSYM CX_MUL; CX_INJ; REAL_ARITH
     `a / b * a * b = (a * a) * b / b`; GSYM REAL_POW_MUL] THEN
    SIMP_TAC[REAL_DIV_REFL; REAL_OF_NUM_EQ; FACT_NZ] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    REWRITE_TAC[REAL_POW_ONE; REAL_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((s - Cx(&1)) pow k = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_POW_EQ_0; COMPLEX_SUB_0]; ALL_TAC] THEN
  UNDISCH_TAC `~(s = Cx(&1))` THEN REWRITE_TAC[GSYM ADD1; complex_pow] THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The pole of zeta^k, for k >= 1: there are b(0), ..., b(k - 1) and an      *)
(* entire function G with                                                    *)
(*   zeta(s)^k = G(s) + the sum of the b(j) zeta^(j)(s) over j < k           *)
(* for all s other than 1, and b(k - 1) = (-1)^(k-1) / (k - 1)!. This is     *)
(* PD_POLE_BY_ZETA_DERIVATIVES for f = Z^k, where Z = rh_zeta_continuation   *)
(* is entire (RH_PRIMES_ZETA_XI_HOLOMORPHIC of RH/rh_primes_zeta.ml),        *)
(* Z(s) = (s - 1) zeta(s) for s other than 1 (RH_PRIMES_ZETA_XI_EQ) and      *)
(* Z(1) = 1 (RH_PRIMES_ZETA_XI_ONE); the sum over 1..k is written over       *)
(* 0..k-1 (VSUM_OFFSET), which needs k >= 1.                                 *)
(* ------------------------------------------------------------------------- *)

let PD_POLAR_PART = prove
 (`!k. 1 <= k
       ==> ?b G. G holomorphic_on (:complex) /\
                 b(k - 1) = Cx(--(&1) pow (k - 1) / &(FACT(k - 1))) /\
                 (!s. ~(s = Cx(&1))
                      ==> riemann_zeta s pow k =
                          G s +
                          vsum(0..k-1)
                            (\j. b j * higher_complex_derivative j
                                         riemann_zeta s))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:num`; `\s. rh_zeta_continuation s pow k`]
    PD_POLE_BY_ZETA_DERIVATIVES) THEN
  SIMP_TAC[HOLOMORPHIC_ON_POW; RH_PRIMES_ZETA_XI_HOLOMORPHIC;
           RH_PRIMES_ZETA_XI_ONE; COMPLEX_POW_ONE; COMPLEX_MUL_RID;
           LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`b:num->complex`; `g:complex->complex`] THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`\j. (b:num->complex)(j + 1)`; `g:complex->complex`] THEN
  ASM_SIMP_TAC[SUB_ADD] THEN X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:complex`) THEN
  ASM_SIMP_TAC[RH_PRIMES_ZETA_XI_EQ] THEN
  SUBGOAL_THEN `1..k = 0+1..(k-1)+1` SUBST1_TAC THENL
   [ASM_SIMP_TAC[SUB_ADD; ADD_CLAUSES]; ALL_TAC] THEN
  REWRITE_TAC[VSUM_OFFSET; ADD_SUB; COMPLEX_POW_MUL] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `~((s - Cx(&1)) pow k = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_POW_EQ_0; COMPLEX_SUB_0]; ALL_TAC] THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The derivatives of zeta away from the pole: for e > 0 and d > 0 the       *)
(* j-th derivative is O((|t| + 2)^e) for Re s >= 1/2 + d and |s - 1| >= 1,   *)
(* with no condition on t = Im s.                                            *)
(*                                                                           *)
(* By ZH_XI_OVER_S_BOUND of Extras/zeta_halfplane.ml, with d / 2 for d,      *)
(* there is C with |Z(z) / z| <= C (|Im z| + 2)^e for Re z >= 1/2 + d / 2,   *)
(* where Z(z) = (z - 1) zeta(z) (RH_PRIMES_ZETA_XI_EQ). Let                  *)
(* r = min(d / 2, 1/2), and let Re s >= 1/2 + d and |s - 1| >= 1. The closed *)
(* disc of radius r about s does not contain 1, so that zeta is continuous   *)
(* on it and holomorphic inside. Let |s - z| = r. Then                       *)
(* Re z >= Re s - r >= 1/2 + d / 2, |Im z| <= |t| + 1/2, |z - 1| >= 1/2      *)
(* and |z| <= |z - 1| + 1 <= 3 |z - 1|; z is neither 0 nor 1, and            *)
(*   |zeta(z)| = (|z - 1| |zeta(z)| / |z|) (|z| / |z - 1|)                   *)
(*             <= C (|Im z| + 2)^e 3 <= 3 |C| 2^e (|t| + 2)^e,               *)
(* as |Im z| + 2 <= 2 (|t| + 2). Cauchy's inequality (CAUCHY_INEQUALITY of   *)
(* Multivariate/cauchy.ml) gives the bound                                   *)
(* j! (3 |C| 2^e (|t| + 2)^e) / r^j for the j-th derivative at s.            *)
(* ------------------------------------------------------------------------- *)

let PD_ZETA_DERIVATIVE_HALFPLANE = prove
 (`!j e d. &0 < e /\ &0 < d
           ==> ?B. !s. &1 / &2 + d <= Re s /\ &1 <= norm(s - Cx(&1))
                       ==> norm(higher_complex_derivative j riemann_zeta s)
                           <= B * (abs(Im s) + &2) rpow e`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`e:real`; `d / &2`] ZH_XI_OVER_S_BOUND) THEN
  ASM_REWRITE_TAC[REAL_HALF] THEN DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN
  ABBREV_TAC `r = min (d / &2) (&1 / &2)` THEN
  SUBGOAL_THEN `&0 < r /\ r <= d / &2 /\ r <= &1 / &2` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `&(FACT j) * (&3 * abs C * &2 rpow e) / r pow j` THEN
  X_GEN_TAC `s:complex` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`riemann_zeta`; `s:complex`; `r:real`;
    `&3 * abs C * &2 rpow e * (abs(Im s) + &2) rpow e`; `j:num`]
   CAUCHY_INEQUALITY) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC(REAL_ARITH `a = b ==> x <= a ==> x <= b`) THEN
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(Cx(&1) IN cball(s,r))` ASSUME_TAC THENL
   [REWRITE_TAC[IN_CBALL; dist] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[CONTINUOUS_ON_RIEMANN_ZETA];
    MATCH_MP_TAC HOLOMORPHIC_ON_RIEMANN_ZETA THEN
    ASM_MESON_TAC[BALL_SUBSET_CBALL; SUBSET];
    ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MP_TAC(SPEC `s - z:complex` COMPLEX_NORM_GE_RE_IM) THEN
  ASM_REWRITE_TAC[RE_SUB; IM_SUB] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `&1 / &2 <= norm(z - Cx(&1)) /\ norm z <= norm(z - Cx(&1)) + &1`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`norm(s - z:complex) = r`; `&1 <= norm(s - Cx(&1))`;
      `r <= &1 / &2`] THEN
    MP_TAC(ISPEC `&1` COMPLEX_NORM_CX) THEN CONV_TAC NORM_ARITH;
    ALL_TAC] THEN
  ASM_CASES_TAC `z = Cx(&1)` THENL
   [UNDISCH_TAC `&1 / &2 <= norm(z - Cx(&1))` THEN
    ASM_REWRITE_TAC[COMPLEX_SUB_REFL; COMPLEX_NORM_0] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `z = Cx(&0)` THENL
   [UNDISCH_TAC `abs(Re s - Re z) <= r` THEN ASM_REWRITE_TAC[RE_CX] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ANTS_TAC THENL
   [ASM_REAL_ARITH_TAC; DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
  ASM_SIMP_TAC[RH_PRIMES_ZETA_XI_EQ; COMPLEX_NORM_DIV; COMPLEX_NORM_MUL] THEN
  DISCH_TAC THEN
  TRANS_TAC REAL_LE_TRANS `(C * (abs(Im z) + &2) rpow e) * &3` THEN
  CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS
     `(norm(z - Cx(&1)) * norm(riemann_zeta z)) / norm(z:complex) *
      norm(z:complex) / norm(z - Cx(&1))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_EQ_IMP_LE THEN
      UNDISCH_TAC `&1 / &2 <= norm(z - Cx(&1))` THEN
      UNDISCH_TAC `~(z = Cx(&0))` THEN
      REWRITE_TAC[GSYM COMPLEX_NORM_ZERO] THEN CONV_TAC REAL_FIELD;
      MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_SIMP_TAC[REAL_LE_DIV; REAL_LE_MUL; NORM_POS_LE; REAL_LE_LDIV_EQ;
                   REAL_ARITH `&1 / &2 <= a ==> &0 < a`] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `abs c * wz <= abs c * y /\ c * wz <= abs c * wz
    ==> (c * wz) * &3 <= &3 * abs c * y`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN
    REWRITE_TAC[REAL_ABS_POS; GSYM RPOW_MUL] THEN
    MATCH_MP_TAC RPOW_LE2 THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_LE] THEN
    MATCH_MP_TAC RPOW_POS_LE THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The growth of the entire part: if G is entire and                         *)
(*   zeta(s)^k = G(s) + the sum of the b(j) zeta^(j)(s) over j in 0..k-1     *)
(* for all s other than 1, then for all e > 0 and d > 0 there is B with      *)
(* |G(s)| <= B (|t| + 2)^e in the whole half-plane Re s >= 1/2 + d.          *)
(*                                                                           *)
(* Let w = (|t| + 2)^e >= 1. By PD_ZETA_DERIVATIVE_HALFPLANE there are B(j)  *)
(* with |zeta^(j)(s)| <= B(j) w, and A with                                  *)
(* |zeta(s)| <= A (|t| + 2)^(e / (k + 1)), for Re s >= 1/2 + d and           *)
(* |s - 1| >= 1; and G is bounded on the closed disc |s - 1| <= 1, which     *)
(* is compact, by a constant M > 0. Let Re s >= 1/2 + d. If |s - 1| >= 1,    *)
(* then s is not 1, and G(s) = zeta(s)^k - the sum, where                    *)
(*   |zeta(s)|^k <= |A|^k ((|t| + 2)^(e / (k + 1)))^k                        *)
(*              <= |A|^k ((|t| + 2)^(e / (k + 1)))^(k + 1) = |A|^k w         *)
(* (the power with the exponent e / (k + 1) is at least 1), and the sum is   *)
(* at most the sum of the |b(j)| |B(j)| times w in modulus. If               *)
(* |s - 1| < 1, then |G(s)| <= M <= M w. So the constant                     *)
(* |A|^k + the sum of the |b(j)| |B(j)| + M serves.                          *)
(* ------------------------------------------------------------------------- *)

let PD_POLAR_GROWTH = prove
 (`!k b G. G holomorphic_on (:complex) /\
           (!s. ~(s = Cx(&1))
                ==> riemann_zeta s pow k =
                    G s +
                    vsum(0..k-1)
                      (\j. b j * higher_complex_derivative j
                                   riemann_zeta s))
           ==> !e d. &0 < e /\ &0 < d
                     ==> ?B. !s. &1 / &2 + d <= Re s
                                 ==> norm(G s)
                                     <= B * (abs(Im s) + &2) rpow e`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eq")) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(GEN `j:num` (SPECL [`j:num`; `e:real`; `d:real`]
    PD_ZETA_DERIVATIVE_HALFPLANE)) THEN
  ASM_REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:num->real` (LABEL_TAC "der")) THEN
  MP_TAC(SPECL [`0`; `e / &(k + 1)`; `d:real`]
    PD_ZETA_DERIVATIVE_HALFPLANE) THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_OF_NUM_LT; ARITH_RULE `0 < k + 1`;
               higher_complex_derivative] THEN
  DISCH_THEN(X_CHOOSE_THEN `A:real` (LABEL_TAC "zet")) THEN
  SUBGOAL_THEN `bounded(IMAGE (G:complex->complex) (cball(Cx(&1),&1)))`
  MP_TAC THENL
   [MATCH_MP_TAC COMPACT_IMP_BOUNDED THEN
    MATCH_MP_TAC COMPACT_CONTINUOUS_IMAGE THEN REWRITE_TAC[COMPACT_CBALL] THEN
    ASM_MESON_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON; CONTINUOUS_ON_SUBSET;
                  SUBSET_UNIV];
    REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE; IN_CBALL; dist] THEN
    DISCH_THEN(X_CHOOSE_THEN `M:real`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cpt")))] THEN
  EXISTS_TAC
   `abs A pow k + sum(0..k-1) (\j. norm((b:num->complex) j) * abs(B j)) +
    M` THEN
  X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
  ABBREV_TAC `w = (abs(Im s) + &2) rpow e` THEN
  SUBGOAL_THEN `&1 <= w` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN MATCH_MP_TAC RPOW_LE_1 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= sum(0..k-1) (\j. norm((b:num->complex) j) * abs(B j)) /\
    &0 <= abs A pow k`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[SUM_POS_LE_NUMSEG; REAL_LE_MUL; NORM_POS_LE; REAL_ABS_POS;
             REAL_POW_LE];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ADD_RDISTRIB] THEN
  ASM_CASES_TAC `&1 <= norm(s - Cx(&1))` THENL
   [ALL_TAC;
    REMOVE_THEN "cpt" (MP_TAC o SPEC `s:complex`) THEN ANTS_TAC THENL
     [ONCE_REWRITE_TAC[NORM_SUB] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH
     `&0 <= a /\ &0 <= b /\ m <= c ==> x <= m ==> x <= a + b + c`) THEN
    ASM_SIMP_TAC[REAL_LE_MUL; REAL_ARITH `&1 <= w ==> &0 <= w`] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC] THEN
  ASM_CASES_TAC `s = Cx(&1)` THENL
   [UNDISCH_TAC `&1 <= norm(s - Cx(&1))` THEN
    ASM_REWRITE_TAC[COMPLEX_SUB_REFL; COMPLEX_NORM_0] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "eq" (MP_TAC o SPEC `s:complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP (COMPLEX_RING
   `z:complex = g + v ==> g = z - v`)) THEN
  MATCH_MP_TAC(NORM_ARITH
   `norm(a:complex) <= x /\ norm(v:complex) <= y /\ &0 <= m
    ==> norm(a - v) <= x + y + m`) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[COMPLEX_NORM_POW] THEN
    TRANS_TAC REAL_LE_TRANS
     `(abs A * (abs(Im s) + &2) rpow (e / &(k + 1))) pow k` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[NORM_POS_LE] THEN
      REMOVE_THEN "zet" (MP_TAC o SPEC `s:complex`) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REAL_ARITH
       `a * v <= abs a * v ==> x <= a * v ==> x <= abs a * v`) THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_LE] THEN
      MATCH_MP_TAC RPOW_POS_LE THEN REAL_ARITH_TAC;
      REWRITE_TAC[REAL_POW_MUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REWRITE_TAC[] THEN
      TRANS_TAC REAL_LE_TRANS
       `((abs(Im s) + &2) rpow (e / &(k + 1))) pow (k + 1)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_MONO THEN REWRITE_TAC[LE_ADD] THEN
        MATCH_MP_TAC RPOW_LE_1 THEN
        ASM_SIMP_TAC[REAL_LE_DIV; REAL_POS; REAL_LT_IMP_LE] THEN
        REAL_ARITH_TAC;
        EXPAND_TAC "w" THEN REWRITE_TAC[GSYM RPOW_POW] THEN
        SIMP_TAC[RPOW_RPOW; REAL_ARITH `&0 <= abs x + &2`] THEN
        SIMP_TAC[REAL_DIV_RMUL; REAL_OF_NUM_EQ; ADD_EQ_0; ARITH] THEN
        REWRITE_TAC[REAL_LE_REFL]]];
    REWRITE_TAC[GSYM SUM_RMUL] THEN MATCH_MP_TAC VSUM_NORM_LE THEN
    REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; COMPLEX_NORM_MUL;
                GSYM REAL_MUL_ASSOC] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    REWRITE_TAC[NORM_POS_LE] THEN
    REMOVE_THEN "der" (MP_TAC o SPECL [`j:num`; `s:complex`]) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH
     `b * w <= abs b * w ==> x <= b * w ==> x <= abs b * w`) THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_LE] THEN
    ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC]);;

prioritize_real();;
prioritize_num();;
