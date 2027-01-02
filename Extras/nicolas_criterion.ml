(* ========================================================================= *)
(* Nicolas's criterion in the direction from the Riemann hypothesis: for all *)
(* large x, exp(gamma) log theta(x) is less than the product of              *)
(* 1 / (1 - 1/p) over the primes p <= x, where gamma is Euler's constant and *)
(* theta(x) the sum of log p over these primes; and                          *)
(* N / phi(N) > exp(gamma) log log N for the product N of the primes up to   *)
(* n, for all large n.                                                       *)
(*                                                                           *)
(*   NICOLAS_INEQUALITY                                                      *)
(*     |- ?X. !x. X <= x                                                     *)
(*                ==> exp(euler_mascheroni) *                                *)
(*                    log(sum {p | prime p /\ &p <= x} (\p. log(&p)))        *)
(*                    < product {p | prime p /\ &p <= x}                     *)
(*                              (\p. inv(&1 - inv(&p)))                      *)
(*   NICOLAS_PRIMORIAL                                                       *)
(*     |- ?n0. !n. n0 <= n                                                   *)
(*                 ==> exp(euler_mascheroni) *                               *)
(*                     log(log(&(nproduct {p | prime p /\ p <= n}            *)
(*                                        (\p. p))))                         *)
(*                     < &(nproduct {p | prime p /\ p <= n} (\p. p)) /       *)
(*                       &(phi(nproduct {p | prime p /\ p <= n} (\p. p)))    *)
(*                                                                           *)
(* In the usual notation, with p running over the primes and                 *)
(* gamma = 0.5772... Euler's constant: for all large real x                  *)
(*   exp(gamma) log theta(x) < the product of 1 / (1 - 1/p) over p <= x,     *)
(* and for all large natural numbers n, with N the product of the primes     *)
(* p <= n and phi Euler's function,                                          *)
(*   N / phi(N) > exp(gamma) log log N.                                      *)
(* The second statement is the first at x = n: log N is theta(n), and        *)
(* N / phi(N) is the product of the 1 / (1 - 1/p) over the primes p <= n.    *)
(* The numbers N are the primorials N_k = p_1 ... p_k, the products of the   *)
(* first k primes: N is N_k for the n from p_k up to the next prime. The     *)
(* primorials are the numbers at which n / phi(n) is largest for their size  *)
(* (the lower limit of phi(n) log log n / n is exp(-gamma) by the theorem of *)
(* E. Landau, LANDAU_TOTIENT of Extras/landau_gronwall.ml). By Mertens's     *)
(* third theorem the product of the 1 / (1 - 1/p) over p <= x is asymptotic  *)
(* to exp(gamma) log x (MERTENS_THIRD of Extras/mertens_third.ml), and       *)
(* log theta(x) is asymptotic to log x. The statements here say which of the *)
(* two sides is the larger one, from some x on.                              *)
(*                                                                           *)
(* This is the criterion of J.-L. Nicolas for the Riemann hypothesis, in the *)
(* direction from the hypothesis (see J.-L. Nicolas, "Petites valeurs de la  *)
(* fonction d'Euler", Journal of Number Theory 17 (1983), 375-388).          *)
(* Nicolas's theorem is an equivalence of the inequality at the primorials   *)
(* with the Riemann hypothesis. The Riemann hypothesis is a theorem of this  *)
(* repository (RH_MAIN_RIEMANN_HYPOTHESIS, RH/riemann_hypothesis.ml), so the *)
(* statements have no hypothesis; it enters through VON_KOCH_THETA,          *)
(* RH_MERTENS_SECOND, EXPLICIT_FORMULA_CUT and ZIS_PARTIAL_SUMS_BOUND, which *)
(* are cited below. What is proved here is the inequality for all large x    *)
(* and all large n: the numbers X and n0 are only said to exist, and the x   *)
(* and n below them are not covered. NOT proved here: the inequality at      *)
(* every primorial (that needs an explicit constant in every error term and  *)
(* a computation for the small ones); the converse, that the inequality      *)
(* implies the hypothesis; and the inequality of G. Robin (1984),            *)
(* sigma(n) < exp(gamma) n log log n, for the sum of the divisors            *)
(* (Extras/landau_gronwall.ml has the theorem of T. H. Gronwall on its upper *)
(* limit). In the statements:                                                *)
(*                                                                           *)
(* - x is a real number, n a natural number, and & embeds the natural        *)
(*   numbers in the real numbers. The sum and the products are over the      *)
(*   primes p <= x, or p <= n, which are finitely many                       *)
(*   (FINITE_PRIMES_LE_REAL of Sieve/primes.ml of HOL Light).                *)
(* - euler_mascheroni is Euler's constant of Multivariate/gamma.ml, and      *)
(*   exp(gamma) = 1.7810...                                                  *)
(* - nproduct {p | prime p /\ p <= n} (\p. p) is the product of the primes   *)
(*   up to n, a natural number, and phi is Euler's function of               *)
(*   Library/pocklington.ml: phi(N) is the number of the m from 1 to N that  *)
(*   are coprime to N.                                                       *)
(* - log is the natural logarithm. For x >= 3 the number theta(x) is at      *)
(*   least log 3 > 1, so that log theta(x) is positive; the statements are   *)
(*   about large x and n, where every logarithm is that of a number > 1.     *)
(*                                                                           *)
(* The route. Write U(x), S(x) and T(x) for the sums of -log(1 - 1/p), of    *)
(* 1/p and of -log(1 - 1/p) - 1/p over the primes p <= x, so that U = S + T  *)
(* and the product of the 1 / (1 - 1/p) is exp(U(x)); write                  *)
(* R(t) = theta(t) - t, and                                                  *)
(*   K(x) = U(x) - log log theta(x) - gamma.                                 *)
(* The claim is K(x) > 0. Let w(t) = (1 + log t) / (t log t)^2, which is     *)
(* minus the derivative of 1 / (t log t), let I(x) be the integral of        *)
(* (t - theta(t)) w(t) over the interval [x, x^2], and let                   *)
(* beta = 2 + gamma - log(4 pi) = 0.0461..., the sum of the 1 / |rho|^2 over *)
(* the zeros rho of the zeta function (ZETA_ZEROS_INVERSE_SQUARES of         *)
(* Extras/zeta_zeros_inverse_squares.ml). An ordinate is a real number g     *)
(* with zeta(1/2 + i g) = 0, rho = 1/2 + i g, and m(g) is the order of that  *)
(* zero.                                                                     *)
(* - The Mertens side: K(x) >= I(x) - C log(x) / x for x >= 3                *)
(*   (NICOLAS_MERTENS_SIDE). Partial summation against R with the weight     *)
(*   1 / (t log t) on [x,y] (RMT_PARTIAL_SUMMATION of                        *)
(*   Extras/mertens_theorems.ml) is the identity                             *)
(*     S(x) - log log x = I + (S(y) - log log y) - R(y) / (y log y)          *)
(*                          + R(x) / (x log x),                              *)
(*   where I is the integral of (t - theta(t)) w(t) over [x,y]               *)
(*   (NICOLAS_PARTIAL_SUMMATION). Now (S(y) - log log y) + T(x) is gamma up  *)
(*   to C log(y) / sqrt(y) + D / x (NICOLAS_MERTENS_CONSTANT: Mertens's      *)
(*   second theorem with its constant, RH_MERTENS_SECOND of                  *)
(*   Extras/mertens_constant.ml, and the tail of T, RMT_LOG_SERIES of        *)
(*   Extras/mertens_third.ml), and R(y) / (y log y) is at most               *)
(*   C log(y) / sqrt(y) by von Koch's bound (VON_KOCH_THETA of               *)
(*   Extras/von_koch.ml); at y = x^2 these are at most C log(x) / x. Last,   *)
(*   log b <= log a + (b - a) / a for a, b > 0 (NICOLAS_LOG_TANGENT), twice: *)
(*   log log theta(x) <= log log x + R(x) / (x log x), for theta(x) > 1      *)
(*   (NICOLAS_THETA_GT_1: x >= 3). This inequality goes in the right         *)
(*   direction, so that no square of theta(x) - x is met.                    *)
(* - The lower bound for t - theta(t) (NICOLAS_THETA_LOWER). Let psi(t) be   *)
(*   the sum of the von Mangoldt function over the n <= t. The squares of    *)
(*   the primes give psi(t) >= theta(t) + theta(sqrt t)                      *)
(*   (NICOLAS_PSI_THETA_SQRT), and                                           *)
(*   theta(sqrt t) >= sqrt(t) - K sqrt(t) / log^2 t for t >= 2 by von Koch's *)
(*   bound at sqrt t (NICOLAS_THETA_SQRT). By the explicit formula with the  *)
(*   zeros up to the height x^2 (EXPLICIT_FORMULA_CUT of                     *)
(*   Extras/explicit_formula.ml), for x <= t <= x^2 the number t - psi(t) is *)
(*   the real part of the sum of the m(g) t^rho / rho over the ordinates g   *)
(*   with |g| <= x^2, up to E log^2 x. So for these t                        *)
(*     t - theta(t) >= Re(the sum of the m(g) t^rho / rho)                   *)
(*                     + sqrt(t) - K sqrt(t) / log^2 t - E log^2 x.          *)
(* - One zero (NICOLAS_POWER_INTEGRAL).                                      *)
(*   u(t) = t^2 w(t) = (1 + log t) / log^2 t is positive and decreases for   *)
(*   t >= 2 (NICOLAS_WEIGHT_MONO), and                                       *)
(*   Re(t^rho / rho) w(t) = u(t) Re(t^(rho - 2) / rho)                       *)
(*   (NICOLAS_POWER_WEIGHT). The integral of Re(t^(rho - 2) / rho) over an   *)
(*   interval [a,b] with a >= x is at most 2 / (sqrt(x) |rho|^2) in absolute *)
(*   value, as |rho - 1| = |rho| (CM_POWER_MEAN_INTEGRAL of                  *)
(*   Extras/zero_pair_sums.ml; NICOLAS_POWER_BOUND). By the second mean      *)
(*   value theorem (REAL_SECOND_MEAN_VALUE_THEOREM_FULL of                   *)
(*   Multivariate/realanalysis.ml), for 2 <= x <= y                          *)
(*     |the integral of Re(t^rho / rho) w(t) over [x,y]|                     *)
(*       <= 4 u(x) / (sqrt(x) |rho|^2).                                      *)
(*   The bound does not depend on y. Summed over finitely many zeros with    *)
(*   their orders it is 4 u(x) / sqrt(x) times the sum of the m(g) / |rho|^2 *)
(*   (NICOLAS_POWER_SUM), and the sums of the m(g) / |rho|^2 over the        *)
(*   ordinates up to any height are at most beta (ZIS_PARTIAL_SUMS_BOUND of  *)
(*   Extras/zeta_zeros_inverse_squares.ml).                                  *)
(* - The main term. With L = log x, a = (1 + 4 K) / L^2 and b = E L^2 the    *)
(*   function                                                                *)
(*     G(t) = -2 / (sqrt(t) log t) + 2 a / sqrt(t) + b / (t log t)           *)
(*   has at every t in [x, x^2] a derivative that is at most                 *)
(*   (sqrt(t) - K sqrt(t) / log^2 t - b) w(t) (NICOLAS_COMPARISON), and      *)
(*   G(x^2) - G(x) is 2 / (sqrt(x) L) up to terms of the size                *)
(*   1 / (sqrt(x) L^2), as L <= 2 sqrt(x) and L^3 <= 216 sqrt(x)             *)
(*   (LOG_POW_LE_SQRT of Sieve/nt.ml).                                       *)
(* - The integral: I(x) >= (2 - 4 beta - C / log x) / (sqrt(x) log x) for    *)
(*   x >= 2 (NICOLAS_THETA_INTEGRAL). By the last three items                *)
(*   (t - theta(t)) w(t) is at least the sum over the zeros times w(t) plus  *)
(*   the derivative of G on [x, x^2], and the integrals compare in the same  *)
(*   way.                                                                    *)
(* - The sign: 4 beta < 2 (NICOLAS_NUMERICS), from log(4 pi) >= 43/17        *)
(*   (ZIS_LOG_4PI of Extras/zeta_zeros_inverse_squares.ml) and               *)
(*   EULER_MASCHERONI_APPROX_32. So K(x) sqrt(x) log x is at least           *)
(*   2 - 4 beta - C / log x, which is positive for large x: the 2 comes from *)
(*   the squares of the primes and 4 beta from the zeros. (The factor 4 is   *)
(*   what the second mean value theorem gives; no better constant is         *)
(*   needed.)                                                                *)
(* - The statements. exp(U(x)) is the product of the 1 / (1 - 1/p)           *)
(*   (MERTENS_PRODUCT_EXP of Extras/mertens_third.ml), and                   *)
(*   exp(log log theta(x)) = log theta(x): NICOLAS_INEQUALITY. For the       *)
(*   product N of the primes up to n, log N = theta(n) (LOG_PRODUCT), phi(N) *)
(*   is N times the product of 1 - 1/p over the primes that divide N         *)
(*   (PHI_PRODUCT_PRIMES of Sieve/brun_titchmarsh.ml), and these are the     *)
(*   primes up to n (PRIME_DIVIDES_NPRODUCT_PRIMES of Sieve/pairs_sieve.ml): *)
(*   NICOLAS_PRIMORIAL.                                                      *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   NICOLAS_WEIGHT_MONO        (1 + log t) / log^2 t is >= 0 and decreases  *)
(*                              for t >= 2                                   *)
(*   NICOLAS_POWER_BOUND        the integral of Re(t^(rho - 2) / rho) over   *)
(*                              [a,b], a >= x                                *)
(*   NICOLAS_POWER_WEIGHT       Re(t^rho / rho) w(t) through t^(rho - 2)     *)
(*   NICOLAS_POWER_INTEGRABLE   Re(t^rho / rho) w(t) is integrable on [x,y]  *)
(*   NICOLAS_POWER_INTEGRAL     its integral is at most                      *)
(*                              4 u(x) / (sqrt(x) |rho|^2)                   *)
(*   NICOLAS_POWER_SUM          the same for a finite sum over zeros         *)
(*   NICOLAS_PARTIAL_SUMMATION  the integral of (t - theta(t)) w(t) over     *)
(*                              [x,y]                                        *)
(*   NICOLAS_PSI_THETA_SQRT     psi(t) >= theta(t) + theta(sqrt t)           *)
(*   NICOLAS_THETA_SQRT         theta(sqrt t) >= sqrt(t)                     *)
(*                              - K sqrt(t) / log^2 t                        *)
(*   NICOLAS_THETA_LOWER        the lower bound for t - theta(t) on [x, x^2] *)
(*   NICOLAS_COMPARISON         the derivative of G                          *)
(*   NICOLAS_THETA_INTEGRAL     I(x) >= (2 - 4 beta - C / log x)             *)
(*                              / (sqrt(x) log x)                            *)
(*   NICOLAS_LOG_TANGENT        log b <= log a + (b - a) / a                 *)
(*   NICOLAS_MERTENS_CONSTANT   (S(y) - log log y) + T(x) is gamma up to     *)
(*                              C log(y) / sqrt(y) + D / x                   *)
(*   NICOLAS_THETA_GT_1         theta(x) > 1 for x >= 3                      *)
(*   NICOLAS_MERTENS_SIDE       K(x) >= I(x) - C log(x) / x                  *)
(*   NICOLAS_NUMERICS           4 beta < 2                                   *)
(*                                                                           *)
(* Needs: Extras/mertens_constant.ml (RH_MERTENS_SECOND),                    *)
(* Extras/mertens_theorems.ml (RMT_PARTIAL_SUMMATION),                       *)
(* Extras/explicit_formula.ml (EXPLICIT_FORMULA_CUT),                        *)
(* Extras/zeta_zeros_inverse_squares.ml (ZIS_PARTIAL_SUMS_BOUND,             *)
(* ZIS_LOG_4PI), Extras/von_koch.ml (VON_KOCH_THETA),                        *)
(* Extras/von_koch_contour.ml (VK_EXP_HALF_LOG), Extras/zero_pair_sums.ml    *)
(* (CM_POWER_MEAN_INTEGRAL, CM_ORDINATES_FINITE) and Extras/mertens_third.ml *)
(* (RMT_LOG_SERIES, RMT_LOG_SQRT, MERTENS_PRODUCT_EXP,                       *)
(* MERTENS_FINITE_PRIMES_LE). Of HOL Light: Sieve/brun_titchmarsh.ml         *)
(* (PHI_PRODUCT_PRIMES) and, through it, Sieve/pairs_sieve.ml                *)
(* (PRIME_DIVIDES_NPRODUCT_PRIMES), which the files above do not read;       *)
(* Sieve/primes.ml (FINITE_PRIMES_LE_REAL), Sieve/nt.ml (LOG_POW_LE_SQRT,    *)
(* FINITE_NUM_RANGE_LE, LOG_2_UPPER, LOG_3_LOWER), Examples/mangoldt.ml      *)
(* (mangoldt, MANGOLDT_PRIMEPOW, MANGOLDT_POS_LE), Library/pocklington.ml    *)
(* (phi, PRIME_CONV), Library/prime.ml (PRIME_EXP, PRIME_IMP_NZ, PRIME_GE_2, *)
(* PRIME_0), Library/products.ml (PRODUCT_INV, REAL_OF_NUM_NPRODUCT,         *)
(* NPRODUCT_EQ_0, PRODUCT_POS_LT), Multivariate/gamma.ml (euler_mascheroni,  *)
(* EULER_MASCHERONI_APPROX_32), Multivariate/realanalysis.ml (the integral   *)
(* and the derivative of real functions:                                     *)
(* REAL_SECOND_MEAN_VALUE_THEOREM_FULL, REAL_INTEGRABLE_DECREASING_PRODUCT,  *)
(* REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS, HAS_REAL_INTEGRAL_LE,               *)
(* REAL_INTEGRAL_SUM, REAL_DIFF_TAC; the limits with REALLIM_UNIQUE and      *)
(* REALLIM_NULL_COMPARISON) and Multivariate/transcendentals.ml (log, exp,   *)
(* cpow with NORM_CPOW_REAL, CPOW_SUB and CPOW_N, LOG_LE_STRONG,             *)
(* LOG_MONO_LE_IMP, LOG_POW, LOG_MUL, LOG_PRODUCT); and of the files that    *)
(* these read, Multivariate/complex_algebra.ml (RE_VSUM, RE_MUL_CX,          *)
(* RE_DIV_CX, COMPLEX_NORM_GE_RE_IM), Multivariate/metric.ml (sequentially,  *)
(* EVENTUALLY_SEQUENTIALLY) and Multivariate/misc.ml (IN_REAL_INTERVAL).     *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/mertens_constant.ml";;
type_invention_error := false;;
needs "Extras/mertens_theorems.ml";;
type_invention_error := false;;
needs "Extras/explicit_formula.ml";;
type_invention_error := false;;
needs "Extras/zeta_zeros_inverse_squares.ml";;
type_invention_error := false;;
needs "Extras/von_koch.ml";;
type_invention_error := false;;
needs "Extras/von_koch_contour.ml";;
type_invention_error := false;;
needs "Extras/zero_pair_sums.ml";;
type_invention_error := false;;
needs "Extras/mertens_third.ml";;
type_invention_error := false;;
needs "Examples/mangoldt.ml";;
type_invention_error := false;;
needs "Library/prime.ml";;
type_invention_error := false;;
needs "Library/products.ml";;
type_invention_error := false;;
needs "Library/pocklington.ml";;
type_invention_error := false;;
needs "Multivariate/transcendentals.ml";;
type_invention_error := false;;
needs "Multivariate/realanalysis.ml";;
type_invention_error := false;;
needs "Multivariate/gamma.ml";;
type_invention_error := false;;
needs "Sieve/nt.ml";;
type_invention_error := false;;
needs "Sieve/primes.ml";;
type_invention_error := false;;
needs "Sieve/brun_titchmarsh.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* One zero against the weight. Below, rho = 1/2 + i g for a real number g,  *)
(* w(t) = (1 + log t) / (t log t)^2 and                                      *)
(* u(t) = t^2 w(t) = (1 + log t) / log^2 t.                                  *)
(*                                                                           *)
(* NICOLAS_WEIGHT_MONO: for 2 <= s <= t, 0 <= u(t) <= u(s). With l = log t,  *)
(* u(t) = 1/l^2 + 1/l, and 1/l is positive and decreases.                    *)
(*                                                                           *)
(* NICOLAS_POWER_BOUND: for 0 < x <= a <= b the function                     *)
(* Re(t^(rho - 2) / rho) is integrable over [a,b], and its integral is at    *)
(* most 2 / (sqrt(x) |rho|^2) in absolute value. By CM_POWER_MEAN_INTEGRAL   *)
(* the integral is the real part of                                          *)
(* (b^(rho - 1) - a^(rho - 1)) / (rho (rho - 1)); here |rho - 1| = |rho|, as *)
(* Re rho = 1/2, and |c^(rho - 1)| = 1 / sqrt c <= 1 / sqrt x for c >= x     *)
(* (NORM_CPOW_REAL, VK_EXP_HALF_LOG).                                        *)
(*                                                                           *)
(* NICOLAS_POWER_WEIGHT: for t > 0,                                          *)
(* Re(t^rho / rho) w(t) = u(t) Re(t^(rho - 2) / rho): t^(rho - 2) is         *)
(* t^rho / t^2 (CPOW_SUB, CPOW_N), and t^2 is real.                          *)
(*                                                                           *)
(* NICOLAS_POWER_INTEGRABLE: for 2 <= x <= y the function                    *)
(* Re(t^rho / rho) w(t) is integrable over [x,y]: it is the product of the   *)
(* integrable function Re(t^(rho - 2) / rho) and the decreasing function u   *)
(* (REAL_INTEGRABLE_DECREASING_PRODUCT).                                     *)
(*                                                                           *)
(* NICOLAS_POWER_INTEGRAL: for 2 <= x <= y the integral of                   *)
(* Re(t^rho / rho) w(t) over [x,y] is at most 4 u(x) / (sqrt(x) |rho|^2) in  *)
(* absolute value. The second mean value theorem for                         *)
(* f(t) = Re(t^(rho - 2) / rho) and the increasing function -u gives a c in  *)
(* [x,y] such that the integral of u f over [x,y] is u(x) times the integral *)
(* of f over [x,c] plus u(y) times that over [c,y]; each of the two          *)
(* integrals of f is at most 2 / (sqrt(x) |rho|^2) by NICOLAS_POWER_BOUND,   *)
(* and 0 <= u(y) <= u(x).                                                    *)
(*                                                                           *)
(* NICOLAS_POWER_SUM: let Z be a finite set of real numbers and              *)
(* m(g) >= 0 for g in Z, let the sum of the m(g) / |rho|^2 over Z be at most *)
(* b, and let 2 <= x <= y. Then the real part of the sum of the              *)
(* m(g) t^rho / rho over Z, times w(t), is integrable over [x,y], and its    *)
(* integral is at most 4 u(x) b / sqrt(x) in absolute value. The real part   *)
(* of the sum is the sum of the m(g) Re(t^rho / rho) (RE_VSUM), the integral *)
(* of a finite sum is the sum of the integrals (REAL_INTEGRAL_SUM), and each *)
(* of them is bounded by NICOLAS_POWER_INTEGRAL.                             *)
(* ------------------------------------------------------------------------- *)

let NICOLAS_WEIGHT_MONO = prove
 (`!s t. &2 <= s /\ s <= t
         ==> &0 <= (&1 + log t) / log t pow 2 /\
             (&1 + log t) / log t pow 2 <= (&1 + log s) / log s pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < log s /\ log s <= log t` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC LOG_POS_LT; MATCH_MP_TAC LOG_MONO_LE_IMP] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!l. &0 < l ==> (&1 + l) / l pow 2 = inv l pow 2 + inv l`
   (fun th -> ASM_SIMP_TAC[th; REAL_ARITH `&0 < a /\ a <= b ==> &0 < b`])
  THENL [CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= inv(log t) /\ inv(log t) <= inv(log s)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_ADD THEN ASM_REWRITE_TAC[REAL_LE_POW_2];
    MATCH_MP_TAC REAL_LE_ADD2 THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[]]);;

let NICOLAS_POWER_BOUND = prove
 (`!g x a b.
        &0 < x /\ x <= a /\ a <= b
        ==> (\t. Re(inv(Cx(&1 / &2) + ii * Cx g) *
                    Cx t cpow ((Cx(&1 / &2) + ii * Cx g) - Cx(&2))))
            real_integrable_on real_interval[a,b] /\
            abs(real_integral (real_interval[a,b])
                  (\t. Re(inv(Cx(&1 / &2) + ii * Cx g) *
                          Cx t cpow ((Cx(&1 / &2) + ii * Cx g) - Cx(&2)))))
            <= &2 / (sqrt x * norm(Cx(&1 / &2) + ii * Cx g) pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `rho = Cx(&1 / &2) + ii * Cx g` THEN
  SUBGOAL_THEN
   `Re rho = &1 / &2 /\ norm((rho - Cx(&2)) + Cx(&1)) = norm(rho:complex)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "rho" THEN
    REWRITE_TAC[complex_norm; RE_ADD; RE_SUB; IM_ADD; IM_SUB; RE_CX; IM_CX;
                RE_MUL_II; IM_MUL_II] THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; AP_TERM_TAC THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < norm(rho:complex) /\ &0 < sqrt x` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT] THEN
    MP_TAC(SPEC `rho:complex` COMPLEX_NORM_GE_RE_IM) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`inv(rho:complex)`; `rho - Cx(&2)`; `a:real`; `b:real`]
    CM_POWER_MEAN_INTEGRAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM COMPLEX_NORM_ZERO] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_TAC THEN
  CONJ_TAC THENL [ASM_MESON_TAC[real_integrable_on]; ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
  W(MP_TAC o PART_MATCH lhand (CONJUNCT1(SPEC_ALL COMPLEX_NORM_GE_RE_IM)) o
    lhand o snd) THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_DIV; COMPLEX_NORM_INV] THEN
  SUBGOAL_THEN
   `!c. x <= c
        ==> norm(Cx c cpow ((rho - Cx(&2)) + Cx(&1))) <= inv(sqrt x)`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < c` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[NORM_CPOW_REAL; REAL_CX; RE_CX; RE_ADD; RE_SUB;
                 GSYM VK_EXP_HALF_LOG; GSYM REAL_EXP_NEG;
                 REAL_EXP_MONO_LE] THEN
    REWRITE_TAC[REAL_ARITH
     `(&1 / &2 - &2 + &1) * a <= --(&1 / &2 * b) <=> b <= a`] THEN
    MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `norm(Cx b cpow ((rho - Cx(&2)) + Cx(&1)) -
         Cx a cpow ((rho - Cx(&2)) + Cx(&1)))
    <= &2 * inv(sqrt x)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(NORM_ARITH
     `norm p <= e /\ norm q <= e ==> norm(p - q) <= &2 * e`) THEN
    CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&2 / (sqrt x * norm(rho:complex) pow 2) =
    inv(norm rho) * (&2 * inv(sqrt x)) / norm rho`
  SUBST1_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`&0 < sqrt x`; `&0 < norm(rho:complex)`] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE; REAL_LE_DIV2_EQ]);;

let NICOLAS_POWER_WEIGHT = prove
 (`!g t. &0 < t
         ==> Re(Cx t cpow (Cx(&1 / &2) + ii * Cx g) /
                (Cx(&1 / &2) + ii * Cx g)) *
             (&1 + log t) / (t * log t) pow 2 =
             (&1 + log t) / log t pow 2 *
             Re(inv(Cx(&1 / &2) + ii * Cx g) *
                Cx t cpow ((Cx(&1 / &2) + ii * Cx g) - Cx(&2)))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[CPOW_SUB; CPOW_N; CX_INJ; GSYM CX_POW; REAL_LT_IMP_NZ] THEN
  REWRITE_TAC[complex_div] THEN
  REWRITE_TAC[COMPLEX_RING `inv(r:complex) * z * c = (z * inv r) * c`] THEN
  REWRITE_TAC[GSYM complex_div; RE_DIV_CX] THEN
  REWRITE_TAC[real_div; REAL_POW_MUL; REAL_INV_MUL] THEN REAL_ARITH_TAC);;

let NICOLAS_POWER_INTEGRABLE = prove
 (`!g x y. &2 <= x /\ x <= y
           ==> (\t. Re(Cx t cpow (Cx(&1 / &2) + ii * Cx g) /
                       (Cx(&1 / &2) + ii * Cx g)) *
                    (&1 + log t) / (t * log t) pow 2)
               real_integrable_on real_interval[x,y]`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_EQ THEN
  EXISTS_TAC
   `\t. (&1 + log t) / log t pow 2 *
        Re(inv(Cx(&1 / &2) + ii * Cx g) *
           Cx t cpow ((Cx(&1 / &2) + ii * Cx g) - Cx(&2)))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC NICOLAS_POWER_WEIGHT THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\t. Re(inv(Cx(&1 / &2) + ii * Cx g) *
            Cx t cpow ((Cx(&1 / &2) + ii * Cx g) - Cx(&2)))`;
    `\t. (&1 + log t) / log t pow 2`; `x:real`; `y:real`]
   REAL_INTEGRABLE_DECREASING_PRODUCT) THEN
  REWRITE_TAC[IN_REAL_INTERVAL] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`g:real`; `x:real`; `x:real`; `y:real`]
      NICOLAS_POWER_BOUND) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`a:real`; `b:real`] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`a:real`; `b:real`] NICOLAS_WEIGHT_MONO) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]]]);;

let NICOLAS_POWER_INTEGRAL = prove
 (`!g x y. &2 <= x /\ x <= y
           ==> abs(real_integral (real_interval[x,y])
                     (\t. Re(Cx t cpow (Cx(&1 / &2) + ii * Cx g) /
                             (Cx(&1 / &2) + ii * Cx g)) *
                          (&1 + log t) / (t * log t) pow 2))
               <= &4 * (&1 + log x) / log x pow 2 /
                  (sqrt x * norm(Cx(&1 / &2) + ii * Cx g) pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `f = \t. Re(inv(Cx(&1 / &2) + ii * Cx g) *
               Cx t cpow ((Cx(&1 / &2) + ii * Cx g) - Cx(&2)))` THEN
  SUBGOAL_THEN
   `!a b. x <= a /\ a <= b
            ==> (f:real->real) real_integrable_on real_interval[a,b] /\
                abs(real_integral (real_interval[a,b]) f)
                <= &2 / (sqrt x * norm(Cx(&1 / &2) + ii * Cx g) pow 2)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN EXPAND_TAC "f" THEN
    MATCH_MP_TAC NICOLAS_POWER_BOUND THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f:real->real`; `\t. --((&1 + log t) / log t pow 2)`; `x:real`; `y:real`]
   REAL_SECOND_MEAN_VALUE_THEOREM_FULL) THEN
  ASM_SIMP_TAC[REAL_INTERVAL_EQ_EMPTY; REAL_NOT_LT; REAL_LE_REFL;
               IN_REAL_INTERVAL; REAL_LE_NEG2] THEN
  ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`a:real`; `b:real`] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`a:real`; `b:real`] NICOLAS_WEIGHT_MONO) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP HAS_REAL_INTEGRAL_NEG) THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT]
    HAS_REAL_INTEGRAL_EQ)) THEN
  DISCH_THEN(MP_TAC o SPEC
   `\t. Re(Cx t cpow (Cx(&1 / &2) + ii * Cx g) /
           (Cx(&1 / &2) + ii * Cx g)) *
        (&1 + log t) / (t * log t) pow 2`) THEN
  REWRITE_TAC[IN_REAL_INTERVAL] THEN ANTS_TAC THENL
   [X_GEN_TAC `t:real` THEN STRIP_TAC THEN EXPAND_TAC "f" THEN
    REWRITE_TAC[REAL_MUL_LNEG; REAL_NEG_NEG] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC NICOLAS_POWER_WEIGHT THEN ASM_REAL_ARITH_TAC;
    DISCH_THEN(SUBST1_TAC o MATCH_MP REAL_INTEGRAL_UNIQUE)] THEN
  MP_TAC(SPECL [`x:real`; `y:real`] NICOLAS_WEIGHT_MONO) THEN
  MP_TAC(SPECL [`x:real`; `x:real`] NICOLAS_WEIGHT_MONO) THEN
  FIRST_ASSUM(MP_TAC o SPECL [`x:real`; `c:real`]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`c:real`; `y:real`]) THEN
  ASM_REWRITE_TAC[REAL_LE_REFL] THEN
  SPEC_TAC(`real_integral (real_interval[c,y]) f`,`i2:real`) THEN
  SPEC_TAC(`real_integral (real_interval[x,c]) f`,`i1:real`) THEN
  REWRITE_TAC[REAL_ARITH `&4 * u / d = &2 * u * &2 / d`] THEN
  SPEC_TAC(`&2 / (sqrt x * norm(Cx(&1 / &2) + ii * Cx g) pow 2)`,
           `e:real`) THEN
  SPEC_TAC(`(&1 + log y) / log y pow 2`,`uy:real`) THEN
  SPEC_TAC(`(&1 + log x) / log x pow 2`,`ux:real`) THEN
  REPEAT GEN_TAC THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[REAL_ARITH `--(--ux * i1 + --uy * i2) = ux * i1 + uy * i2`] THEN
  MATCH_MP_TAC(REAL_ARITH
   `abs(ux * i1) <= ux * e /\ abs(uy * i2) <= ux * e
    ==> abs(ux * i1 + uy * i2) <= &2 * ux * e`) THEN
  REWRITE_TAC[REAL_ABS_MUL] THEN CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
  ASM_REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC);;

let NICOLAS_POWER_SUM = prove
 (`!m Z b x y.
        FINITE Z /\ (!g. g IN Z ==> &0 <= m g) /\
        sum Z (\g. m g / norm(Cx(&1 / &2) + ii * Cx g) pow 2) <= b /\
        &2 <= x /\ x <= y
        ==> (\t. Re(vsum Z (\g. Cx(m g) *
                                Cx t cpow (Cx(&1 / &2) + ii * Cx g) /
                                (Cx(&1 / &2) + ii * Cx g))) *
                 (&1 + log t) / (t * log t) pow 2)
            real_integrable_on real_interval[x,y] /\
            abs(real_integral (real_interval[x,y])
                  (\t. Re(vsum Z (\g. Cx(m g) *
                                      Cx t cpow (Cx(&1 / &2) + ii * Cx g) /
                                      (Cx(&1 / &2) + ii * Cx g))) *
                       (&1 + log t) / (t * log t) pow 2))
            <= &4 * (&1 + log x) / log x pow 2 / sqrt x * b`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC))) THEN
  ASM_SIMP_TAC[RE_VSUM; RE_MUL_CX; GSYM SUM_RMUL; GSYM REAL_MUL_ASSOC] THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRABLE_SUM THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_LMUL THEN
    MATCH_MP_TAC NICOLAS_POWER_INTEGRABLE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) REAL_INTEGRAL_SUM o
    rand o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC REAL_INTEGRABLE_LMUL THEN
    MATCH_MP_TAC NICOLAS_POWER_INTEGRABLE THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[REAL_INTEGRAL_LMUL; NICOLAS_POWER_INTEGRABLE] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(&1 + log x) / log x pow 2 / sqrt x` o
    MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT] REAL_LE_LMUL) o
    check (free_in `b:real` o concl)) THEN
  ANTS_TAC THENL
   [MP_TAC(SPECL [`x:real`; `x:real`] NICOLAS_WEIGHT_MONO) THEN
    ASM_REWRITE_TAC[REAL_LE_REFL] THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `a <= &4 * p ==> p <= q ==> a <= &4 * q`) THEN
  REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_ABS_LE THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:real` THEN DISCH_TAC THEN
  REWRITE_TAC[REAL_ABS_MUL] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 <= a ==> abs a = a`] THEN
  MP_TAC(SPECL [`g:real`; `x:real`; `y:real`] NICOLAS_POWER_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `(m:real->real) g` o
    MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT] REAL_LE_LMUL)) THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `b = c ==> a <= b ==> a <= c`) THEN
  REWRITE_TAC[real_div; REAL_INV_MUL] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Partial summation against theta with the weight 1 / (t log t).            *)
(*                                                                           *)
(* NICOLAS_PARTIAL_SUMMATION: for 2 <= x <= y the function                   *)
(* (t - theta(t)) w(t) has over [x,y] the integral                           *)
(*   R(y) / (y log y) - R(x) / (x log x)                                     *)
(*     - ((S(y) - log log y) - (S(x) - log log x)),                          *)
(* where R(t) = theta(t) - t and S is the sum of the 1/p. It is              *)
(* RMT_PARTIAL_SUMMATION for f(t) = 1 / (t log t), whose derivative is       *)
(* -w(t), and h(t) = log log t, whose derivative is f(t), on the half-line   *)
(* t >= 2; the sum of the log(p) f(p) is the sum of the 1/p.                 *)
(* ------------------------------------------------------------------------- *)

let NICOLAS_PARTIAL_SUMMATION = prove
 (`!x y. &2 <= x /\ x <= y
         ==> ((\t. (t - sum {p | prime p /\ &p <= t} (\p. log(&p))) *
                   (&1 + log t) / (t * log t) pow 2)
              has_real_integral
              ((sum {p | prime p /\ &p <= y} (\p. log(&p)) - y) /
               (y * log y) -
               (sum {p | prime p /\ &p <= x} (\p. log(&p)) - x) /
               (x * log x)) -
              ((sum {p | prime p /\ &p <= y} (\p. inv(&p)) - log(log y)) -
               (sum {p | prime p /\ &p <= x} (\p. inv(&p)) - log(log x))))
             (real_interval[x,y])`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\t. inv(t * log t)`; `\t. --(&1 + log t) / (t * log t) pow 2`;
    `\t. log(log t)`; `x:real`; `y:real`] RMT_PARTIAL_SUMMATION) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `t:real` THEN STRIP_TAC THEN
    MP_TAC(SPEC `t:real` RMT_LOG_SQRT) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
    CONJ_TAC THEN REAL_DIFF_TAC THEN
    ASM_SIMP_TAC[REAL_ENTIRE; REAL_LT_IMP_NZ] THEN
    MAP_EVERY UNDISCH_TAC [`&0 < t`; `&0 < log t`] THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. sum {p | prime p /\ &p <= z} (\p. log(&p) * inv(&p * log(&p))) =
        sum {p | prime p /\ &p <= z} (\p. inv(&p))`
   (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    SMT_TAC[LOG_POS_LT; PRIME_GE_2; REAL_OF_NUM_LE;
            REAL_FIELD `&0 < l ==> l * inv(p * l) = inv p`];
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[]
   `f = g /\ i = j
    ==> (f has_real_integral i) s ==> (g has_real_integral j) s`) THEN
  REWRITE_TAC[FUN_EQ_THM; real_div] THEN CONJ_TAC THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The lower bound for t - theta(t). psi(t) is the sum of mangoldt over the  *)
(* n with 1 <= n <= t.                                                       *)
(*                                                                           *)
(* NICOLAS_PSI_THETA_SQRT: for t >= 0, theta(t) + theta(sqrt t) <= psi(t).   *)
(* The primes p <= t and the squares p^2 of the primes p <= sqrt t are two   *)
(* disjoint sets of numbers n with 1 <= n <= t (PRIME_EXP: a square is no    *)
(* prime), mangoldt is log p at p and at p^2 (MANGOLDT_PRIMEPOW) and is not  *)
(* negative elsewhere (MANGOLDT_POS_LE).                                     *)
(*                                                                           *)
(* NICOLAS_THETA_SQRT: there is a K >= 0 with                                *)
(* theta(sqrt t) >= sqrt(t) - K sqrt(t) / log^2 t for t >= 2. Let s = sqrt t *)
(* and m = log s, so that log t = 2 m, and let C be the constant of          *)
(* VON_KOCH_THETA; K = 16384 |C| + 2. If s >= 2, then                        *)
(* theta(s) >= s - C sqrt(s) m^2, and C sqrt(s) m^2 <= K s / (2 m)^2, as     *)
(* m^4 <= 4096 sqrt(s) (LOG_POW_LE_SQRT). If s < 2, then theta(s) >= 0 and   *)
(* (2 m)^2 <= (2 log 2)^2 <= 2 <= K (LOG_2_UPPER), so that                   *)
(* s - K s / (2 m)^2 <= 0.                                                   *)
(*                                                                           *)
(* NICOLAS_THETA_LOWER: there are K >= 0 and E >= 0 such that for 2 <= x and *)
(* x <= t <= x^2                                                             *)
(*   Re(the sum of the m(g) t^rho / rho over the ordinates g, |g| <= x^2)    *)
(*     + sqrt(t) - K sqrt(t) / log^2 t - E log^2 x <= t - theta(t).          *)
(* EXPLICIT_FORMULA_CUT at the point t and the height x^2 bounds             *)
(* psi(t) - t + Re(the sum) by A (t / x^2 + 1) log^2(t x^2), where           *)
(* t / x^2 + 1 <= 2 and 0 <= log(t x^2) <= 4 log x: E = 32 |A|. Then the two *)
(* lemmas before.                                                            *)
(* ------------------------------------------------------------------------- *)

let NICOLAS_PSI_THETA_SQRT = prove
 (`!t. &0 <= t
       ==> sum {p | prime p /\ &p <= t} (\p. log(&p)) +
           sum {p | prime p /\ &p <= sqrt t} (\p. log(&p))
           <= sum {n | 1 <= n /\ &n <= t} mangoldt`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`{p | prime p /\ &p <= t} UNION
     IMAGE (\p. p EXP 2) {p | prime p /\ &p <= sqrt t}`;
    `{n | 1 <= n /\ &n <= t}`; `mangoldt`] SUM_SUBSET_SIMPLE) THEN
  REWRITE_TAC[MANGOLDT_POS_LE; FINITE_NUM_RANGE_LE] THEN ANTS_TAC THENL
   [REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    SIMP_TAC[PRIME_IMP_NZ; LE_1; EXP_EQ_0] THEN
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_POW] THEN
    TRANS_TAC REAL_LE_TRANS `sqrt t pow 2` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[REAL_POS];
      ASM_SIMP_TAC[SQRT_POW_2; REAL_LE_REFL]];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `a = b ==> b <= c ==> a <= c`) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_UNION o rand o snd) THEN
  ANTS_TAC THENL
   [SIMP_TAC[FINITE_PRIMES_LE_REAL; FINITE_IMAGE] THEN
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY; IN_IMAGE;
                IN_ELIM_THM] THEN
    MESON_TAC[PRIME_EXP; ARITH_RULE `~(2 = 1)`];
    DISCH_THEN SUBST1_TAC] THEN
  BINOP_TAC THENL
   [MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MESON_TAC[MANGOLDT_PRIMEPOW; EXP_1; LE_REFL];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_IMAGE o rand o snd) THEN
  REWRITE_TAC[EXP_MONO_EQ; ARITH_EQ] THEN ANTS_TAC THENL
   [MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC SUM_EQ THEN
  SIMP_TAC[IN_ELIM_THM; o_THM; MANGOLDT_PRIMEPOW; ARITH]);;

let NICOLAS_THETA_SQRT = prove
 (`?K. &0 <= K /\
       !t. &2 <= t
           ==> sqrt t - K * sqrt t / log t pow 2
               <= sum {p | prime p /\ &p <= sqrt t} (\p. log(&p))`,
  X_CHOOSE_TAC `C:real` VON_KOCH_THETA THEN
  EXISTS_TAC `&16384 * abs C + &2` THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  MP_TAC(SPEC `t:real` RMT_LOG_SQRT) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `s = sqrt t` THEN STRIP_TAC THEN
  UNDISCH_THEN `s pow 2 = t` (SUBST_ALL_TAC o SYM) THEN
  SUBGOAL_THEN `log(s pow 2) = &2 * log s` SUBST_ALL_TAC THENL
   [ASM_SIMP_TAC[LOG_POW]; ALL_TAC] THEN
  ABBREV_TAC `m = log s` THEN
  SUBGOAL_THEN `&0 < (&2 * m) pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `&2 <= s` THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `s:real` o check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `s:real` RMT_LOG_SQRT) THEN ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `r = sqrt s` THEN STRIP_TAC THEN
    UNDISCH_THEN `r pow 2 = s` (SUBST_ALL_TAC o SYM) THEN
    MP_TAC(SPECL [`4`; `r pow 2`] LOG_POW_LE_SQRT) THEN
    ASM_SIMP_TAC[POW_2_SQRT; REAL_LT_IMP_LE] THEN
    CONV_TAC(LAND_CONV REAL_RAT_REDUCE_CONV) THEN DISCH_TAC THEN
    MATCH_MP_TAC(REAL_ARITH
     `c * a <= b ==> abs(th - s) <= c * a ==> s - b <= th`) THEN
    REWRITE_TAC[REAL_ARITH `K * s / d = (K * s) / d`] THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
    SUBGOAL_THEN
     `(abs C * r) * m pow 4 <= (abs C * r) * &4096 * r /\
      C * r * m pow 4 <= abs C * r * m pow 4`
    MP_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_LE] THEN
        MATCH_MP_TAC REAL_LE_MUL THEN
        ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE]];
      ALL_TAC] THEN
    MP_TAC(SPEC `r:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= th /\ s <= b ==> s - b <= th`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_POS_LE THEN REWRITE_TAC[FINITE_PRIMES_LE_REAL] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC LOG_POS THEN REWRITE_TAC[REAL_OF_NUM_LE] THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ; LE_1];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `K * s / d = (K * s) / d`] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
  TRANS_TAC REAL_LE_TRANS `s * &2` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    TRANS_TAC REAL_LE_TRANS `(&13863 / &10000) pow 2` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN
      MP_TAC(SPECL [`s:real`; `&2`] LOG_MONO_LE_IMP) THEN
      MP_TAC LOG_2_UPPER THEN ASM_REAL_ARITH_TAC;
      CONV_TAC REAL_RAT_REDUCE_CONV];
    MATCH_MP_TAC(REAL_ARITH
     `&0 <= c * s ==> s * &2 <= (&16384 * c + &2) * s`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC]);;

let NICOLAS_THETA_LOWER = prove
 (`?K E. &0 <= K /\ &0 <= E /\
         !x t. &2 <= x /\ x <= t /\ t <= x pow 2
               ==> Re(vsum {g | abs g <= x pow 2 /\
                                riemann_zeta(Cx(&1 / &2) + ii * Cx g) =
                                Cx(&0)}
                           (\g. Cx(&(minimal k.
                                       ~(higher_complex_derivative k
                                           riemann_zeta
                                           (Cx(&1 / &2) + ii * Cx g) =
                                         Cx(&0)))) *
                                Cx t cpow (Cx(&1 / &2) + ii * Cx g) /
                                (Cx(&1 / &2) + ii * Cx g))) +
                   sqrt t - K * sqrt t / log t pow 2 - E * log x pow 2
                   <= t - sum {p | prime p /\ &p <= t} (\p. log(&p))`,
  X_CHOOSE_TAC `A:real` EXPLICIT_FORMULA_CUT THEN
  X_CHOOSE_THEN `K:real` STRIP_ASSUME_TAC NICOLAS_THETA_SQRT THEN
  MAP_EVERY EXISTS_TAC [`K:real`; `&32 * abs A`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `t:real`] THEN STRIP_TAC THEN
  MP_TAC(SPEC `x:real` RMT_LOG_SQRT) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&2 <= t /\ &0 < x pow 2 /\ &2 <= x pow 2`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_LT] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= log t /\ log t <= &2 * log x` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`t:real`; `x pow 2`] LOG_MONO_LE_IMP) THEN
    ASM_SIMP_TAC[LOG_POW] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`t:real`; `x pow 2`]) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:real`) THEN
  MP_TAC(SPEC `t:real` NICOLAS_PSI_THETA_SQRT) THEN
  ASM_SIMP_TAC[REAL_ARITH `&2 <= t ==> &0 <= t`] THEN
  SUBGOAL_THEN
   `A * (t / x pow 2 + &1) * log(t * x pow 2) pow 2
    <= (&32 * abs A) * log x pow 2`
  MP_TAC THENL
   [ALL_TAC;
    MATCH_ACCEPT_TAC(REAL_ARITH
     `a <= e ==> th1 + th2 <= psi ==> s - k <= th2
      ==> abs(psi - t + z) <= a ==> z + s - k - e <= t - th1`)] THEN
  TRANS_TAC REAL_LE_TRANS
   `abs A * (t / x pow 2 + &1) * log(t * x pow 2) pow 2` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_LE] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    MATCH_MP_TAC REAL_LE_ADD THEN REWRITE_TAC[REAL_POS] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH
   `(&32 * a) * l pow 2 = a * &2 * (&4 * l) pow 2`] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_LE_POW_2] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_MUL_LID;
               REAL_ARITH `a / b + &1 <= &2 <=> a / b <= &1`] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_ADD THEN REWRITE_TAC[REAL_POS] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_POW_LE2 THEN
    ASM_SIMP_TAC[LOG_MUL; LOG_POW; REAL_ARITH `&2 <= t ==> &0 < t`] THEN
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The integral of (t - theta(t)) w(t) over [x, x^2].                        *)
(*                                                                           *)
(* NICOLAS_COMPARISON: let K >= 0, t >= 2 and a >= (1 + 4 K) / log^2 t. Then *)
(* the function                                                              *)
(*   G(t) = -2 / (sqrt(t) log t) + 2 a / sqrt(t) + b / (t log t)             *)
(* has at t a derivative d with                                              *)
(*   d <= (sqrt(t) - K sqrt(t) / log^2 t - b) w(t).                          *)
(* With s = sqrt t and l = log t, where t = s^2, the derivative is           *)
(*   d = (l + 2) / (t s l^2) - a / (t s) - b w(t),                           *)
(* and the right side minus d is                                             *)
(*   (1 / s^3) ((a - (1 + 4 K) / l^2) + K (4 l^2 - l - 1) / l^4),            *)
(* an identity of rational functions in s and l (REAL_FIELD); here           *)
(* 4 l^2 - l - 1 = (l - 2/3) (4 l + 5/3) + 1/9 >= 0, as l >= 2/3.            *)
(*                                                                           *)
(* NICOLAS_THETA_INTEGRAL: there is a C with                                 *)
(*   (2 - 4 beta - C / log x) / (sqrt(x) log x) <= I(x)   for x >= 2,        *)
(* where I(x) is the integral of (t - theta(t)) w(t) over [x, x^2] and       *)
(* beta = 2 + gamma - log(4 pi). Let K and E be the constants of             *)
(* NICOLAS_THETA_LOWER, L = log x, a = (1 + 4 K) / L^2 and b = E L^2, and    *)
(* let z(t) be the real part of the sum of the m(g) t^rho / rho over the     *)
(* ordinates g with |g| <= x^2. For x <= t <= x^2, a >= (1 + 4 K) / log^2 t, *)
(* and by NICOLAS_THETA_LOWER and NICOLAS_COMPARISON, as w(t) >= 0,          *)
(*   z(t) w(t) + d(t) <= (t - theta(t)) w(t),                                *)
(* d(t) being the derivative of G at t. The left side has the integral       *)
(* J + G(x^2) - G(x) over [x, x^2], where J is the integral of z w           *)
(* (NICOLAS_POWER_SUM, REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS), the right side *)
(* has the integral I(x) (NICOLAS_PARTIAL_SUMMATION), and                    *)
(* |J| <= 4 u(x) beta / sqrt(x) by NICOLAS_POWER_SUM and                     *)
(* ZIS_PARTIAL_SUMS_BOUND. So I(x) >= G(x^2) - G(x) - 4 u(x) beta / sqrt(x). *)
(* With s = sqrt x, where x = s^2, sqrt(x^2) = x and log(x^2) = 2 L, and     *)
(* with C = 4 + 8 K + 216 E + 4 beta,                                        *)
(*   G(x^2) - G(x) - 4 u(x) beta / s - (2 - 4 beta - C / L) / (s L)          *)
(*     = ((2 s - L) + E (216 s - L^3) + 2 (1 + 4 K)) / (s^2 L^2)             *)
(*       + E L / (2 s^4),                                                    *)
(* an identity of rational functions (REAL_FIELD), and the right side is not *)
(* negative: L <= 2 s (RMT_LOG_SQRT) and L^3 <= 216 s (LOG_POW_LE_SQRT).     *)
(* ------------------------------------------------------------------------- *)

let NICOLAS_COMPARISON = prove
 (`!K a b t.
        &0 <= K /\ &2 <= t /\ (&1 + &4 * K) / log t pow 2 <= a
        ==> ?d. ((\t. --(&2) / (sqrt t * log t) + &2 * a / sqrt t +
                      b / (t * log t))
                 has_real_derivative d) (atreal t) /\
                d <= (sqrt t - K * sqrt t / log t pow 2 - b) *
                     (&1 + log t) / (t * log t) pow 2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `t:real` RMT_LOG_SQRT) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC
   `(log t + &2) / (t * sqrt t * log t pow 2) - a / (t * sqrt t) -
    b * (&1 + log t) / (t * log t) pow 2` THEN
  CONJ_TAC THENL
   [REAL_DIFF_TAC THEN ASM_SIMP_TAC[REAL_ENTIRE; REAL_LT_IMP_NZ] THEN
    ABBREV_TAC `s = sqrt t` THEN ABBREV_TAC `l = log t` THEN
    UNDISCH_THEN `s pow 2 = t` (SUBST_ALL_TAC o SYM) THEN
    MAP_EVERY UNDISCH_TAC [`&0 < s`; `&0 < l`] THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ABBREV_TAC `s = sqrt t` THEN ABBREV_TAC `l = log t` THEN
  UNDISCH_THEN `s pow 2 = t` (SUBST_ALL_TAC o SYM) THEN
  ONCE_REWRITE_TAC[GSYM REAL_SUB_LE] THEN
  SUBGOAL_THEN
   `(s - K * s / l pow 2 - b) * (&1 + l) / (s pow 2 * l) pow 2 -
    ((l + &2) / (s pow 2 * s * l pow 2) - a / (s pow 2 * s) -
     b * (&1 + l) / (s pow 2 * l) pow 2) =
    inv(s pow 3) *
    ((a - (&1 + &4 * K) / l pow 2) +
     K * (&4 * l pow 2 - l - &1) / l pow 4)`
  SUBST1_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`&0 < s`; `&0 < l`] THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL THEN
  ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_POW_LE; REAL_LT_IMP_LE] THEN
  MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_DIV THEN
  ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE] THEN
  MATCH_MP_TAC(REAL_ARITH
   `&0 <= (l - &2 / &3) * (&4 * l + &5 / &3)
    ==> &0 <= &4 * l pow 2 - l - &1`) THEN
  MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC);;

let NICOLAS_THETA_INTEGRAL = prove
 (`?C. !x. &2 <= x
           ==> (&2 - &4 * (&2 + euler_mascheroni - log(&4 * pi)) -
                C / log x) /
               (sqrt x * log x)
               <= real_integral (real_interval[x,x pow 2])
                    (\t. (t - sum {p | prime p /\ &p <= t} (\p. log(&p))) *
                         (&1 + log t) / (t * log t) pow 2)`,
  X_CHOOSE_THEN `K:real` (X_CHOOSE_THEN `E:real` STRIP_ASSUME_TAC)
    NICOLAS_THETA_LOWER THEN
  EXISTS_TAC
   `&4 + &8 * K + &216 * E +
    &4 * (&2 + euler_mascheroni - log(&4 * pi))` THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  MP_TAC(SPEC `x:real` RMT_LOG_SQRT) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`3`; `x:real`] LOG_POW_LE_SQRT) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONV_TAC(LAND_CONV REAL_RAT_REDUCE_CONV) THEN DISCH_TAC THEN
  SUBGOAL_THEN `&2 * x <= x pow 2` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_POW_2] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `x <= x pow 2 /\ sqrt(x pow 2) = x /\ log(x pow 2) = &2 * log x`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[POW_2_SQRT; LOG_POW; REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\g. &(minimal k. ~(higher_complex_derivative k riemann_zeta
                          (Cx(&1 / &2) + ii * Cx g) = Cx(&0)))`;
    `{g | abs g <= x pow 2 /\
          riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}`;
    `&2 + euler_mascheroni - log(&4 * pi)`; `x:real`; `x pow 2`]
   NICOLAS_POWER_SUM) THEN
  ASM_REWRITE_TAC[CM_ORDINATES_FINITE; REAL_POS; ZIS_PARTIAL_SUMS_BOUND] THEN
  ABBREV_TAC `beta = &2 + euler_mascheroni - log(&4 * pi)` THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (ASSUME_TAC o MATCH_MP REAL_INTEGRABLE_INTEGRAL) MP_TAC) THEN
  ABBREV_TAC `a = (&1 + &4 * K) / log x pow 2` THEN
  ABBREV_TAC `b = E * log x pow 2` THEN
  SUBGOAL_THEN
   `?d. !t. x <= t
            ==> ((\t. --(&2) / (sqrt t * log t) + &2 * a / sqrt t +
                      b / (t * log t))
                 has_real_derivative d t) (atreal t) /\
                d t <= (sqrt t - K * sqrt t / log t pow 2 - b) *
                       (&1 + log t) / (t * log t) pow 2`
   (X_CHOOSE_TAC `d:real->real`) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    MATCH_MP_TAC NICOLAS_COMPARISON THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    EXPAND_TAC "a" THEN REWRITE_TAC[real_div] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN ASM_SIMP_TAC[REAL_POW_LT] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\t. --(&2) / (sqrt t * log t) + &2 * a / sqrt t + b / (t * log t)`;
    `d:real->real`; `x:real`; `x pow 2`]
   REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
  ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN ANTS_TAC THENL
   [X_GEN_TAC `t:real` THEN STRIP_TAC THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(fun ftc -> FIRST_ASSUM(fun zint ->
    MP_TAC(MATCH_MP HAS_REAL_INTEGRAL_ADD (CONJ zint ftc)))) THEN
  MP_TAC(SPECL [`x:real`; `x pow 2`] NICOLAS_PARTIAL_SUMMATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> SUBST1_TAC(MATCH_MP REAL_INTEGRAL_UNIQUE th) THEN
    DISCH_THEN(fun sm -> MP_TAC(MATCH_MP (REWRITE_RULE
     [TAUT `a /\ b /\ c ==> d <=> a /\ b ==> c ==> d`] HAS_REAL_INTEGRAL_LE)
     (CONJ sm th)))) THEN
  REWRITE_TAC[IN_REAL_INTERVAL] THEN ANTS_TAC THENL
   [X_GEN_TAC `t:real` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:real` o
      check (free_in `d:real->real` o concl)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`x:real`; `t:real`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `(&1 + log t) / (t * log t) pow 2` o
      MATCH_MP (REWRITE_RULE[IMP_CONJ] REAL_LE_RMUL)) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_LE_POW_2] THEN
      MP_TAC(SPEC `t:real` LOG_POS) THEN ASM_REAL_ARITH_TAC;
      MATCH_ACCEPT_TAC(REAL_ARITH
       `(z + s - k - b) * w <= c * w ==> d <= (s - k - b) * w
        ==> z * w + d <= c * w`)];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `lhs <= --p + gd ==> jz + gd <= i ==> abs jz <= p ==> lhs <= i`) THEN
  EXPAND_TAC "a" THEN EXPAND_TAC "b" THEN
  ABBREV_TAC `s = sqrt x` THEN ABBREV_TAC `l = log x` THEN
  UNDISCH_THEN `s pow 2 = x` (SUBST_ALL_TAC o SYM) THEN
  MATCH_MP_TAC(GEN `z:real` (REAL_ARITH
   `u - v = z /\ &0 <= z ==> v <= u`)) THEN
  EXISTS_TAC
   `((&2 * s - l) + E * (&216 * s - l pow 3) + &2 * (&1 + &4 * K)) /
    (s pow 2 * l pow 2) + E * l / (&2 * s pow 4)` THEN
  CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`&0 < s`; `&0 < l`] THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN
    SIMP_TAC[REAL_LE_MUL; REAL_LE_POW_2] THEN
    REPEAT(MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC) THENL
     [ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_MUL; REAL_POS; REAL_POW_LE]]);;

(* ------------------------------------------------------------------------- *)
(* The Mertens side. S(x), T(x) and U(x) = S(x) + T(x) are the sums of 1/p,  *)
(* of -log(1 - 1/p) - 1/p and of -log(1 - 1/p) over the primes p <= x.       *)
(*                                                                           *)
(* NICOLAS_LOG_TANGENT: log b <= log a + (b - a) / a for a, b > 0: the graph *)
(* of the logarithm lies below its tangents. It is log(1 + u) <= u           *)
(* (LOG_LE_STRONG) at u = (b - a) / a, where 1 + u = b / a.                  *)
(*                                                                           *)
(* NICOLAS_MERTENS_CONSTANT: there are C and D with                          *)
(*   |(S(y) - log log y) + T(x) - gamma| <= C log(y) / sqrt(y) + D / x       *)
(* for x, y >= 2. RH_MERTENS_SECOND gives S(y) - log log y up to             *)
(* C log(y) / sqrt(y) as gamma + B, where B is the limit of the numbers      *)
(* -T(n), and RMT_LOG_SERIES gives T(x) up to D / x as a number G. Now T(n)  *)
(* tends to G, as D / n tends to 0, and a sequence has one limit             *)
(* (REALLIM_UNIQUE): B = -G.                                                 *)
(*                                                                           *)
(* NICOLAS_THETA_GT_1: theta(x) > 1 for x >= 3, as 3 is a prime and          *)
(* log 3 > 1 (LOG_3_LOWER).                                                  *)
(*                                                                           *)
(* NICOLAS_MERTENS_SIDE: there is a C with                                   *)
(*   I(x) - C log(x) / x <= U(x) - log log theta(x) - gamma   for x >= 3,    *)
(* I(x) being the integral of (t - theta(t)) w(t) over [x, x^2]. By          *)
(* NICOLAS_PARTIAL_SUMMATION on [x,y], y = x^2, with R(t) = theta(t) - t,    *)
(*   U(x) - log log theta(x) - gamma - I(x)                                  *)
(*     = ((S(y) - log log y) + T(x) - gamma) - R(y) / (y log y)              *)
(*       + (log log x + R(x) / (x log x) - log log theta(x)).                *)
(* The first bracket is at least -(A log(y) / sqrt(y) + D / x) by            *)
(* NICOLAS_MERTENS_CONSTANT; R(y) / (y log y) is at most B log(y) / sqrt(y)  *)
(* by VON_KOCH_THETA; and the last bracket is not negative, by               *)
(* NICOLAS_LOG_TANGENT for x and theta(x), and then for log x and            *)
(* log theta(x), which is positive by NICOLAS_THETA_GT_1. Here sqrt y = x    *)
(* and log y = 2 log x, and 1 <= 2 log x.                                    *)
(* ------------------------------------------------------------------------- *)

let NICOLAS_LOG_TANGENT = prove
 (`!a b. &0 < a /\ &0 < b ==> log b <= log a + (b - a) / a`,
  REPEAT STRIP_TAC THEN MP_TAC(SPEC `(b - a) / a` LOG_LE_STRONG) THEN
  SUBGOAL_THEN `&1 + (b - a) / a = b / a` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < a` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LT_DIV; LOG_DIV] THEN REAL_ARITH_TAC);;

let NICOLAS_MERTENS_CONSTANT = prove
 (`?C D. !x y. &2 <= x /\ &2 <= y
               ==> abs((sum {p | prime p /\ &p <= y} (\p. inv(&p)) -
                        log(log y)) +
                       sum {p | prime p /\ &p <= x}
                           (\p. --log(&1 - inv(&p)) - inv(&p)) -
                       euler_mascheroni)
                   <= C * log y / sqrt y + D / x`,
  X_CHOOSE_THEN `G:real` (X_CHOOSE_TAC `D:real`) RMT_LOG_SERIES THEN
  X_CHOOSE_THEN `B:real` (X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC)
    RH_MERTENS_SECOND THEN
  SUBGOAL_THEN `B = --G` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UNIQUE) THEN
    EXISTS_TAC
     `\n. sum {p | prime p /\ p <= n} (\p. log(&1 - inv(&p)) + inv(&p))` THEN
    ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN
    ONCE_REWRITE_TAC[REALLIM_NULL] THEN
    MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN
    EXISTS_TAC `\n. D * inv(&n)` THEN CONJ_TAC THENL
     [REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `2` THEN
      X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `&n` o check (free_in `D:real` o concl)) THEN
      ASM_REWRITE_TAC[REAL_OF_NUM_LE; GSYM real_div] THEN
      MATCH_MP_TAC(REAL_ARITH
       `a = --b ==> abs(b - G) <= d ==> abs(a - --G) <= d`) THEN
      REWRITE_TAC[GSYM SUM_NEG; REAL_ARITH `--(--l - i) = l + i:real`];
      MATCH_MP_TAC REALLIM_NULL_LMUL THEN REWRITE_TAC[REALLIM_1_OVER_N]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`C:real`; `D:real`] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    MP_TAC(SPEC `x:real` th) THEN MP_TAC(SPEC `y:real` th))) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let NICOLAS_THETA_GT_1 = prove
 (`!x. &3 <= x ==> &1 < sum {p | prime p /\ &p <= x} (\p. log(&p))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LTE_TRANS THEN
  EXISTS_TAC `log(&3)` THEN CONJ_TAC THENL
   [MP_TAC LOG_3_LOWER THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`{3}`; `{p | prime p /\ &p <= x}`; `\p. log(&p)`]
    SUM_SUBSET_SIMPLE) THEN
  REWRITE_TAC[SUM_SING; FINITE_PRIMES_LE_REAL] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[SING_SUBSET; IN_ELIM_THM; IN_DIFF; IN_SING] THEN
  CONJ_TAC THENL
   [CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LOG_POS THEN
  REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_SIMP_TAC[PRIME_IMP_NZ; LE_1]);;

let NICOLAS_MERTENS_SIDE = prove
 (`?C. !x. &3 <= x
           ==> real_integral (real_interval[x,x pow 2])
                 (\t. (t - sum {p | prime p /\ &p <= t} (\p. log(&p))) *
                      (&1 + log t) / (t * log t) pow 2) -
               C * log x / x
               <= sum {p | prime p /\ &p <= x} (\p. --log(&1 - inv(&p))) -
                  log(log(sum {p | prime p /\ &p <= x} (\p. log(&p)))) -
                  euler_mascheroni`,
  X_CHOOSE_THEN `A:real` (X_CHOOSE_TAC `D:real`) NICOLAS_MERTENS_CONSTANT THEN
  X_CHOOSE_TAC `B:real` VON_KOCH_THETA THEN
  EXISTS_TAC `&2 * abs A + &2 * abs D + &2 * abs B` THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  MP_TAC(SPEC `x:real` RMT_LOG_SQRT) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `&3 * x <= x pow 2` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_POW_2] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&2 <= x /\ x <= x pow 2 /\ &2 <= x pow 2 /\ sqrt(x pow 2) = x /\
    log(x pow 2) = &2 * log x`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[POW_2_SQRT; LOG_POW; REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`x:real`; `x pow 2`] NICOLAS_PARTIAL_SUMMATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
  SUBGOAL_THEN
   `sum {p | prime p /\ &p <= x} (\p. --log(&1 - inv(&p))) =
    sum {p | prime p /\ &p <= x} (\p. inv(&p)) +
    sum {p | prime p /\ &p <= x} (\p. --log(&1 - inv(&p)) - inv(&p))`
  SUBST1_TAC THENL
   [SIMP_TAC[GSYM SUM_ADD; FINITE_PRIMES_LE_REAL] THEN
    REWRITE_TAC[REAL_ARITH `a + (b - a) = b:real`];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:real`; `x pow 2`]) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x pow 2`) THEN
  MP_TAC(SPEC `x:real` NICOLAS_THETA_GT_1) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `th = sum {p | prime p /\ &p <= x} (\p. log(&p))` THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`log x`; `log th`] NICOLAS_LOG_TANGENT) THEN
  MP_TAC(SPECL [`x:real`; `th:real`] NICOLAS_LOG_TANGENT) THEN
  ASM_SIMP_TAC[LOG_POS_LT; REAL_ARITH `&1 < a ==> &0 < a`] THEN
  SUBGOAL_THEN `(th - x) / (x * log x) = ((th - x) / x) / log x`
  SUBST1_TAC THENL
   [REWRITE_TAC[real_div; REAL_INV_MUL; REAL_MUL_ASSOC]; ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(log th - log x) / log x <= ((th - x) / x) / log x`
  MP_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!r. abs r <= B * x * (&2 * log x) pow 2
        ==> r / (x pow 2 * &2 * log x) <= &2 * abs B * log x / x`
   (fun th -> DISCH_THEN(fun s3 -> DISCH_THEN(fun t2 -> DISCH_THEN(fun vk ->
      MP_TAC(MATCH_MP th vk) THEN MP_TAC t2 THEN MP_TAC s3)))) THENL
   [GEN_TAC THEN DISCH_TAC THEN
    TRANS_TAC REAL_LE_TRANS
     `(B * x * (&2 * log x) pow 2) / (x pow 2 * &2 * log x)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_DIV2_EQ; REAL_LT_MUL; REAL_POW_LT;
                   REAL_ARITH `&0 < &2`] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(B * x * (&2 * log x) pow 2) / (x pow 2 * &2 * log x) =
      B * (&2 * log x / x)`
    SUBST1_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`&0 < x`; `&0 < log x`] THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    REWRITE_TAC[REAL_ARITH `&2 * b * l / x = b * (&2 * l / x)`] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_LE] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `A * (&2 * log x) / x <= (&2 * abs A) * log x / x /\
    D / x <= (&2 * abs D) * log x / x`
  MP_TAC THENL
   [ALL_TAC; REWRITE_TAC[REAL_ADD_RDISTRIB] THEN REAL_ARITH_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[REAL_ARITH `A * (&2 * l) / x = (&2 * A) * l / x`] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE] THEN REAL_ARITH_TAC;
    REWRITE_TAC[real_div; REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC(REAL_ARITH
     `&0 <= abs D * (&3 * l - &2) ==> D <= (&2 * abs D) * l`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The theorems. beta = 2 + gamma - log(4 pi).                               *)
(*                                                                           *)
(* NICOLAS_NUMERICS: 4 beta < 2, from log(4 pi) >= 43/17 (ZIS_LOG_4PI) and   *)
(* the value of gamma to 32 binary places (EULER_MASCHERONI_APPROX_32).      *)
(*                                                                           *)
(* NICOLAS_INEQUALITY: let A and B be the constants of                       *)
(* NICOLAS_THETA_INTEGRAL and NICOLAS_MERTENS_SIDE, d = 2 - 4 beta > 0 and   *)
(* M = |A| + 216 |B|; the statement holds from X = exp(M / d + 2) on. For    *)
(* x >= X, x >= 3 and l = log x >= M / d + 2. With s = sqrt x, where         *)
(* x = s^2,                                                                  *)
(*   (d - A / l) / (s l) - B l / x = ((d l - A) s - B l^3) / (s^2 l^2),      *)
(* and (d l - A) s >= (216 |B| + 2 d) s > B l^3, as l^3 <= 216 s             *)
(* (LOG_POW_LE_SQRT). So by the two lemmas                                   *)
(* U(x) - log log theta(x) - gamma > 0, where U(x) is the sum of the         *)
(* -log(1 - 1/p); now exp(U(x)) is the product of the 1 / (1 - 1/p)          *)
(* (MERTENS_PRODUCT_EXP, PRODUCT_INV), and                                   *)
(* exp(gamma + log log theta(x)) = exp(gamma) log theta(x), as               *)
(* log theta(x) > 0 (NICOLAS_THETA_GT_1).                                    *)
(*                                                                           *)
(* NICOLAS_PRIMORIAL: NICOLAS_INEQUALITY at x = n, for n >= n0 >= X. Let s   *)
(* be the set of the primes p <= n and N the product of its elements. Then N *)
(* is not 0, the primes that divide N are the elements of s                  *)
(* (PRIME_DIVIDES_NPRODUCT_PRIMES), so that phi(N) is N times the product of *)
(* the 1 - 1/p over s (PHI_PRODUCT_PRIMES); N as a real number is the        *)
(* product of the real numbers p (REAL_OF_NUM_NPRODUCT), and its logarithm   *)
(* is the sum of the log p (LOG_PRODUCT).                                    *)
(* ------------------------------------------------------------------------- *)

let NICOLAS_NUMERICS = prove
 (`&4 * (&2 + euler_mascheroni - log(&4 * pi)) < &2`,
  MP_TAC ZIS_LOG_4PI THEN MP_TAC EULER_MASCHERONI_APPROX_32 THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC);;

let NICOLAS_INEQUALITY = prove
 (`?X. !x. X <= x
           ==> exp(euler_mascheroni) *
               log(sum {p | prime p /\ &p <= x} (\p. log(&p)))
               < product {p | prime p /\ &p <= x} (\p. inv(&1 - inv(&p)))`,
  X_CHOOSE_TAC `A:real` NICOLAS_THETA_INTEGRAL THEN
  X_CHOOSE_TAC `B:real` NICOLAS_MERTENS_SIDE THEN
  MP_TAC NICOLAS_NUMERICS THEN
  ABBREV_TAC `d = &2 - &4 * (&2 + euler_mascheroni - log(&4 * pi))` THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP (REAL_ARITH
   `&4 * b < &2 ==> &0 < &2 - &4 * b`)) THEN
  EXISTS_TAC `exp((abs A + &216 * abs B) / d + &2)` THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < d` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `M = abs A + &216 * abs B` THEN
  SUBGOAL_THEN `&0 <= M / d` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN EXPAND_TAC "M" THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&3 <= x /\ M / d + &2 <= log x` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `M / d + &2` REAL_EXP_LE_X) THEN
    MP_TAC(SPECL [`exp(M / d + &2)`; `x:real`] LOG_MONO_LE_IMP) THEN
    ASM_REWRITE_TAC[REAL_EXP_POS_LT; LOG_EXP] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `x:real` RMT_LOG_SQRT) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`3`; `x:real`] LOG_POW_LE_SQRT) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONV_TAC(LAND_CONV REAL_RAT_REDUCE_CONV) THEN DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `x:real` o
    check (is_forall o concl))) THEN
  ASM_SIMP_TAC[REAL_ARITH `&3 <= x ==> &2 <= x`] THEN
  MP_TAC(SPEC `x:real` NICOLAS_THETA_GT_1) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `th = sum {p | prime p /\ &p <= x} (\p. log(&p))` THEN
  ABBREV_TAC `U = sum {p | prime p /\ &p <= x} (\p. --log(&1 - inv(&p)))` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `product {p | prime p /\ &p <= x} (\p. inv(&1 - inv(&p))) = exp U`
  SUBST1_TAC THENL
   [SIMP_TAC[PRODUCT_INV; FINITE_PRIMES_LE_REAL; MERTENS_PRODUCT_EXP] THEN
    ASM_REWRITE_TAC[REAL_EXP_NEG; REAL_INV_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < log th` ASSUME_TAC THENL
   [MATCH_MP_TAC LOG_POS_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `B * log x / x < (d - A / log x) / (sqrt x * log x)`
  ASSUME_TAC THENL
   [ALL_TAC;
    REPEAT DISCH_TAC THEN
    SUBGOAL_THEN
     `exp euler_mascheroni * log th = exp(euler_mascheroni + log(log th))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[REAL_EXP_ADD; EXP_LOG]; ALL_TAC] THEN
    REWRITE_TAC[REAL_EXP_MONO_LT] THEN ASM_REAL_ARITH_TAC] THEN
  ABBREV_TAC `s = sqrt x` THEN ABBREV_TAC `l = log x` THEN
  UNDISCH_THEN `s pow 2 = x` (SUBST_ALL_TAC o SYM) THEN
  ONCE_REWRITE_TAC[GSYM REAL_SUB_LT] THEN
  SUBGOAL_THEN
   `(d - A / l) / (s * l) - B * l / s pow 2 =
    ((d * l - A) * s - B * l pow 3) / (s pow 2 * l pow 2)`
  SUBST1_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`&0 < s`; `&0 < l`] THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LT_DIV THEN
  ASM_SIMP_TAC[REAL_LT_MUL; REAL_POW_LT] THEN
  SUBGOAL_THEN
   `(&216 * abs B + &2 * d) * s <= (d * l - A) * s /\
    B * l pow 3 <= abs B * &216 * s /\ &0 < d * s`
  MP_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  ASM_SIMP_TAC[REAL_LT_MUL] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    UNDISCH_TAC `M / d + &2 <= l` THEN
    ASM_SIMP_TAC[GSYM REAL_LE_SUB_LADD; REAL_LE_LDIV_EQ] THEN
    EXPAND_TAC "M" THEN REAL_ARITH_TAC;
    TRANS_TAC REAL_LE_TRANS `abs B * l pow 3` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_LE] THEN
      MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]]]);;

let NICOLAS_PRIMORIAL = prove
 (`?n0. !n. n0 <= n
            ==> exp(euler_mascheroni) *
                log(log(&(nproduct {p | prime p /\ p <= n} (\p. p))))
                < &(nproduct {p | prime p /\ p <= n} (\p. p)) /
                  &(phi(nproduct {p | prime p /\ p <= n} (\p. p)))`,
  X_CHOOSE_TAC `X:real` NICOLAS_INEQUALITY THEN
  MP_TAC(SPEC `X:real` REAL_ARCH_SIMPLE) THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `n0:num` THEN DISCH_TAC THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `&n`) THEN ANTS_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `&n0` THEN ASM_REWRITE_TAC[REAL_OF_NUM_LE];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_OF_NUM_LE] THEN
  ABBREV_TAC `s = {p | prime p /\ p <= n}` THEN
  SUBGOAL_THEN `FINITE(s:num->bool) /\ !p. p IN s ==> prime p`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN SIMP_TAC[MERTENS_FINITE_PRIMES_LE; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(nproduct s (\p:num. p) = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NPRODUCT_EQ_0] THEN ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN `{p | prime p /\ p divides nproduct s (\p. p)} = s`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    ASM_MESON_TAC[PRIME_DIVIDES_NPRODUCT_PRIMES];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PHI_PRODUCT_PRIMES; REAL_OF_NUM_NPRODUCT] THEN
  SUBGOAL_THEN `!p. p IN s ==> &0 < &p` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_MESON_TAC[PRIME_IMP_NZ; LE_1];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LOG_PRODUCT; PRODUCT_INV] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `&0 < product s (\p. &p)` MP_TAC THENL
   [MATCH_MP_TAC PRODUCT_POS_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ETA_AX] THEN CONV_TAC REAL_FIELD);;

prioritize_real();;
prioritize_num();;
