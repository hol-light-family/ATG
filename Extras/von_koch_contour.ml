(* ========================================================================= *)
(* Von Koch's theorem for psi: by the Riemann hypothesis,                    *)
(* psi(x) = x + O(sqrt(x) log^2 x).                                          *)
(*                                                                           *)
(*   VON_KOCH_PSI                                                            *)
(*     |- ?C. !x. &2 <= x                                                    *)
(*                ==> abs(sum {n | 1 <= n /\ &n <= x} mangoldt - x)          *)
(*                    <= C * sqrt x * log x pow 2                            *)
(*                                                                           *)
(* The sum is Chebyshev's function psi(x), the sum of the von Mangoldt       *)
(* function (mangoldt, Examples/mangoldt.ml) over the n <= x. H. von Koch    *)
(* proved the estimate in 1901 as a consequence of the Riemann hypothesis    *)
(* ("Sur la distribution des nombres premiers", Acta Math. 24). Here the     *)
(* hypothesis is the theorem RH_MAIN_RIEMANN_HYPOTHESIS of                   *)
(* RH/riemann_hypothesis.ml, and the statement has no hypothesis.            *)
(*                                                                           *)
(* It comes from an explicit formula, truncated at a height Th, for the      *)
(* sum of the von Mangoldt function against the weight that is 1 up to x     *)
(* and falls linearly to 0 at x + 1, here in the form of an inequality       *)
(* (the notation is explained below; B bounds the logarithmic derivative     *)
(* on the upper side of a rectangle that has no zero on that side):          *)
(*                                                                           *)
(*   VK_EXPLICIT                                                             *)
(*     |- !x Th B.                                                           *)
(*          &1 <= x /\ &6 <= Th /\                                           *)
(*          (!u. &9 / &20 <= u /\ u <= &2                                    *)
(*               ==> ~(rh_zeta_continuation(Cx u + ii * Cx Th) = Cx(&0)) /\  *)
(*                   norm(rh_primes_zeta_xi_ld(Cx u + ii * Cx Th)) <= B)     *)
(*          ==> abs(sum {n | 1 <= n /\ &n <= x} mangoldt - x)                *)
(*              <= &768 * (x + &1) pow 3 / Th +                              *)
(*                 &8 * (B + &1) * (x + &1) pow 3 / Th pow 2 +               *)
(*                 norm(path_integral                                        *)
(*                       (linepath(Cx(&9 / &20) + ii * Cx Th,                *)
(*                                 Cx(&9 / &20) + ii * Cx(--Th)))            *)
(*                       (vk_integrand x)) +                                 *)
(*                 sqrt(x + &1) *                                            *)
(*                 sum {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\  *)
(*                          abs(Im z) < Th}                                  *)
(*                     (\z. &(rh_primes_zeta_order z) / norm z) +            *)
(*                 log(x + &1) + &1 / &2                                     *)
(*                                                                           *)
(* Three theorems of the file say more than this estimate uses. The first is *)
(* the formula with the sum over the zeros kept, and with the sum of the von *)
(* Mangoldt function against the weight written as P(x + 1) - P(x), where    *)
(* P(y) is the sum of mangoldt(n) (y - n) over the n <= y:                   *)
(*                                                                           *)
(*   VK_EXPLICIT_ZEROS                                                       *)
(*     |- !x Th B.                                                           *)
(*          &1 <= x /\ &6 <= Th /\                                           *)
(*          (!u. &9 / &20 <= u /\ u <= &2                                    *)
(*               ==> ~(rh_zeta_continuation(Cx u + ii * Cx Th) = Cx(&0)) /\  *)
(*                   norm(rh_primes_zeta_xi_ld(Cx u + ii * Cx Th)) <= B)     *)
(*          ==> norm((vsum {n | 1 <= n /\ &n <= x + &1}                      *)
(*                         (\n. Cx(mangoldt n) * Cx((x + &1) - &n)) -        *)
(*                    vsum {n | 1 <= n /\ &n <= x}                           *)
(*                         (\n. Cx(mangoldt n) * Cx(x - &n))) -              *)
(*                   Cx(x + &1 / &2) +                                       *)
(*                   vsum {z | rh_zeta_continuation z = Cx(&0) /\            *)
(*                             &0 < Re z /\ abs(Im z) < Th}                  *)
(*                        (\z. Cx(&(rh_primes_zeta_order z)) *               *)
(*                             vk_kernel x z))                               *)
(*              <= &768 * (x + &1) pow 3 / Th +                              *)
(*                 &8 * (B + &1) * (x + &1) pow 3 / Th pow 2 +               *)
(*                 norm(path_integral                                        *)
(*                       (linepath(Cx(&9 / &20) + ii * Cx Th,                *)
(*                                 Cx(&9 / &20) + ii * Cx(--Th)))            *)
(*                       (vk_integrand x))                                   *)
(*                                                                           *)
(* The second is the right side of the rectangle, Perron's formula for the   *)
(* weight, for the Dirichlet series (dseries, Sieve/dseries.ml) of any       *)
(* sequence a with |a(n)| <= A (1 + log n)^k for which the sums of           *)
(* |a(n)| / n^2 are at most B:                                               *)
(*                                                                           *)
(*   VK_RIGHT_EDGE_SERIES                                                    *)
(*     |- !a A k B.                                                          *)
(*          (!n. 1 <= n ==> norm(a n) <= A * (&1 + log(&n)) pow k) /\        *)
(*          (!N. sum(1..N) (\n. norm(a n) * &n rpow (-- &2)) <= B)           *)
(*          ==> !x Th. &1 <= x /\ &6 <= Th                                   *)
(*                     ==> norm(path_integral                                *)
(*                                (linepath(Cx(&2) + ii * Cx(--Th),          *)
(*                                          Cx(&2) + ii * Cx Th))            *)
(*                                (\s. dseries a s * vk_kernel x s) -        *)
(*                              Cx(&2) * Cx pi * ii *                        *)
(*                              (vsum {n | 1 <= n /\ &n <= x + &1}           *)
(*                                    (\n. a n * Cx((x + &1) - &n)) -        *)
(*                               vsum {n | 1 <= n /\ &n <= x}                *)
(*                                    (\n. a n * Cx(x - &n))))               *)
(*                         <= &64 * B * (x + &1) pow 3 / Th                  *)
(*                                                                           *)
(* For the von Mangoldt function, where A = k = 1 and B = 12, this is        *)
(* VK_RIGHT_EDGE_WEIGHTED, with vk_integrand x for the integrand.            *)
(*                                                                           *)
(* The third is the difference of the two sums of that formula, the sum of a *)
(* against the weight, for any sequence a: it is the sum of the a(n) over    *)
(* the n <= x and one term more, where m is the integer part of x:           *)
(*                                                                           *)
(*   VK_TRAPEZOID_SERIES                                                     *)
(*     |- !a x. &1 <= x                                                      *)
(*              ==> ?m. &m <= x /\ x < &m + &1 /\                            *)
(*                      vsum {n | 1 <= n /\ &n <= x + &1}                    *)
(*                           (\n. a n * Cx((x + &1) - &n)) -                 *)
(*                      vsum {n | 1 <= n /\ &n <= x}                         *)
(*                           (\n. a n * Cx(x - &n)) =                        *)
(*                      vsum {n | 1 <= n /\ &n <= x} a +                     *)
(*                      a(m + 1) * Cx(x - &m)                                *)
(*                                                                           *)
(* The general forms are used by Extras/mertens_function.ml                  *)
(* (VK_RIGHT_EDGE_SERIES and VK_TRAPEZOID_SERIES, for the Moebius function)  *)
(* and by Extras/prime_gaps_explicit.ml (VK_EXPLICIT_ZEROS).                 *)
(*                                                                           *)
(* Notation. Z(s) = (s - 1) zeta(s) is the entire function                   *)
(* rh_zeta_continuation (RH/rh_rational.ml), L = Z'/Z is                     *)
(* rh_primes_zeta_xi_ld and m(rho) = rh_primes_zeta_order rho is the order   *)
(* of a zero rho of Z (RH/rh_primes_zeta.ml), so that                        *)
(* -zeta'/zeta(s) = 1/(s - 1) - L(s). Lambda is mangoldt. The proof stays    *)
(* in the half-plane Re s > 0: no functional equation and no gamma           *)
(* function are used. VK_XI_ZERO_HALF, VK_XI_LD_LEFT, VK_XI_LD_GOOD_HEIGHT   *)
(* and VK_XI_ZEROS_WINDOW are theorems of Extras/von_koch_zeta.ml.           *)
(*                                                                           *)
(* The route.                                                                *)
(* - The trapezoid weight. Let P(y) be the sum of Lambda(n) (y - n) over     *)
(*   the n <= y. Then P(x + 1) - P(x) = psi(x) + e with 0 <= e <= log(x + 1) *)
(*   (VK_TRAPEZOID_SERIES, VK_TRAPEZOID): this is the sum of Lambda(n)       *)
(*   against the weight that is 1 up to x and falls linearly to 0 at x + 1,  *)
(*   and at most one n lies between x and x + 1. The difference is taken     *)
(*   under the integral, before anything is estimated: the difference of     *)
(*   two estimates for P would give the exponent 3/4 at best.                *)
(* - The kernel. Perron's formula (PERRON_SERIES, Sieve/perron.ml) gives     *)
(*   P(y) by the kernel y^(s + 1) / (s (s + 1)); the kernel of the           *)
(*   difference is                                                           *)
(*       D(s) = ((x + 1)^(s + 1) - x^(s + 1)) / (s (s + 1)),                 *)
(*   the constant vk_kernel x s (VK_KERNEL_SPLIT). For Re s >= 0             *)
(*       |D(s)| <= (x + 1)^(Re s) / |s|                   (VK_KERNEL_BOUND1) *)
(*       |D(s)| <= 2 (x + 1)^(Re s + 1) / |s (s + 1)|     (VK_KERNEL_BOUND2) *)
(*   The first is the mean value theorem for u^(s + 1) between x and x + 1   *)
(*   (VK_KERNEL_DIFF); it has the size of the kernel x^s / s of the sharp    *)
(*   cutoff and gives sqrt(x) at the zeros. The second makes the integrals   *)
(*   small at great height.                                                  *)
(* - The integrand G(s) = (1/(s - 1) - L(s)) D(s), the constant              *)
(*   vk_integrand x s. For Re s > 1 the first factor is the Dirichlet series *)
(*   of Lambda (VK_INTEGRAND_DSERIES). In Re s > 0, G is differentiable off  *)
(*   the point 1 and the zeros of Z (VK_INTEGRAND_DIFFERENTIABLE), with      *)
(*   simple poles there: the residue is D(1) = x + 1/2 at 1 and              *)
(*   -m(rho) D(rho) at a zero rho (VK_INTEGRAND_RESIDUE, VK_KERNEL_AT_1).    *)
(* - The right side. PERRON_SERIES on the line Re s = 2, at y = x + 1 and at *)
(*   y = x (VK_PERRON), gives for Th >= 6 the integral from 2 - i Th to      *)
(*   2 + i Th of D times the Dirichlet series of a sequence a as 2 pi i      *)
(*   times the difference of the sums of a(n) (y - n) over the n <= y at     *)
(*   y = x + 1 and at y = x, with an error of at most 64 B (x + 1)^3 / Th if *)
(*   the sums of |a(n)| / n^2 are at most B (VK_RIGHT_EDGE_SERIES). For      *)
(*   Lambda, B = 12 and the integrand is G: its integral is                  *)
(*   2 pi i (P(x + 1) - P(x)) = 2 pi i (psi(x) + e) with an error of at most *)
(*   768 (x + 1)^3 / Th (VK_RIGHT_EDGE_WEIGHTED, VK_RIGHT_EDGE).             *)
(* - The rectangle with the corners 9/20 - i Th, 2 - i Th, 2 + i Th,         *)
(*   9/20 + i Th, for a height Th > 0 such that Z has no zero on the upper   *)
(*   side; then it has none on the lower side (VK_HEIGHT_SYM: Z and L        *)
(*   commute with complex conjugation). By the Riemann hypothesis the zeros  *)
(*   of Z in Re s > 0 have the real part 1/2 (VK_XI_ZERO_HALF): those with   *)
(*   |Im rho| < Th are inside the rectangle, and they are finite in number   *)
(*   (VK_ZEROS_FINITE). The residue theorem RH_RECTANGLE_RESIDUES            *)
(*   (RH/rh_rectangle.ml) gives the integral of G over the boundary as       *)
(*       2 pi i (x + 1/2 - sum of m(rho) D(rho) over the |Im rho| < Th)      *)
(*   (VK_RESIDUES), and it is the sum of the integrals over the four sides   *)
(*   (VK_RECTANGLE_SIDES).                                                   *)
(* - The upper and the lower side. If |L(u + i Th)| <= B for                 *)
(*   9/20 <= u <= 2 and Th >= 2, then |G| <= 2 (B + 1) (x + 1)^3 / Th^2 on   *)
(*   both sides (VK_INTEGRAND_BOUND_HORIZONTAL, by VK_KERNEL_BOUND2), and    *)
(*   each of the two integrals is at most 4 (B + 1) (x + 1)^3 / Th^2         *)
(*   (VK_HORIZONTAL_EDGE).                                                   *)
(* - The left side. On the line Re s = 9/20, |L(s)| <= C log(|t| + 2)        *)
(*   (VK_XI_LD_LEFT), so by VK_KERNEL_BOUND1                                 *)
(*       |G(9/20 + i t)| <= C (x + 1)^(9/20) log(|t| + 2) / (|t| + 2)        *)
(*   (VK_INTEGRAND_BOUND_LEFT). A path integral over a segment is at most    *)
(*   the integral of a bound for the integrand, which is G(1) - G(0) if the  *)
(*   bound has a primitive G (VK_LINE_INTEGRAL_BOUND); here the primitive    *)
(*   is C (x + 1)^(9/20) log^2(Th t + 2) / 2 on each half of the side        *)
(*   (VK_LEFT_HALF). So the integral over the left side is at most           *)
(*   C (x + 1)^(9/20) log^2 Th (VK_LEFT_EDGE).                               *)
(* - The zeros. |D(rho)| <= sqrt(x + 1) / |rho| at a zero rho, as            *)
(*   Re rho = 1/2 (VK_KERNEL_AT_ZERO). The zeros with k <= |Im rho| < k + 1  *)
(*   lie in two windows of height one, where VK_XI_ZEROS_WINDOW counts       *)
(*   them, and |rho| >= (k + 1) / 3 there: the sum of m(rho) / |rho| over    *)
(*   them is at most C log(k + 3) / (k + 1) (VK_ZERO_RING). Summing over     *)
(*   the k < N with HARMONIC_LE_LOG (Sieve/nt.ml), the sum of m(rho) / |rho| *)
(*   over the zeros with |Im rho| < Th is at most C log^2 Th                 *)
(*   (VK_ZERO_SUM_NUM, VK_ZERO_SUM).                                         *)
(* - Together (VK_COMBINE, VK_EXPLICIT_ZEROS): for x >= 1, Th >= 6 and B as  *)
(*   above,                                                                  *)
(*       |P(x + 1) - P(x) - (x + 1/2)                                        *)
(*        + (sum of m(rho) D(rho), |Im rho| < Th)|                           *)
(*         <= 768 (x + 1)^3 / Th + 8 (B + 1) (x + 1)^3 / Th^2                *)
(*            + |integral of G over the left side|,                          *)
(*   an explicit formula for the trapezoid weight, truncated at Th. With     *)
(*   P(x + 1) - P(x) = psi(x) + e and the size of D at the zeros             *)
(*   (VK_EXPLICIT),                                                          *)
(*       |psi(x) - x| <= 768 (x + 1)^3 / Th + 8 (B + 1) (x + 1)^3 / Th^2     *)
(*                       + |integral of G over the left side|                *)
(*                       + sqrt(x + 1) (sum of m(rho)/|rho|, |Im rho| < Th)  *)
(*                       + log(x + 1) + 1/2.                                 *)
(* - The theorem. For x >= 2 let Th be a height between x^4 and x^4 + 1 with *)
(*   no zero of Z on the upper side and |L| <= C log^2(x^4 + 2) there        *)
(*   (VK_XI_LD_GOOD_HEIGHT). Then (x + 1)^3 <= 8 Th, log Th <= 5 log x and   *)
(*   log(x^4 + 2) <= 5 log x, and each of the six terms is at most a         *)
(*   constant times sqrt(x) log^2 x. The height is a power of x only so      *)
(*   that its logarithm is a multiple of log x; nothing is optimized.        *)
(* The Riemann hypothesis is used for the left side (no zero of Z on it,     *)
(* and in VK_XI_LD_LEFT), for the rectangle (the zeros are inside) and for   *)
(* the size of D at the zeros.                                               *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   VK_CPOW_SUC                     y^(s + 1) = y exp(s log y) for y > 0    *)
(*   VK_KERNEL_HOLOMORPHIC, VK_KERNEL_DIFFERENTIABLE                         *)
(*                                   the kernel in the half-plane Re s > 0   *)
(*   VK_MANGOLDT_BOUND, VK_LAMBDA_SERIES                                     *)
(*                                   the hypotheses of VK_RIGHT_EDGE_SERIES  *)
(*                                   for Lambda: A = k = 1, B = 12           *)
(*   VK_PERRON_INTEGRABLE            the integrands of VK_PERRON are path    *)
(*                                   integrable                              *)
(*   VK_VSUM_SCALE                   y times the Cesaro sum is P(y)          *)
(*   VK_XI_LD_CNJ                    L commutes with complex conjugation     *)
(*   VK_INTEGRAND_CONTINUOUS_LEFT    G is continuous on Re s = 9/20          *)
(*   VK_LOG_LE                       log y <= k log x for y <= x^k, x >= 2   *)
(*   VK_SUM_UNION_LE                 a sum over a union of two finite sets   *)
(*   VK_EXP_HALF_LOG                 exp(log(y) / 2) = sqrt y                *)
(*                                                                           *)
(* Needs: Sieve/perron.ml (PERRON_SERIES, KERNEL_HOLOMORPHIC,                *)
(* SIDE_INTEGRAL_BOUND, SEGMENT_COMPONENTS, SEGMENT_VERTICAL_LINE),          *)
(* Sieve/dseries.ml (LAMBDA_SERIES_BOUND, HOLOMORPHIC_DSERIES_ABS),          *)
(* Sieve/nt.ml (HARMONIC_LE_LOG, MANGOLDT_LE_LOG, FINITE_NUM_RANGE_LE),      *)
(* Sieve/zeta_window.ml (DSERIES_MANGOLDT_ZETA), Examples/mangoldt.ml        *)
(* (mangoldt, MANGOLDT_POS_LE, LOG_2_BOUNDS), Library/floor.ml (FLOOR,       *)
(* FLOOR_POS), ANT/algmisc.ml (REAL_LE_LMUL_ABS), Multivariate/cauchy.ml     *)
(* (path integrals) and Multivariate/realanalysis.ml                         *)
(* (REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS, REAL_DIFF_TAC) with the files      *)
(* below them; RH/rh_primes_zeta.ml (rh_primes_zeta_xi_ld,                   *)
(* rh_primes_zeta_order, rh_primes_zeta_res, RH_PRIMES_ZETA_ORDER,           *)
(* RH_PRIMES_ZETA_LOGDERIV, RH_PRIMES_ZETA_XI_ZEROS_FINITE,                  *)
(* RH_PRIMES_ZETA_XI_CNJ and the other facts on Z), RH/rh_rectangle.ml       *)
(* (rh_rectangle_path, RH_RECTANGLE_RESIDUES) and Extras/von_koch_zeta.ml    *)
(* (VK_XI_ZERO_HALF, VK_XI_LD_LEFT, VK_XI_LD_GOOD_HEIGHT,                    *)
(* VK_XI_ZEROS_WINDOW). The Riemann hypothesis, RH_MAIN_RIEMANN_HYPOTHESIS   *)
(* of RH/riemann_hypothesis.ml, is used through VK_XI_ZERO_HALF and          *)
(* VK_XI_LD_LEFT; that file is needed first, and its load reads all the      *)
(* others but Sieve/perron.ml and Extras/von_koch_zeta.ml.                   *)
(* Priority: complex. In the statements the height of the rectangle is       *)
(* written Th.                                                               *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/riemann_hypothesis.ml";;
type_invention_error := false;;
needs "Library/floor.ml";;
needs "Examples/mangoldt.ml";;
needs "ANT/algmisc.ml";;
needs "Multivariate/cauchy.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Sieve/nt.ml";;
needs "Sieve/dseries.ml";;
needs "Sieve/perron.ml";;
type_invention_error := false;;
needs "Sieve/zeta_window.ml";;
needs "RH/rh_primes_zeta.ml";;
needs "RH/rh_rectangle.ml";;
needs "Extras/von_koch_zeta.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The kernel of the trapezoid weight,                                       *)
(*     vk_kernel x s = ((x + 1)^(s + 1) - x^(s + 1)) / (s (s + 1)).          *)
(* A power of a positive real number is an exponential (VK_CPOW_SUC), so     *)
(* the kernel is the difference of two kernels of Sieve/perron.ml, with the  *)
(* factors x + 1 and x (VK_KERNEL_SPLIT).                                    *)
(* ------------------------------------------------------------------------- *)

let vk_kernel = new_definition
 `vk_kernel x s =
        (Cx(x + &1) cpow (s + Cx(&1)) - Cx x cpow (s + Cx(&1))) /
        (s * (s + Cx(&1)))`;;

let VK_CPOW_SUC = prove
 (`!y s. &0 < y ==> Cx y cpow (s + Cx(&1)) = Cx y * cexp(s * Cx(log y))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[cpow; CX_INJ; REAL_LT_IMP_NZ; GSYM CX_LOG;
               COMPLEX_ADD_RDISTRIB; CEXP_ADD; COMPLEX_MUL_LID; GSYM CX_EXP;
               EXP_LOG] THEN
  MATCH_ACCEPT_TAC COMPLEX_MUL_SYM);;

let VK_KERNEL_SPLIT = prove
 (`!x s. &0 < x
         ==> vk_kernel x s =
             Cx(x + &1) *
             cexp(s * Cx(log(x + &1))) / (s * (s + Cx(&1))) -
             Cx x * cexp(s * Cx(log x)) / (s * (s + Cx(&1)))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[vk_kernel; VK_CPOW_SUC;
               REAL_ARITH `&0 < x ==> &0 < x + &1`] THEN
  REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The trapezoid weight. With m = floor x the two sums run over 1..m + 1     *)
(* and over 1..m. For any sequence a the term of n = m + 1 is                *)
(* a(m + 1) (x - m), where 0 <= x - m < 1, and the other terms differ by     *)
(* a(n) (VK_TRAPEZOID_SERIES). For Lambda that term is e, and                *)
(* 0 <= Lambda(m + 1) <= log(m + 1) <= log(x + 1) (VK_TRAPEZOID).            *)
(* ------------------------------------------------------------------------- *)

let VK_TRAPEZOID_SERIES = prove
 (`!a x. &1 <= x
         ==> ?m. &m <= x /\ x < &m + &1 /\
                 vsum {n | 1 <= n /\ &n <= x + &1}
                      (\n. a n * Cx((x + &1) - &n)) -
                 vsum {n | 1 <= n /\ &n <= x} (\n. a n * Cx(x - &n)) =
                 vsum {n | 1 <= n /\ &n <= x} a + a(m + 1) * Cx(x - &m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `x:real` FLOOR_POS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  MP_TAC(SPEC `x:real` FLOOR) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!n. (&n <= x <=> n <= m) /\ (&n <= x + &1 <=> n <= m + 1)`
   (fun th -> REWRITE_TAC[th; GSYM numseg])
  THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM ADD1; VSUM_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC m`] THEN
  REWRITE_TAC[COMPLEX_RING `(a + b) - c = (a - c) + b`;
              GSYM VSUM_SUB_NUMSEG] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_SUC; CX_ADD; CX_SUB; ETA_AX;
              COMPLEX_RING `l * ((x + Cx(&1)) - n) - l * (x - n) = l`] THEN
  CONV_TAC COMPLEX_RING);;

let VK_TRAPEZOID = prove
 (`!x. &1 <= x
       ==> ?e. &0 <= e /\ e <= log(x + &1) /\
               vsum {n | 1 <= n /\ &n <= x + &1}
                    (\n. Cx(mangoldt n) * Cx((x + &1) - &n)) -
               vsum {n | 1 <= n /\ &n <= x}
                    (\n. Cx(mangoldt n) * Cx(x - &n)) =
               Cx(sum {n | 1 <= n /\ &n <= x} mangoldt + e)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\n:num. Cx(mangoldt n)`; `x:real`] VK_TRAPEZOID_SERIES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `mangoldt(m + 1) * (x - &m)` THEN
  ASM_REWRITE_TAC[VSUM_CX; CX_ADD; CX_MUL] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[MANGOLDT_POS_LE] THEN
    ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `log(&(m + 1)) * &1` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN
      SIMP_TAC[MANGOLDT_POS_LE; MANGOLDT_LE_LOG; ADD_EQ_0; ARITH_EQ] THEN
      ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_MUL_RID] THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN ASM_REAL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The two bounds for the kernel in Re s >= 0.                               *)
(* VK_KERNEL_DIFF: the function u |-> u^(s + 1) has the derivative           *)
(* (s + 1) u^s, of modulus at most |s + 1| (x + 1)^(Re s) on the segment     *)
(* from x to x + 1, which has the length 1 (COMPLEX_DIFFERENTIABLE_BOUND).   *)
(* VK_KERNEL_BOUND1 divides this by |s (s + 1)|.                             *)
(* VK_KERNEL_BOUND2 is the triangle inequality: both powers have modulus     *)
(* at most (x + 1)^(Re s + 1).                                               *)
(* ------------------------------------------------------------------------- *)

let VK_KERNEL_DIFF = prove
 (`!x s. &1 <= x /\ &0 <= Re s
         ==> norm(Cx(x + &1) cpow (s + Cx(&1)) - Cx x cpow (s + Cx(&1)))
             <= norm(s + Cx(&1)) * exp(Re s * log(x + &1))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\z:complex. z cpow (s + Cx(&1))`;
                 `\z:complex. (s + Cx(&1)) * z cpow s`;
                 `segment[Cx x,Cx(x + &1)]`;
                 `norm(s + Cx(&1)) * exp(Re s * log(x + &1))`]
        COMPLEX_DIFFERENTIABLE_BOUND) THEN
  REWRITE_TAC[CONVEX_SEGMENT] THEN ANTS_TAC THENL
   [X_GEN_TAC `z:complex` THEN
    DISCH_THEN(MP_TAC o MATCH_MP IN_SEGMENT_RE_IM) THEN
    REWRITE_TAC[RE_CX; IM_CX] THEN STRIP_TAC THEN
    SUBGOAL_THEN `Im z = &0 /\ x <= Re z /\ Re z <= x + &1 /\ &0 < Re z`
    STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `real z` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[real]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_AT_WITHIN THEN
      MP_TAC(ISPECL [`s + Cx(&1)`; `z:complex`]
        HAS_COMPLEX_DERIVATIVE_CPOW) THEN
      ASM_REWRITE_TAC[COMPLEX_RING `(s + Cx(&1)) - Cx(&1) = s`];
      REWRITE_TAC[COMPLEX_NORM_MUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      REWRITE_TAC[NORM_POS_LE] THEN
      ASM_SIMP_TAC[NORM_CPOW_REAL; REAL_EXP_MONO_LE] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(MP_TAC o SPECL [`Cx(x + &1)`; `Cx x`]) THEN
    REWRITE_TAC[ENDS_IN_SEGMENT; GSYM CX_SUB; COMPLEX_NORM_CX] THEN
    REWRITE_TAC[REAL_ARITH `abs((x + &1) - x) = &1`; REAL_MUL_RID]]);;

let VK_KERNEL_BOUND1 = prove
 (`!x s. &1 <= x /\ &0 <= Re s /\ ~(s = Cx(&0))
         ==> norm(vk_kernel x s) <= exp(Re s * log(x + &1)) / norm s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < norm s /\ &0 < norm(s + Cx(&1))` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_NORM_NZ] THEN
    DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN
    REWRITE_TAC[RE_ADD; RE_CX] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[vk_kernel; COMPLEX_NORM_DIV; COMPLEX_NORM_MUL;
               REAL_LE_LDIV_EQ; REAL_LT_MUL] THEN
  SUBGOAL_THEN
   `exp(Re s * log(x + &1)) / norm s * norm s * norm(s + Cx(&1)) =
    norm(s + Cx(&1)) * exp(Re s * log(x + &1))`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < norm(s:complex)` THEN CONV_TAC REAL_FIELD;
    ASM_SIMP_TAC[VK_KERNEL_DIFF]]);;

let VK_KERNEL_BOUND2 = prove
 (`!x s. &1 <= x /\ &0 <= Re s
         ==> norm(vk_kernel x s)
             <= &2 * exp((Re s + &1) * log(x + &1)) /
                norm(s * (s + Cx(&1)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[vk_kernel; COMPLEX_NORM_DIV; real_div; REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_LE_INV_EQ; NORM_POS_LE] THEN
  MATCH_MP_TAC(NORM_ARITH
   `norm a = e /\ norm b <= e ==> norm(a - b:complex) <= &2 * e`) THEN
  ASM_SIMP_TAC[NORM_CPOW_REAL; REAL_CX; RE_CX; RE_ADD;
               REAL_ARITH `&1 <= x ==> &0 < x /\ &0 < x + &1`] THEN
  REWRITE_TAC[REAL_EXP_MONO_LE] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The kernel is holomorphic in Re s > 0 (KERNEL_HOLOMORPHIC of              *)
(* Sieve/perron.ml for its two parts), and its value at 1 is                 *)
(* ((x + 1)^2 - x^2) / 2 = x + 1/2.                                          *)
(* ------------------------------------------------------------------------- *)

let VK_KERNEL_HOLOMORPHIC = prove
 (`!x. &0 < x ==> vk_kernel x holomorphic_on {s | Re s > &0}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HOLOMORPHIC_TRANSFORM THEN
  EXISTS_TAC
   `\s. Cx(x + &1) * cexp(s * Cx(log(x + &1))) / (s * (s + Cx(&1))) -
        Cx x * cexp(s * Cx(log x)) / (s * (s + Cx(&1)))` THEN
  ASM_SIMP_TAC[VK_KERNEL_SPLIT] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN CONJ_TAC THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
  MATCH_MP_TAC KERNEL_HOLOMORPHIC THEN REWRITE_TAC[IN_ELIM_THM; real_gt] THEN
  X_GEN_TAC `s:complex` THEN DISCH_TAC THEN CONJ_TAC THEN
  DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN REWRITE_TAC[RE_NEG; RE_CX] THEN
  ASM_REAL_ARITH_TAC);;

let VK_KERNEL_DIFFERENTIABLE = prove
 (`!x z. &0 < x /\ &0 < Re z ==> vk_kernel x complex_differentiable at z`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
  EXISTS_TAC `{s | Re s > &0}` THEN
  ASM_SIMP_TAC[VK_KERNEL_HOLOMORPHIC; OPEN_HALFSPACE_RE_GT; IN_ELIM_THM;
               real_gt]);;

let VK_KERNEL_AT_1 = prove
 (`!x. &0 < x ==> vk_kernel x (Cx(&1)) = Cx(x + &1 / &2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[vk_kernel; GSYM CX_ADD] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  ASM_SIMP_TAC[CPOW_N; CX_INJ;
               REAL_ARITH `&0 < x ==> ~(x + &1 = &0) /\ ~(x = &0)`] THEN
  REWRITE_TAC[GSYM CX_POW; GSYM CX_SUB; GSYM CX_MUL; GSYM CX_DIV; CX_INJ] THEN
  CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The integrand, vk_integrand x s = (1/(s - 1) - L(s)) vk_kernel x s.       *)
(* For Re s > 1 the first factor is -zeta'/zeta(s)                           *)
(* (RH_PRIMES_ZETA_LOGDERIV), the Dirichlet series of Lambda                 *)
(* (DSERIES_MANGOLDT_ZETA of Sieve/zeta_window.ml). The integrand is         *)
(* differentiable at the points of Re s > 0 other than 1 and the zeros of    *)
(* Z.                                                                        *)
(* ------------------------------------------------------------------------- *)

let vk_integrand = new_definition
 `vk_integrand x s =
        (Cx(&1) / (s - Cx(&1)) - rh_primes_zeta_xi_ld s) * vk_kernel x s`;;

let VK_INTEGRAND_DSERIES = prove
 (`!x s. &1 < Re s
         ==> vk_integrand x s =
             dseries (\n. Cx(mangoldt n)) s * vk_kernel x s`,
  SIMP_TAC[vk_integrand; rh_primes_zeta_xi_ld; DSERIES_MANGOLDT_ZETA;
           RH_PRIMES_ZETA_LOGDERIV] THEN
  REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING);;

let VK_INTEGRAND_DIFFERENTIABLE = prove
 (`!x z. &0 < x /\ &0 < Re z /\ ~(z = Cx(&1)) /\
         ~(rh_zeta_continuation z = Cx(&0))
         ==> vk_integrand x complex_differentiable at z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `vk_integrand x =
    \s. (Cx(&1) / (s - Cx(&1)) - rh_primes_zeta_xi_ld s) * vk_kernel x s`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; vk_integrand]; ALL_TAC] THEN
  MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_MUL_AT THEN CONJ_TAC THENL
   [MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_SUB THEN CONJ_TAC THENL
     [MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_DIV_AT THEN
      ASM_SIMP_TAC[COMPLEX_DIFFERENTIABLE_SUB; COMPLEX_DIFFERENTIABLE_ID;
                   COMPLEX_DIFFERENTIABLE_CONST; COMPLEX_SUB_0];
      REWRITE_TAC[ETA_AX] THEN
      ASM_SIMP_TAC[RH_PRIMES_ZETA_XI_LD_DIFFERENTIABLE]];
    REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[VK_KERNEL_DIFFERENTIABLE]]);;

(* ------------------------------------------------------------------------- *)
(* The poles of the integrand in Re s > 0 are simple. At a point z,          *)
(*     (s - z) G(s) = ((s - z)/(s - 1) - (s - z) L(s)) D(s),                 *)
(* where (s - z)/(s - 1) tends to 1 if z = 1 and to 0 otherwise,             *)
(* (s - z) L(s) tends to the order of Z at z (RH_PRIMES_ZETA_ORDER), which   *)
(* is 0 at z = 1, and D is continuous. So the limit is D(z) times            *)
(* rh_primes_zeta_res z, which is 1 at z = 1 and minus the order of Z at z   *)
(* otherwise.                                                                *)
(* ------------------------------------------------------------------------- *)

let VK_INTEGRAND_RESIDUE = prove
 (`!x z. &0 < x /\ &0 < Re z
         ==> ((\s. (s - z) * vk_integrand x s) -->
              rh_primes_zeta_res z * vk_kernel x z) (at z)`,
  REPEAT STRIP_TAC THEN
  X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC
   (SPEC `z:complex` RH_PRIMES_ZETA_ORDER) THEN
  SUBGOAL_THEN `((\s:complex. s - z) --> Cx(&0)) (at z)` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`at (z:complex)`; `\s:complex. s`; `\s:complex. (z:complex)`;
      `z:complex`; `z:complex`] LIM_SUB) THEN
    REWRITE_TAC[LIM_AT_ID; LIM_CONST; COMPLEX_SUB_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\s. ((s - z) / (s - Cx(&1)) -
           (s - z) * complex_derivative rh_zeta_continuation s /
                     rh_zeta_continuation s) * vk_kernel x s) -->
     ((if z = Cx(&1) then Cx(&1) else Cx(&0)) -
      Cx(&(rh_primes_zeta_order z))) * vk_kernel x z) (at z)`
  MP_TAC THENL
   [MATCH_MP_TAC LIM_COMPLEX_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC LIM_SUB THEN ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THENL
       [FIRST_X_ASSUM SUBST_ALL_TAC THEN
        MATCH_MP_TAC LIM_TRANSFORM_AT THEN
        MAP_EVERY EXISTS_TAC [`\s:complex. Cx(&1)`; `&1`] THEN
        REWRITE_TAC[LIM_CONST; REAL_LT_01; GSYM DIST_NZ] THEN
        X_GEN_TAC `w:complex` THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
        CONV_TAC COMPLEX_FIELD;
        MP_TAC(ISPECL [`at (z:complex)`; `\s:complex. s - z`;
                       `\s:complex. s - Cx(&1)`; `Cx(&0)`; `z - Cx(&1)`]
          LIM_COMPLEX_DIV) THEN
        ASM_SIMP_TAC[COMPLEX_SUB_0; complex_div; COMPLEX_MUL_LZERO; LIM_SUB;
                     LIM_AT_ID; LIM_CONST]];
      REWRITE_TAC[ETA_AX; GSYM CONTINUOUS_AT] THEN
      MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN
      ASM_SIMP_TAC[VK_KERNEL_DIFFERENTIABLE]];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; vk_integrand; rh_primes_zeta_xi_ld;
                complex_div] THEN
    CONV_TAC COMPLEX_RING;
    AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[rh_primes_zeta_res] THEN
    COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_SUB_LZERO] THEN
    SUBGOAL_THEN `rh_primes_zeta_order z = 0`
     (fun th -> REWRITE_TAC[th; COMPLEX_SUB_RZERO]) THEN
    ASM_REWRITE_TAC[RH_PRIMES_ZETA_XI_ONE] THEN
    CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* Perron's formula on the line Re s = 2 for a sequence a.                   *)
(* PERRON_SERIES asks for a bound A (1 + log n)^k for the coefficients and   *)
(* for a bound B for the sums of |a n| n^(-c), here with c = 2. For the von  *)
(* Mangoldt function A = k = 1 (VK_MANGOLDT_BOUND) and B = 12                *)
(* (VK_LAMBDA_SERIES, by LAMBDA_SERIES_BOUND and exp(1/2) <= 2).             *)
(* VK_PERRON is the formula, with the error 32 B y^2 / Th.                   *)
(* VK_PERRON_INTEGRABLE: its integrand is continuous on the line, as the     *)
(* Dirichlet series is holomorphic in Re s > 1.                              *)
(* VK_VSUM_SCALE: y times the Cesaro sum of PERRON_SERIES is the sum of      *)
(* a(n) (y - n).                                                             *)
(* ------------------------------------------------------------------------- *)

let VK_MANGOLDT_BOUND = prove
 (`!n. 1 <= n ==> norm(Cx(mangoldt n)) <= &1 * (&1 + log(&n)) pow 1`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_CX; REAL_POW_1; REAL_MUL_LID] THEN
  MP_TAC(SPEC `n:num` MANGOLDT_LE_LOG) THEN
  MP_TAC(SPEC `n:num` MANGOLDT_POS_LE) THEN
  ASM_SIMP_TAC[ARITH_RULE `1 <= n ==> ~(n = 0)`] THEN REAL_ARITH_TAC);;

let VK_LAMBDA_SERIES = prove
 (`!N. sum(1..N) (\n. norm(Cx(mangoldt n)) * &n rpow (-- &2)) <= &12`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`\n:num. Cx(&1)`; `&2`; `N:num`] LAMBDA_SERIES_BOUND) THEN
  REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM; REAL_LE_REFL;
              COMPLEX_MUL_RID] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  MP_TAC(SPEC `&1 / &2` REAL_EXP_BOUND_LEMMA) THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC);;

let VK_PERRON = prove
 (`!a A k B y Th.
        (!n. 1 <= n ==> norm(a n) <= A * (&1 + log(&n)) pow k) /\
        (!N. sum(1..N) (\n. norm(a n) * &n rpow (-- &2)) <= B) /\
        &0 < y /\ &6 <= Th
        ==> norm(path_integral
                   (linepath(Cx(&2) - ii * Cx Th,Cx(&2) + ii * Cx Th))
                   (\s. dseries a s *
                        cexp(s * Cx(log y)) / (s * (s + Cx(&1)))) -
                 Cx(&2) * Cx pi * ii *
                 vsum {n | 1 <= n /\ &n <= y} (\n. a n * Cx(&1 - &n / y)))
            <= &32 * B * y pow 2 / Th`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`a:num->complex`; `A:real`; `k:num`; `y:real`; `&2`;
                 `Th:real`; `B:real`] PERRON_SERIES) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[REAL_EXP_N; EXP_LOG] THEN REWRITE_TAC[real_div] THEN
  REAL_ARITH_TAC);;

let VK_PERRON_INTEGRABLE = prove
 (`!a A k y Th.
        (!n. 1 <= n ==> norm(a n) <= A * (&1 + log(&n)) pow k)
        ==> (\s. dseries a s * cexp(s * Cx(log y)) / (s * (s + Cx(&1))))
            path_integrable_on
            linepath(Cx(&2) - ii * Cx Th,Cx(&2) + ii * Cx Th)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP HOLOMORPHIC_DSERIES_ABS) THEN
  MATCH_MP_TAC PATH_INTEGRABLE_CONTINUOUS_LINEPATH THEN
  MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `{s | Re s > &1}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_IMP_CONTINUOUS_ON THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN ASM_REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC KERNEL_HOLOMORPHIC THEN REWRITE_TAC[IN_ELIM_THM; real_gt] THEN
    X_GEN_TAC `s:complex` THEN DISCH_TAC THEN CONJ_TAC THEN
    DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN REWRITE_TAC[RE_NEG; RE_CX] THEN
    ASM_REAL_ARITH_TAC;
    REWRITE_TAC[SUBSET; IN_ELIM_THM; real_gt] THEN X_GEN_TAC `s:complex` THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP SEGMENT_VERTICAL_LINE) THEN
    REAL_ARITH_TAC]);;

let VK_VSUM_SCALE = prove
 (`!f y. &0 < y
         ==> Cx y * vsum {n | 1 <= n /\ &n <= y} (\n. f n * Cx(&1 - &n / y)) =
             vsum {n | 1 <= n /\ &n <= y} (\n. f n * Cx(y - &n))`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUM_RANGE_LE] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  REWRITE_TAC[CX_SUB; CX_DIV] THEN
  SUBGOAL_THEN `~(Cx y = Cx(&0))` MP_TAC THENL
   [REWRITE_TAC[CX_INJ] THEN ASM_REAL_ARITH_TAC; CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The right side of the rectangle.                                          *)
(* VK_RIGHT_EDGE_SERIES, for a sequence a as in VK_PERRON: the Dirichlet     *)
(* series of a times the kernel is (x + 1) F(x + 1) - x F(x), where F(y) is  *)
(* the integrand of VK_PERRON. The two integrals exist, and VK_PERRON and    *)
(* VK_VSUM_SCALE give them as 2 pi i times the sum of a(n) (x + 1 - n) over  *)
(* the n <= x + 1 and the sum of a(n) (x - n) over the n <= x, with the      *)
(* errors 32 B (x + 1)^3 / Th and 32 B x^3 / Th; and B >= 0, as the sum for  *)
(* N = 0 is empty.                                                           *)
(* VK_RIGHT_EDGE_WEIGHTED: the von Mangoldt function, where B = 12. On       *)
(* Re s = 2 the integrand is its Dirichlet series times the kernel           *)
(* (VK_INTEGRAND_DSERIES).                                                   *)
(* VK_RIGHT_EDGE: the two sums are those of VK_TRAPEZOID.                    *)
(* ------------------------------------------------------------------------- *)

let VK_RIGHT_EDGE_SERIES = prove
 (`!a A k B.
        (!n. 1 <= n ==> norm(a n) <= A * (&1 + log(&n)) pow k) /\
        (!N. sum(1..N) (\n. norm(a n) * &n rpow (-- &2)) <= B)
        ==> !x Th. &1 <= x /\ &6 <= Th
                   ==> norm(path_integral
                              (linepath(Cx(&2) + ii * Cx(--Th),
                                        Cx(&2) + ii * Cx Th))
                              (\s. dseries a s * vk_kernel x s) -
                            Cx(&2) * Cx pi * ii *
                            (vsum {n | 1 <= n /\ &n <= x + &1}
                                  (\n. a n * Cx((x + &1) - &n)) -
                             vsum {n | 1 <= n /\ &n <= x}
                                  (\n. a n * Cx(x - &n))))
                       <= &64 * B * (x + &1) pow 3 / Th`,
  REWRITE_TAC[CX_NEG; COMPLEX_MUL_RNEG; GSYM complex_sub] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < x /\ &0 < x + &1 /\ &0 < Th` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= B` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUM_TRIV_NUMSEG; ARITH_RULE `0 < 1`]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM VK_VSUM_SCALE] THEN
  MP_TAC(ISPECL [`a:num->complex`; `A:real`; `k:num`; `B:real`; `x + &1`;
                 `Th:real`] VK_PERRON) THEN
  MP_TAC(ISPECL [`a:num->complex`; `A:real`; `k:num`; `B:real`; `x:real`;
                 `Th:real`] VK_PERRON) THEN
  MP_TAC(ISPECL [`a:num->complex`; `A:real`; `k:num`; `x + &1`; `Th:real`]
        VK_PERRON_INTEGRABLE) THEN
  MP_TAC(ISPECL [`a:num->complex`; `A:real`; `k:num`; `x:real`; `Th:real`]
        VK_PERRON_INTEGRABLE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `L = linepath(Cx(&2) - ii * Cx Th,Cx(&2) + ii * Cx Th)` THEN
  ABBREV_TAC
   `G = \y s. dseries a s * cexp(s * Cx(log y)) / (s * (s + Cx(&1)))` THEN
  SUBGOAL_THEN
   `!y. (\s. dseries a s * cexp(s * Cx(log y)) / (s * (s + Cx(&1)))) = G y`
   (fun th -> REWRITE_TAC[th])
  THENL [EXPAND_TAC "G" THEN REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `path_integral L (\s. dseries a s * vk_kernel x s) =
    Cx(x + &1) * path_integral L (G(x + &1)) -
    Cx x * path_integral L ((G:real->complex->complex) x)`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `path_integral L
       (\s. Cx(x + &1) * (G:real->complex->complex) (x + &1) s -
            Cx x * G x s)` THEN
    CONJ_TAC THENL
     [AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN EXPAND_TAC "G" THEN
      ASM_SIMP_TAC[VK_KERNEL_SPLIT] THEN CONV_TAC COMPLEX_RING;
      ASM_SIMP_TAC[PATH_INTEGRAL_SUB; PATH_INTEGRAL_COMPLEX_LMUL;
                   PATH_INTEGRABLE_COMPLEX_LMUL; ETA_AX]];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(x + &1) * &32 * B * (x + &1) pow 2 / Th +
              x * &32 * B * x pow 2 / Th` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(NORM_ARITH
     `!a b:complex. u = a - b /\ norm a <= p /\ norm b <= q
                    ==> norm u <= p + q`) THEN
    EXISTS_TAC
     `Cx(x + &1) *
      (path_integral L ((G:real->complex->complex) (x + &1)) -
       Cx(&2) * Cx pi * ii *
       vsum {n | 1 <= n /\ &n <= x + &1}
            (\n. a n * Cx(&1 - &n / (x + &1))))` THEN
    EXISTS_TAC
     `Cx x *
      (path_integral L ((G:real->complex->complex) x) -
       Cx(&2) * Cx pi * ii *
       vsum {n | 1 <= n /\ &n <= x} (\n. a n * Cx(&1 - &n / x)))` THEN
    CONJ_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`] THEN
    CONJ_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; GSYM COMPLEX_NORM_MUL];
    SUBGOAL_THEN `B * x pow 3 <= B * (x + &1) pow 3` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(x + &1) * &32 * B * (x + &1) pow 2 / Th +
      x * &32 * B * x pow 2 / Th =
      (&32 * (B * (x + &1) pow 3 + B * x pow 3)) / Th /\
      &64 * B * (x + &1) pow 3 / Th = (&64 * B * (x + &1) pow 3) / Th`
     (CONJUNCTS_THEN SUBST1_TAC)
    THENL [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN REAL_ARITH_TAC]);;

let VK_RIGHT_EDGE_WEIGHTED = prove
 (`!x Th. &1 <= x /\ &6 <= Th
          ==> norm(path_integral
                     (linepath(Cx(&2) + ii * Cx(--Th),Cx(&2) + ii * Cx Th))
                     (vk_integrand x) -
                   Cx(&2) * Cx pi * ii *
                   (vsum {n | 1 <= n /\ &n <= x + &1}
                         (\n. Cx(mangoldt n) * Cx((x + &1) - &n)) -
                    vsum {n | 1 <= n /\ &n <= x}
                         (\n. Cx(mangoldt n) * Cx(x - &n))))
              <= &768 * (x + &1) pow 3 / Th`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\n:num. Cx(mangoldt n)`; `&1`; `1`; `&12`]
        VK_RIGHT_EDGE_SERIES) THEN
  REWRITE_TAC[VK_MANGOLDT_BOUND; VK_LAMBDA_SERIES] THEN
  DISCH_THEN(MP_TAC o SPECL [`x:real`; `Th:real`]) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THENL
   [AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC PATH_INTEGRAL_EQ THEN
    REWRITE_TAC[PATH_IMAGE_LINEPATH; CX_NEG; COMPLEX_MUL_RNEG;
                GSYM complex_sub] THEN
    X_GEN_TAC `s:complex` THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP SEGMENT_VERTICAL_LINE) THEN
    ASM_SIMP_TAC[VK_INTEGRAND_DSERIES; REAL_ARITH `&1 < &2`];
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC]);;

let VK_RIGHT_EDGE = prove
 (`!x Th. &1 <= x /\ &6 <= Th
          ==> ?e. &0 <= e /\ e <= log(x + &1) /\
                  norm(path_integral
                         (linepath(Cx(&2) + ii * Cx(--Th),
                                   Cx(&2) + ii * Cx Th))
                         (vk_integrand x) -
                       Cx(&2) * Cx pi * ii *
                       Cx(sum {n | 1 <= n /\ &n <= x} mangoldt + e))
                  <= &768 * (x + &1) pow 3 / Th`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `x:real` VK_TRAPEZOID) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `e:real` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[VK_RIGHT_EDGE_WEIGHTED]);;

(* ------------------------------------------------------------------------- *)
(* The zeros of Z in Re s > 0 with |Im s| < Th are finite in number: they    *)
(* have the real part 1/2 (VK_XI_ZERO_HALF, the Riemann hypothesis), so      *)
(* they lie in a disc, where RH_PRIMES_ZETA_XI_ZEROS_FINITE applies.         *)
(* ------------------------------------------------------------------------- *)

let VK_ZEROS_FINITE = prove
 (`!Th. FINITE {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
                    abs(Im z) < Th}`,
  GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{z | z IN cball(Cx(&0),abs Th + &1) /\
                   rh_zeta_continuation z = Cx(&0)}` THEN
  SIMP_TAC[RH_PRIMES_ZETA_XI_ZEROS_FINITE; COMPACT_CBALL] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_CBALL; dist; COMPLEX_SUB_LZERO;
              NORM_NEG] THEN
  X_GEN_TAC `z:complex` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `z:complex` COMPLEX_NORM_LE_RE_IM) THEN
  MP_TAC(SPEC `z:complex` VK_XI_ZERO_HALF) THEN ASM_REWRITE_TAC[] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The symmetry under complex conjugation. A point z with |Im z| = Th is     *)
(* Re z + i Th or the conjugate of it, and Z and L commute with the          *)
(* conjugation (RH_PRIMES_ZETA_XI_CNJ, VK_XI_LD_CNJ): Z(z) = 0 exactly if    *)
(* Z(Re z + i Th) = 0, and |L(z)| = |L(Re z + i Th)|.                        *)
(* ------------------------------------------------------------------------- *)

let VK_XI_LD_CNJ = prove
 (`!s. rh_primes_zeta_xi_ld(cnj s) = cnj(rh_primes_zeta_xi_ld s)`,
  REWRITE_TAC[rh_primes_zeta_xi_ld; RH_PRIMES_ZETA_XI_CNJ;
              RH_PRIMES_ZETA_XI_DERIV_CNJ; CNJ_DIV]);;

let VK_HEIGHT_SYM = prove
 (`!Th z. abs(Im z) = Th
          ==> (rh_zeta_continuation z = Cx(&0) <=>
               rh_zeta_continuation(Cx(Re z) + ii * Cx Th) = Cx(&0)) /\
              norm(rh_primes_zeta_xi_ld z) =
              norm(rh_primes_zeta_xi_ld(Cx(Re z) + ii * Cx Th))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `z = Cx(Re z) + ii * Cx Th \/ z = cnj(Cx(Re z) + ii * Cx Th)`
  MP_TAC THENL
   [REWRITE_TAC[COMPLEX_EQ; RE_CNJ; IM_CNJ; RE_ADD; IM_ADD; RE_CX; IM_CX;
                RE_MUL_II; IM_MUL_II] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `w = Cx(Re z) + ii * Cx Th` THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
  REWRITE_TAC[RH_PRIMES_ZETA_XI_CNJ; VK_XI_LD_CNJ; COMPLEX_NORM_CNJ;
              CNJ_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* The residue theorem on the rectangle [9/20,2] x [-Th,Th], for the set     *)
(* of the point 1 and the zeros of Z in Re s > 0 with |Im s| < Th. These     *)
(* points are inside (their real parts are 1 and 1/2). The integrand is      *)
(* differentiable at the other points of the closed rectangle: a zero of Z   *)
(* with |Im s| < Th is in the set, and on the upper and the lower side Z     *)
(* has no zero by the hypothesis and VK_HEIGHT_SYM. The residues are those   *)
(* of VK_INTEGRAND_RESIDUE; their sum is D(1) = x + 1/2 minus the sum over   *)
(* the zeros.                                                                *)
(* ------------------------------------------------------------------------- *)

let VK_RESIDUES = prove
 (`!x Th. &1 <= x /\ &0 < Th /\
          (!u. &9 / &20 <= u /\ u <= &2
               ==> ~(rh_zeta_continuation(Cx u + ii * Cx Th) = Cx(&0)))
          ==> (vk_integrand x has_path_integral
               Cx(&2) * Cx pi * ii *
               (Cx(x + &1 / &2) -
                vsum {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
                          abs(Im z) < Th}
                     (\z. Cx(&(rh_primes_zeta_order z)) * vk_kernel x z)))
              (rh_rectangle_path (&9 / &20) (&2) (--Th) Th)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `Zs = {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
              abs(Im z) < Th}` THEN
  SUBGOAL_THEN
   `FINITE(Zs:complex->bool) /\
    (!z. z IN Zs <=>
         rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\ abs(Im z) < Th)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Zs" THEN REWRITE_TAC[VK_ZEROS_FINITE; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`vk_integrand x`; `\z. rh_primes_zeta_res z * vk_kernel x z`;
    `Cx(&1) INSERT Zs`; `&9 / &20:real`; `&2:real`; `--Th:real`; `Th:real`]
   RH_RECTANGLE_RESIDUES) THEN
  ASM_REWRITE_TAC[FINITE_INSERT; IN_INSERT] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC;
      X_GEN_TAC `z:complex` THEN STRIP_TAC THENL
       [ASM_REWRITE_TAC[RE_CX; IM_CX] THEN ASM_REAL_ARITH_TAC;
        MP_TAC(SPEC `z:complex` VK_XI_ZERO_HALF) THEN ASM_REWRITE_TAC[] THEN
        ASM_REAL_ARITH_TAC];
      X_GEN_TAC `z:complex` THEN
      REWRITE_TAC[TAUT `~(a \/ b) <=> ~a /\ ~b`] THEN
      STRIP_TAC THEN MATCH_MP_TAC VK_INTEGRAND_DIFFERENTIABLE THEN
      ASM_REWRITE_TAC[] THEN
      (CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
      ASM_CASES_TAC `abs(Im z) < Th` THENL
       [ASM_MESON_TAC[REAL_ARITH `&9 / &20 <= r ==> &0 < r`];
        MP_TAC(SPECL [`Th:real`; `z:complex`] VK_HEIGHT_SYM) THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC VK_INTEGRAND_RESIDUE THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(DISJ_CASES_THEN MP_TAC) THEN
      SIMP_TAC[RE_CX; REAL_LT_01]];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REPEAT AP_TERM_TAC THEN
  ASM_SIMP_TAC[VSUM_CLAUSES] THEN
  ASM_REWRITE_TAC[RH_PRIMES_ZETA_XI_ONE; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ] THEN
  ASM_SIMP_TAC[rh_primes_zeta_res; VK_KERNEL_AT_1; COMPLEX_MUL_LID] THEN
  REWRITE_TAC[COMPLEX_RING `a + b = a - c <=> b = --c`; GSYM VSUM_NEG] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `z:complex` THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN COND_CASES_TAC THENL
   [UNDISCH_TAC `rh_zeta_continuation z = Cx(&0)` THEN
    ASM_REWRITE_TAC[RH_PRIMES_ZETA_XI_ONE; CX_INJ] THEN REAL_ARITH_TAC;
    CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* An integral over the boundary of a rectangle is the sum of the integrals  *)
(* over the four sides, and these exist (PATH_INTEGRABLE_JOIN,               *)
(* PATH_INTEGRAL_JOIN).                                                      *)
(* ------------------------------------------------------------------------- *)

let VK_RECTANGLE_SIDES = prove
 (`!f i a b c d.
        (f has_path_integral i) (rh_rectangle_path a b c d)
        ==> f path_integrable_on linepath(Cx a + ii * Cx c,Cx b + ii * Cx c) /\
            f path_integrable_on linepath(Cx b + ii * Cx c,Cx b + ii * Cx d) /\
            f path_integrable_on linepath(Cx b + ii * Cx d,Cx a + ii * Cx d) /\
            f path_integrable_on linepath(Cx a + ii * Cx d,Cx a + ii * Cx c) /\
            path_integral (linepath(Cx a + ii * Cx c,Cx b + ii * Cx c)) f +
            path_integral (linepath(Cx b + ii * Cx c,Cx b + ii * Cx d)) f +
            path_integral (linepath(Cx b + ii * Cx d,Cx a + ii * Cx d)) f +
            path_integral (linepath(Cx a + ii * Cx d,Cx a + ii * Cx c)) f = i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_rectangle_path] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PATH_INTEGRAL_UNIQUE) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP HAS_PATH_INTEGRAL_INTEGRABLE) THEN
  SIMP_TAC[PATH_INTEGRABLE_JOIN; VALID_PATH_JOIN; VALID_PATH_LINEPATH;
           PATHSTART_JOIN; PATHFINISH_JOIN; PATHSTART_LINEPATH;
           PATHFINISH_LINEPATH] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[PATH_INTEGRAL_JOIN; PATH_INTEGRABLE_JOIN; VALID_PATH_JOIN;
               VALID_PATH_LINEPATH; PATHSTART_JOIN; PATHFINISH_JOIN;
               PATHSTART_LINEPATH; PATHFINISH_LINEPATH]);;

(* ------------------------------------------------------------------------- *)
(* The upper and the lower side of the rectangle, at a height Th >= 2 with   *)
(* |L(u + i Th)| <= B for 9/20 <= u <= 2. At a point s of either side        *)
(* |1/(s - 1)| <= 1 and |L(s)| <= B (VK_HEIGHT_SYM), and                     *)
(* |D(s)| <= 2 (x + 1)^3 / Th^2 by VK_KERNEL_BOUND2, as |s| and |s + 1| are  *)
(* at least Th (VK_INTEGRAND_BOUND_HORIZONTAL). The side has a length of     *)
(* at most 2 (VK_HORIZONTAL_EDGE, by SIDE_INTEGRAL_BOUND of                  *)
(* Sieve/perron.ml).                                                         *)
(* ------------------------------------------------------------------------- *)

let VK_INTEGRAND_BOUND_HORIZONTAL = prove
 (`!x Th B s.
        &1 <= x /\ &2 <= Th /\ &9 / &20 <= Re s /\ Re s <= &2 /\
        abs(Im s) = Th /\ norm(rh_primes_zeta_xi_ld s) <= B
        ==> norm(vk_integrand x s)
            <= (B + &1) * &2 * (x + &1) pow 3 / Th pow 2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[vk_integrand; COMPLEX_NORM_MUL] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE] THEN CONJ_TAC THENL
   [MATCH_MP_TAC(NORM_ARITH
     `norm a <= &1 /\ norm b <= B ==> norm(a - b:complex) <= B + &1`) THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
    SUBGOAL_THEN `&1 <= norm(s - Cx(&1))` ASSUME_TAC THENL
     [MP_TAC(SPEC `s - Cx(&1)` COMPLEX_NORM_GE_RE_IM) THEN
      REWRITE_TAC[IM_SUB; IM_CX; REAL_SUB_RZERO] THEN ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&1 <= n ==> &0 < n`] THEN
      ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `&2 * exp((Re s + &1) * log(x + &1)) /
                norm(s * (s + Cx(&1)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VK_KERNEL_BOUND2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    REWRITE_TAC[REAL_EXP_POS_LE; REAL_LE_INV_EQ; NORM_POS_LE] THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN `(x + &1) pow 3 = exp(&3 * log(x + &1))` SUBST1_TAC THENL
       [ASM_SIMP_TAC[REAL_EXP_N; EXP_LOG;
                     REAL_ARITH `&1 <= x ==> &0 < x + &1`];
        REWRITE_TAC[REAL_EXP_MONO_LE] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
        CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; REAL_POW_2] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN
      MP_TAC(SPEC `s:complex` COMPLEX_NORM_GE_RE_IM) THEN
      MP_TAC(SPEC `s + Cx(&1)` COMPLEX_NORM_GE_RE_IM) THEN
      REWRITE_TAC[IM_ADD; IM_CX; REAL_ADD_RID] THEN ASM_REAL_ARITH_TAC]]);;

let VK_HORIZONTAL_EDGE = prove
 (`!x Th B t a b.
        &1 <= x /\ &2 <= Th /\ abs t = Th /\
        &9 / &20 <= a /\ a <= &2 /\ &9 / &20 <= b /\ b <= &2 /\
        (!u. &9 / &20 <= u /\ u <= &2
             ==> norm(rh_primes_zeta_xi_ld(Cx u + ii * Cx Th)) <= B) /\
        vk_integrand x path_integrable_on
        linepath(Cx a + ii * Cx t,Cx b + ii * Cx t)
        ==> norm(path_integral (linepath(Cx a + ii * Cx t,Cx b + ii * Cx t))
                               (vk_integrand x))
            <= &4 * (B + &1) * (x + &1) pow 3 / Th pow 2`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SIDE_INTEGRAL_BOUND THEN
  EXISTS_TAC `(B + &1) * &2 * (x + &1) pow 3 / Th pow 2` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 <= B` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `&2:real`) THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    MESON_TAC[NORM_POS_LE; REAL_LE_TRANS];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (x + &1) pow 3 / Th pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THEN MATCH_MP_TAC REAL_POW_LE THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (B + &1) * &2 * (x + &1) pow 3 / Th pow 2`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `u:complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC VK_INTEGRAND_BOUND_HORIZONTAL THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP SEGMENT_COMPONENTS) THEN
    REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II; IM_MUL_II] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `&9 / &20 <= Re u /\ Re u <= &2 /\ abs(Im u) = Th`
    STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`Th:real`; `u:complex`] VK_HEIGHT_SYM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[COMPLEX_RING `(b + i) - (a + i) = b - a:complex`;
                GSYM CX_SUB; COMPLEX_NORM_CX] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `((B + &1) * &2 * (x + &1) pow 3 / Th pow 2) * &2` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* A path integral over a segment is bounded by the integral of a bound g    *)
(* for the integrand (INTEGRAL_NORM_BOUND_INTEGRAL); if g has a primitive G  *)
(* on [0,1], that is G(1) - G(0).                                            *)
(* ------------------------------------------------------------------------- *)

let VK_LINE_INTEGRAL_BOUND = prove
 (`!f a b g G.
        f path_integrable_on linepath(a,b) /\
        (!t. &0 <= t /\ t <= &1
             ==> norm(f(linepath(a,b) (lift t))) * norm(b - a) <= g t /\
                 (G has_real_derivative g t)
                 (atreal t within real_interval[&0,&1]))
        ==> norm(path_integral (linepath(a,b)) f) <= G(&1) - G(&0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:real->real`; `g:real->real`; `&0`; `&1`]
        REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
  ASM_SIMP_TAC[IN_REAL_INTERVAL; REAL_POS] THEN
  REWRITE_TAC[HAS_REAL_INTEGRAL; LIFT_NUM] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP HAS_PATH_INTEGRAL_INTEGRAL) THEN
  REWRITE_TAC[HAS_PATH_INTEGRAL_LINEPATH] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`\x. (f:complex->complex)(linepath(a,b) x) * (b - a)`;
                 `lift o (g:real->real) o drop`;
                 `interval[vec 0:real^1,vec 1]`]
        INTEGRAL_NORM_BOUND_INTEGRAL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[integrable_on];
      ASM_MESON_TAC[integrable_on];
      X_GEN_TAC `t:real^1` THEN
      REWRITE_TAC[IN_INTERVAL_1; DROP_VEC; o_THM; LIFT_DROP;
                  COMPLEX_NORM_MUL] THEN
      STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `drop t`) THEN
      ASM_REWRITE_TAC[LIFT_DROP] THEN SIMP_TAC[]];
    REPEAT(FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP INTEGRAL_UNIQUE)) THEN
    REWRITE_TAC[LIFT_DROP]]);;

(* ------------------------------------------------------------------------- *)
(* The left side of the rectangle, on the line Re s = 9/20.                  *)
(* VK_INTEGRAND_BOUND_LEFT: at s = 9/20 + i t, |1/(s - 1)| <= 2, which is    *)
(* at most 4 log(|t| + 2), |L(s)| <= C log(|t| + 2) (VK_XI_LD_LEFT), and     *)
(* |D(s)| <= (x + 1)^(9/20) / |s| with |s| >= (|t| + 2) / 9.                 *)
(* VK_INTEGRAND_CONTINUOUS_LEFT: no pole lies on the line, by the Riemann    *)
(* hypothesis.                                                               *)
(* VK_LEFT_HALF: the integral from 9/20 to 9/20 + i e Th, e = 1 or -1. At    *)
(* the point of parameter t the integrand times the length Th is at most     *)
(* C E Th log(Th t + 2) / (Th t + 2), where E = (x + 1)^(9/20), and this     *)
(* has the primitive (C/2) E log^2(Th t + 2).                                *)
(* VK_LEFT_EDGE: the side is cut in the middle, and                          *)
(* log(Th + 2) <= 2 log Th for Th >= 2 (VK_LOG_LE).                          *)
(* ------------------------------------------------------------------------- *)

let VK_INTEGRAND_BOUND_LEFT = prove
 (`?C. &0 <= C /\
       !x t. &1 <= x
             ==> norm(vk_integrand x (Cx(&9 / &20) + ii * Cx t))
                 <= C * exp(&9 / &20 * log(x + &1)) *
                    log(abs t + &2) / (abs t + &2)`,
  X_CHOOSE_TAC `C0:real` VK_XI_LD_LEFT THEN
  EXISTS_TAC `&9 * (&4 + abs C0)` THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:real`) THEN
  ABBREV_TAC `s = Cx(&9 / &20) + ii * Cx t` THEN
  SUBGOAL_THEN `Re s = &9 / &20 /\ Im s = t` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN
    REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II; IM_MUL_II] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `l = log(abs t + &2)` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&1 / &2 <= l` ASSUME_TAC THENL
   [EXPAND_TAC "l" THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `log(&2)` THEN REWRITE_TAC[LOG_2_BOUNDS] THEN
    MATCH_MP_TAC LOG_MONO_LE_IMP THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `norm(Cx(&1) / (s - Cx(&1)) - rh_primes_zeta_xi_ld s)
    <= (&4 + abs C0) * l`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `norm(Cx(&1) / (s - Cx(&1))) +
                norm(rh_primes_zeta_xi_ld s)` THEN
    CONJ_TAC THENL [CONV_TAC NORM_ARITH; ALL_TAC] THEN
    REWRITE_TAC[REAL_ADD_RDISTRIB] THEN MATCH_MP_TAC REAL_LE_ADD2 THEN
    CONJ_TAC THENL
     [REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&2` THEN
      CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
      SUBGOAL_THEN `&1 / &2 <= norm(s - Cx(&1))` ASSUME_TAC THENL
       [MP_TAC(SPEC `s - Cx(&1)` COMPLEX_NORM_GE_RE_IM) THEN
        ASM_REWRITE_TAC[RE_SUB; RE_CX] THEN REAL_ARITH_TAC;
        ASM_SIMP_TAC[REAL_LE_LDIV_EQ;
                     REAL_ARITH `&1 / &2 <= n ==> &0 < n`] THEN
        ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(C0:real) * l` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `norm(vk_kernel x s)
    <= exp(&9 / &20 * log(x + &1)) * &9 / (abs t + &2)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`x:real`; `s:complex`] VK_KERNEL_BOUND1) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN ASM_REWRITE_TAC[RE_CX] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `a <= b ==> n <= a ==> n <= b`) THEN
    REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    REWRITE_TAC[REAL_EXP_POS_LE] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `inv((abs t + &2) / &9)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_INV2 THEN
      MP_TAC(SPEC `s:complex` COMPLEX_NORM_GE_RE_IM) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      REWRITE_TAC[REAL_INV_DIV; real_div; REAL_LE_REFL]];
    ALL_TAC] THEN
  REWRITE_TAC[vk_integrand; COMPLEX_NORM_MUL] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `((&4 + abs C0) * l) *
              exp(&9 / &20 * log(x + &1)) * &9 / (abs t + &2)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[NORM_POS_LE];
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC]);;

let VK_INTEGRAND_CONTINUOUS_LEFT = prove
 (`!x p q. &0 < x /\ Re p = &9 / &20 /\ Re q = &9 / &20
           ==> vk_integrand x continuous_on segment[p,q]`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
  X_GEN_TAC `s:complex` THEN
  DISCH_THEN(MP_TAC o MATCH_MP SEGMENT_COMPONENTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `Re s = &9 / &20` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN
  MATCH_MP_TAC VK_INTEGRAND_DIFFERENTIABLE THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [REAL_ARITH_TAC;
    DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN ASM_REWRITE_TAC[RE_CX] THEN
    REAL_ARITH_TAC;
    DISCH_TAC THEN MP_TAC(SPEC `s:complex` VK_XI_ZERO_HALF) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

let VK_LEFT_HALF = prove
 (`?C. &0 <= C /\
       !x Th e. &1 <= x /\ &0 <= Th /\ abs e = &1
                ==> norm(path_integral
                          (linepath(Cx(&9 / &20),
                                    Cx(&9 / &20) + ii * Cx(e * Th)))
                          (vk_integrand x))
                    <= C * exp(&9 / &20 * log(x + &1)) * log(Th + &2) pow 2`,
  X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC VK_INTEGRAND_BOUND_LEFT THEN
  EXISTS_TAC `C / &2` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  ABBREV_TAC `E = exp(&9 / &20 * log(x + &1))` THEN
  SUBGOAL_THEN `&0 <= E` ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN REWRITE_TAC[REAL_EXP_POS_LE]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`vk_integrand x`; `Cx(&9 / &20)`; `Cx(&9 / &20) + ii * Cx(e * Th)`;
    `\t. C * E * Th * log(Th * t + &2) / (Th * t + &2)`;
    `\t. C / &2 * E * log(Th * t + &2) pow 2`] VK_LINE_INTEGRAL_BOUND) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC PATH_INTEGRABLE_CONTINUOUS_LINEPATH THEN
      MATCH_MP_TAC VK_INTEGRAND_CONTINUOUS_LEFT THEN
      REWRITE_TAC[RE_ADD; RE_CX; RE_MUL_II; IM_CX] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `t:real` THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= Th * t` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN
       `linepath(Cx(&9 / &20),Cx(&9 / &20) + ii * Cx(e * Th)) (lift t) =
        Cx(&9 / &20) + ii * Cx(e * Th * t)`
      SUBST1_TAC THENL
       [REWRITE_TAC[linepath; LIFT_DROP; COMPLEX_CMUL; CX_SUB; CX_MUL] THEN
        CONV_TAC COMPLEX_RING;
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`x:real`; `(e:real) * Th * t`]) THEN
      ASM_REWRITE_TAC[COMPLEX_RING `(a + b) - a = b:complex`;
                      COMPLEX_NORM_MUL; COMPLEX_NORM_II; COMPLEX_NORM_CX;
                      REAL_MUL_LID; REAL_ABS_MUL] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 <= y ==> abs y = y`;
                   GSYM REAL_ABS_MUL] THEN
      DISCH_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC
       `(C * E * log(Th * t + &2) / (Th * t + &2)) * Th` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[real_div] THEN REAL_ARITH_TAC];
      REAL_DIFF_TAC THEN CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC;
        CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[REAL_POW_1; real_div] THEN
        REAL_ARITH_TAC]];
    REWRITE_TAC[REAL_MUL_RID; REAL_MUL_RZERO; REAL_ADD_LID] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= b ==> n <= a - b ==> n <= a`) THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC]);;

let VK_LOG_LE = prove
 (`!k x y. &2 <= x /\ &0 < y /\ y <= x pow k ==> log y <= &k * log x`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM LOG_POW; REAL_ARITH `&2 <= x ==> &0 < x`] THEN
  MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REWRITE_TAC[]);;

let VK_LEFT_EDGE = prove
 (`?C. !x Th. &1 <= x /\ &2 <= Th
              ==> norm(path_integral
                        (linepath(Cx(&9 / &20) + ii * Cx Th,
                                  Cx(&9 / &20) + ii * Cx(--Th)))
                        (vk_integrand x))
                  <= C * exp(&9 / &20 * log(x + &1)) * log Th pow 2`,
  X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC VK_LEFT_HALF THEN
  EXISTS_TAC `&8 * C` THEN REPEAT STRIP_TAC THEN
  ABBREV_TAC `E = exp(&9 / &20 * log(x + &1))` THEN
  SUBGOAL_THEN `&0 < x /\ &0 <= E /\ &0 <= Th` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`vk_integrand x`; `Cx(&9 / &20) + ii * Cx Th`;
    `Cx(&9 / &20) + ii * Cx(--Th)`; `Cx(&9 / &20)`; `&1 / &2`]
   PATH_INTEGRAL_SPLIT) THEN
  ANTS_TAC THENL
   [CONV_TAC REAL_RAT_REDUCE_CONV THEN CONJ_TAC THENL
     [REWRITE_TAC[COMPLEX_CMUL; CX_NEG; CX_DIV] THEN CONV_TAC COMPLEX_FIELD;
      MATCH_MP_TAC VK_INTEGRAND_CONTINUOUS_LEFT THEN
      ASM_REWRITE_TAC[RE_ADD; RE_CX; RE_MUL_II; IM_CX] THEN REAL_ARITH_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`vk_integrand x`; `Cx(&9 / &20) + ii * Cx Th`; `Cx(&9 / &20)`]
   PATH_INTEGRAL_REVERSE_LINEPATH) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC VK_INTEGRAND_CONTINUOUS_LEFT THEN
    ASM_REWRITE_TAC[RE_ADD; RE_CX; RE_MUL_II; IM_CX] THEN REAL_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPECL [`x:real`; `Th:real`; `&1`] th) THEN
    MP_TAC(SPECL [`x:real`; `Th:real`; `-- &1`] th)) THEN
  ASM_REWRITE_TAC[REAL_MUL_LID; REAL_MUL_LNEG; REAL_ABS_NEG; REAL_ABS_NUM] THEN
  MATCH_MP_TAC(NORM_ARITH
   `&2 * e <= d
    ==> norm b <= e ==> norm a <= e ==> norm(--a + b:complex) <= d`) THEN
  SUBGOAL_THEN `log(Th + &2) pow 2 <= (&2 * log Th) pow 2` MP_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL
     [MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC VK_LOG_LE THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_2] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `&2 * Th` THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_MUL] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  DISCH_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `&2 * C * E * (&4 * log Th pow 2)` THEN CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_LMUL THEN
           CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
    ASM_REWRITE_TAC[];
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The sum of m(rho) / |rho| over the zeros rho with |Im rho| < Th.          *)
(* VK_ZERO_RING: a zero with k <= |Im rho| < k + 1 lies in the window        *)
(* |Im s - (k + 1/2)| <= 1/2 or in the window |Im s + (k + 1/2)| <= 1/2,     *)
(* in each of which the sum of the orders is at most C log(k + 5/2)          *)
(* (VK_XI_ZEROS_WINDOW); and |rho| >= (k + 1) / 3, as |rho| >= k and         *)
(* |rho| >= 1/2.                                                             *)
(* VK_ZERO_SUM_NUM: induction on N. The zeros with |Im rho| < N + 1 are      *)
(* those with |Im rho| < N and those of the ring k = N, so the sum is at     *)
(* most C log(N + 2) (1 + 1/2 + ... + 1/N).                                  *)
(* VK_ZERO_SUM: for Th >= 2 take N = floor Th + 1 and HARMONIC_LE_LOG;       *)
(* log(Th + 3) <= 3 log Th and 1 + log(Th + 1) <= 4 log Th.                  *)
(* ------------------------------------------------------------------------- *)

let VK_SUM_UNION_LE = prove
 (`!f s t:A->bool.
        FINITE s /\ FINITE t /\ (!x. x IN t ==> &0 <= f x)
        ==> sum (s UNION t) f <= sum s f + sum t f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `s UNION t:A->bool = s UNION (t DIFF s)` SUBST1_TAC THENL
   [SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_UNION; FINITE_DIFF;
               SET_RULE `DISJOINT (s:A->bool) (t DIFF s)`] THEN
  REWRITE_TAC[REAL_LE_LADD] THEN MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
  ASM_SIMP_TAC[SUBSET_DIFF; IN_DIFF]);;

let VK_ZERO_RING = prove
 (`?C. &0 <= C /\
       !k. FINITE {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
                       &k <= abs(Im z) /\ abs(Im z) < &k + &1} /\
           sum {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
                    &k <= abs(Im z) /\ abs(Im z) < &k + &1}
               (\z. &(rh_primes_zeta_order z) / norm z)
           <= C * log(&k + &3) / (&k + &1)`,
  X_CHOOSE_TAC `C0:real` VK_XI_ZEROS_WINDOW THEN
  EXISTS_TAC `&6 * abs C0` THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `k:num` THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPEC `&k + &1 / &2` th) THEN
    MP_TAC(SPEC `--(&k + &1 / &2)` th)) THEN
  REWRITE_TAC[REAL_ABS_NEG] THEN
  SUBGOAL_THEN `abs(&k + &1 / &2) + &2 = &k + &5 / &2` SUBST1_TAC THENL
   [MP_TAC(SPEC `k:num` REAL_POS) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `Wm = {z | rh_zeta_continuation z = Cx(&0) /\ &9 / &20 <= Re z /\
              abs(Im z - --(&k + &1 / &2)) <= &1 / &2}` THEN
  ABBREV_TAC
   `Wp = {z | rh_zeta_continuation z = Cx(&0) /\ &9 / &20 <= Re z /\
              abs(Im z - (&k + &1 / &2)) <= &1 / &2}` THEN
  ABBREV_TAC
   `R = {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
             &k <= abs(Im z) /\ abs(Im z) < &k + &1}` THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  SUBGOAL_THEN `&0 <= &k` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `(R:complex->bool) SUBSET Wp UNION Wm` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["R"; "Wp"; "Wm"] THEN
    REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN
    X_GEN_TAC `z:complex` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `z:complex` VK_XI_ZERO_HALF) THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(R:complex->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `Wp UNION Wm:complex->bool` THEN
    ASM_REWRITE_TAC[FINITE_UNION];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `sum R (\z. &(rh_primes_zeta_order z)) <= &2 * abs C0 * log(&k + &3)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `sum (Wp UNION Wm) (\z:complex. &(rh_primes_zeta_order z))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
      ASM_REWRITE_TAC[FINITE_UNION; REAL_POS];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `sum Wp (\z:complex. &(rh_primes_zeta_order z)) +
                sum Wm (\z:complex. &(rh_primes_zeta_order z))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VK_SUM_UNION_LE THEN ASM_REWRITE_TAC[REAL_POS];
      ALL_TAC] THEN
    SUBGOAL_THEN `C0 * log(&k + &5 / &2) <= abs C0 * log(&k + &3)`
    MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `abs C0 * log(&k + &5 / &2)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN
        CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_LMUL THEN
        CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `&3 / (&k + &1) * sum R (\z. &(rh_primes_zeta_order z))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_LE THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:complex` THEN EXPAND_TAC "R" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN REWRITE_TAC[real_div] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `inv((&k + &1) / &3)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_INV2 THEN
      MP_TAC(SPEC `z:complex` COMPLEX_NORM_GE_RE_IM) THEN
      MP_TAC(SPEC `z:complex` VK_XI_ZERO_HALF) THEN ASM_REWRITE_TAC[] THEN
      ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_INV_DIV; real_div; REAL_LE_REFL]];
    SUBGOAL_THEN
     `(&6 * abs C0) * log(&k + &3) / (&k + &1) =
      &3 / (&k + &1) * (&2 * abs C0 * log(&k + &3))`
    SUBST1_TAC THENL [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC]);;

let VK_ZERO_SUM_NUM = prove
 (`?C. &0 <= C /\
       !N. sum {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
                    abs(Im z) < &N}
               (\z. &(rh_primes_zeta_order z) / norm z)
           <= C * log(&N + &2) * sum(1..N) (\k. inv(&k))`,
  X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC VK_ZERO_RING THEN
  EXISTS_TAC `C:real` THEN ASM_REWRITE_TAC[] THEN INDUCT_TAC THENL
   [REWRITE_TAC[REAL_ARITH `~(abs x < &0)`; EMPTY_GSPEC; SUM_CLAUSES;
                SUM_CLAUSES_NUMSEG; ARITH_EQ; REAL_MUL_RZERO; REAL_LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
         abs(Im z) < &(SUC N)} =
    {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\ abs(Im z) < &N}
    UNION
    {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
         &N <= abs(Im z) /\ abs(Im z) < &N + &1}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; IN_ELIM_THM; GSYM REAL_OF_NUM_SUC] THEN
    X_GEN_TAC `z:complex` THEN
    ASM_CASES_TAC `rh_zeta_continuation z = Cx(&0)` THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `DISJOINT
     {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\ abs(Im z) < &N}
     {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
          &N <= abs(Im z) /\ abs(Im z) < &N + &1}`
  ASSUME_TAC THENL
   [REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY; IN_ELIM_THM] THEN
    X_GEN_TAC `z:complex` THEN
    MATCH_MP_TAC(TAUT
     `~(c /\ d) ==> ~((a /\ b /\ c) /\ (a /\ b /\ d /\ e))`) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_UNION; VK_ZEROS_FINITE] THEN
  REWRITE_TAC[SUM_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC N`;
              GSYM REAL_OF_NUM_SUC;
              REAL_ARITH `(n + &1) + &2 = n + &3`] THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o SPEC `N:num`) THEN
  SUBGOAL_THEN
   `C * log(&N + &2) * sum(1..N) (\k. inv(&k))
    <= C * log(&N + &3) * sum(1..N) (\k. inv(&k))`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC LOG_MONO_LE_IMP THEN MP_TAC(SPEC `N:num` REAL_POS) THEN
      REAL_ARITH_TAC;
      MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN
      REWRITE_TAC[REAL_LE_INV_EQ; REAL_POS]];
    ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
  REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

let VK_ZERO_SUM = prove
 (`?C. !Th. &2 <= Th
            ==> sum {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
                         abs(Im z) < Th}
                    (\z. &(rh_primes_zeta_order z) / norm z)
                <= C * log Th pow 2`,
  X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC VK_ZERO_SUM_NUM THEN
  EXISTS_TAC `&12 * C` THEN X_GEN_TAC `Th:real` THEN DISCH_TAC THEN
  MP_TAC(SPEC `Th:real` FLOOR_POS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `m:num`) THEN
  MP_TAC(SPEC `Th:real` FLOOR) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m + 1`) THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&1 / &2 <= log Th` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `log(&2)` THEN
    REWRITE_TAC[LOG_2_BOUNDS] THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `sum {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
             abs(Im z) < &m + &1}
        (\z. &(rh_primes_zeta_order z) / norm z)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN REWRITE_TAC[VK_ZEROS_FINITE] THEN
    SIMP_TAC[REAL_LE_DIV; REAL_POS; NORM_POS_LE] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
   `s <= a ==> a <= b ==> s <= b`)) THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `C * (&3 * log Th) * (&4 * log Th)` THEN
  CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC VK_LOG_LE THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&2 pow 2 * Th` THEN
    CONJ_TAC THENL
     [CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_ARITH `(x:real) pow 3 = x pow 2 * x`] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN REWRITE_TAC[REAL_LE_INV_EQ; REAL_POS];
    MP_TAC(SPEC `m + 1` HARMONIC_LE_LOG) THEN
    REWRITE_TAC[ARITH_RULE `1 <= m + 1`; GSYM REAL_OF_NUM_ADD] THEN
    MATCH_MP_TAC(REAL_ARITH
     `l <= &2 * t /\ &1 / &2 <= t ==> h <= &1 + l ==> h <= &4 * t`) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC VK_LOG_LE THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_2] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `&2 * Th` THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The kernel at a zero rho of Z in Re s > 0: Re rho = 1/2 by the Riemann    *)
(* hypothesis, and (x + 1)^(1/2) = sqrt(x + 1), so VK_KERNEL_BOUND1 reads    *)
(* |D(rho)| <= sqrt(x + 1) / |rho|.                                          *)
(* ------------------------------------------------------------------------- *)

let VK_EXP_HALF_LOG = prove
 (`!y. &0 < y ==> exp(&1 / &2 * log y) = sqrt y`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[REAL_ARITH `&1 / &2 * (l:real) = l / &2`; GSYM LOG_SQRT;
               EXP_LOG; SQRT_POS_LT]);;

let VK_KERNEL_AT_ZERO = prove
 (`!x z. &1 <= x /\ rh_zeta_continuation z = Cx(&0) /\ &0 < Re z
         ==> norm(vk_kernel x z) <= sqrt(x + &1) / norm z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`x:real`; `z:complex`] VK_KERNEL_BOUND1) THEN
  MP_TAC(SPEC `z:complex` VK_XI_ZERO_HALF) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  ASM_SIMP_TAC[VK_EXP_HALF_LOG; REAL_ARITH `&1 <= x ==> &0 < x + &1`] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN ASM_REWRITE_TAC[RE_CX] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The four sides and the residues together.                                 *)
(* VK_COMBINE is the arithmetic: if 2 pi i W is the main term of the right   *)
(* side, let D be W - (x + 1/2) plus the sum over the zeros; then 2 pi i D   *)
(* is that main term minus the integrals over the four sides, and            *)
(* |D| <= |2 pi i D|.                                                        *)
(* VK_EXPLICIT_ZEROS collects VK_RESIDUES with VK_RECTANGLE_SIDES,           *)
(* VK_RIGHT_EDGE_WEIGHTED, where W = P(x + 1) - P(x), and VK_HORIZONTAL_EDGE *)
(* for the upper and the lower side.                                         *)
(* VK_EXPLICIT: W = psi(x) + e (VK_TRAPEZOID), so psi(x) - x is D minus the  *)
(* sum over the zeros minus e - 1/2, and VK_KERNEL_AT_ZERO bounds the terms  *)
(* of that sum.                                                              *)
(* ------------------------------------------------------------------------- *)

let VK_COMBINE = prove
 (`!Ib Ir It Il Sg W x R X.
        Ib + Ir + It + Il =
        Cx(&2) * Cx pi * ii * (Cx(x + &1 / &2) - Sg) /\
        norm(Ir - Cx(&2) * Cx pi * ii * W) <= R /\
        norm Ib <= X /\ norm It <= X
        ==> norm(W - Cx(x + &1 / &2) + Sg) <= R + &2 * X + norm Il`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `D = W - Cx(x + &1 / &2) + Sg` THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `norm(Cx(&2) * Cx pi * ii * D)` THEN CONJ_TAC THENL
   [REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; COMPLEX_NORM_II;
                REAL_MUL_LID] THEN
    REWRITE_TAC[REAL_MUL_ASSOC] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    MP_TAC PI_APPROX_32 THEN REAL_ARITH_TAC;
    SUBGOAL_THEN
     `Cx(&2) * Cx pi * ii * D =
      (Cx(&2) * Cx pi * ii * W - Ir) - Ib - It - Il`
    SUBST1_TAC THENL
     [EXPAND_TAC "D" THEN
      UNDISCH_TAC
       `Ib + Ir + It + Il =
        Cx(&2) * Cx pi * ii * (Cx(x + &1 / &2) - Sg)` THEN
      CONV_TAC COMPLEX_RING;
      MATCH_MP_TAC(NORM_ARITH
       `norm(ir - a) <= r /\ norm ib <= x /\ norm it <= x
        ==> norm((a - ir) - ib - it - il:complex)
            <= r + &2 * x + norm il`) THEN
      ASM_REWRITE_TAC[]]]);;

let VK_EXPLICIT_ZEROS = prove
 (`!x Th B.
        &1 <= x /\ &6 <= Th /\
        (!u. &9 / &20 <= u /\ u <= &2
             ==> ~(rh_zeta_continuation(Cx u + ii * Cx Th) = Cx(&0)) /\
                 norm(rh_primes_zeta_xi_ld(Cx u + ii * Cx Th)) <= B)
        ==> norm((vsum {n | 1 <= n /\ &n <= x + &1}
                       (\n. Cx(mangoldt n) * Cx((x + &1) - &n)) -
                  vsum {n | 1 <= n /\ &n <= x}
                       (\n. Cx(mangoldt n) * Cx(x - &n))) -
                 Cx(x + &1 / &2) +
                 vsum {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
                           abs(Im z) < Th}
                      (\z. Cx(&(rh_primes_zeta_order z)) * vk_kernel x z))
            <= &768 * (x + &1) pow 3 / Th +
               &8 * (B + &1) * (x + &1) pow 3 / Th pow 2 +
               norm(path_integral
                     (linepath(Cx(&9 / &20) + ii * Cx Th,
                               Cx(&9 / &20) + ii * Cx(--Th)))
                     (vk_integrand x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Th /\ &2 <= Th /\ abs(--Th) = Th /\ abs Th = Th`
  STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`x:real`; `Th:real`] VK_RESIDUES) THEN ASM_SIMP_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP VK_RECTANGLE_SIDES) THEN
  MATCH_MP_TAC(REAL_ARITH
   `n <= r + &2 * &4 * y + i ==> n <= r + &8 * y + i`) THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
   (ONCE_REWRITE_RULE[IMP_CONJ] VK_COMBINE)) THEN
  ASM_SIMP_TAC[VK_RIGHT_EDGE_WEIGHTED] THEN CONJ_TAC THEN
  MATCH_MP_TAC VK_HORIZONTAL_EDGE THEN ASM_SIMP_TAC[] THEN
  ASM_REAL_ARITH_TAC);;

let VK_EXPLICIT = prove
 (`!x Th B.
        &1 <= x /\ &6 <= Th /\
        (!u. &9 / &20 <= u /\ u <= &2
             ==> ~(rh_zeta_continuation(Cx u + ii * Cx Th) = Cx(&0)) /\
                 norm(rh_primes_zeta_xi_ld(Cx u + ii * Cx Th)) <= B)
        ==> abs(sum {n | 1 <= n /\ &n <= x} mangoldt - x)
            <= &768 * (x + &1) pow 3 / Th +
               &8 * (B + &1) * (x + &1) pow 3 / Th pow 2 +
               norm(path_integral
                     (linepath(Cx(&9 / &20) + ii * Cx Th,
                               Cx(&9 / &20) + ii * Cx(--Th)))
                     (vk_integrand x)) +
               sqrt(x + &1) *
               sum {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
                        abs(Im z) < Th}
                   (\z. &(rh_primes_zeta_order z) / norm z) +
               log(x + &1) + &1 / &2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `x:real` VK_TRAPEZOID) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`x:real`; `Th:real`; `B:real`] VK_EXPLICIT_ZEROS) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH
   `norm(s:complex) <= t /\ &0 <= e /\ e <= l /\
    q <= norm(Cx(p + e) - v + s) + norm s + abs(e - &1 / &2)
    ==> norm(Cx(p + e) - v + s) <= a + b + c
        ==> q <= a + b + c + t + l + &1 / &2`) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC VSUM_NORM_LE THEN
    REWRITE_TAC[VK_ZEROS_FINITE; IN_ELIM_THM] THEN
    X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
    MP_TAC(SPECL [`x:real`; `z:complex`] VK_KERNEL_AT_ZERO) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP REAL_LE_LMUL o
      CONJ (SPEC `rh_primes_zeta_order z` REAL_POS)) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN REWRITE_TAC[real_div] THEN
    REAL_ARITH_TAC;
    REWRITE_TAC[GSYM COMPLEX_NORM_CX; CX_ADD; CX_SUB] THEN
    CONV_TAC NORM_ARITH]);;

(* ------------------------------------------------------------------------- *)
(* Von Koch's theorem for psi. The height Th is a good height between x^4    *)
(* and x^4 + 1 (VK_XI_LD_GOOD_HEIGHT), so that log Th and log(x^4 + 2) are   *)
(* at most 5 log x; then VK_EXPLICIT, VK_LEFT_EDGE and VK_ZERO_SUM, and      *)
(* arithmetic. With s = sqrt x >= 1 and l = log x >= 1/2 the six terms of    *)
(* VK_EXPLICIT are at most 6144, 8 (25 |C1| l^2 + 1), 50 |C3| s l^2,         *)
(* 50 |C2| s l^2, 2 l and 1/2, and 1 <= 4 l^2, l <= 2 l^2, l^2 <= s l^2.     *)
(* ------------------------------------------------------------------------- *)

let VON_KOCH_PSI = prove
 (`?C. !x. &2 <= x
           ==> abs(sum {n | 1 <= n /\ &n <= x} mangoldt - x)
               <= C * sqrt x * log x pow 2`,
  X_CHOOSE_THEN `C1:real` (LABEL_TAC "good") VK_XI_LD_GOOD_HEIGHT THEN
  X_CHOOSE_THEN `C2:real` (LABEL_TAC "zeros") VK_ZERO_SUM THEN
  X_CHOOSE_THEN `C3:real` (LABEL_TAC "left") VK_LEFT_EDGE THEN
  EXISTS_TAC `&24616 + &200 * abs C1 + &50 * abs C2 + &50 * abs C3` THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&1 / &2 <= log x /\ &1 <= sqrt x` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `log(&2)` THEN
      REWRITE_TAC[LOG_2_BOUNDS] THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_RSQRT THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&16 <= x pow 4` ASSUME_TAC THENL
   [MP_TAC(SPECL [`4`; `&2`; `x:real`] REAL_POW_LE2) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `x pow 4 + &2 <= x pow 5` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&2 * x pow 4` THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_ARITH `(x:real) pow 5 = x * x pow 4`] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(x + &1) pow 3 <= &8 * x pow 4` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&2 * x) pow 3` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_MUL] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_POW_MONO THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ARITH_TAC];
    ALL_TAC] THEN
  USE_THEN "good" (MP_TAC o SPEC `(x:real) pow 4`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Th:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`x:real`; `Th:real`; `C1 * log(x pow 4 + &2) pow 2`]
        VK_EXPLICIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  USE_THEN "zeros" (MP_TAC o SPEC `Th:real`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  USE_THEN "left" (MP_TAC o SPECL [`x:real`; `Th:real`]) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= C1 * log(x pow 4 + &2) pow 2` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `&2:real`) THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    MESON_TAC[NORM_POS_LE; REAL_LE_TRANS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= log Th /\ log Th <= &5 * log x /\
    &0 <= log(x pow 4 + &2) /\ log(x pow 4 + &2) <= &5 * log x /\
    log(x + &1) <= &2 * log x`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC VK_LOG_LE THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC VK_LOG_LE THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC VK_LOG_LE THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[REAL_POW_2] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `&2 * x` THEN CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `log Th pow 2 <= &25 * log x pow 2 /\
    log(x pow 4 + &2) pow 2 <= &25 * log x pow 2`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(&5 * log x) pow 2` THEN
    (CONJ_TAC THENL
      [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[];
       REWRITE_TAC[REAL_POW_MUL] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
       REWRITE_TAC[REAL_LE_REFL]]);
    ALL_TAC] THEN
  SUBGOAL_THEN `sqrt(x + &1) <= &2 * sqrt x` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LSQRT THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_MUL] THEN
    ASM_SIMP_TAC[SQRT_POW_2; REAL_ARITH `&2 <= x ==> &0 <= x`] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= sqrt(x + &1) /\ &0 <= exp(&9 / &20 * log(x + &1)) /\
    exp(&9 / &20 * log(x + &1)) <= &2 * sqrt x`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_EXP_POS_LE] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `sqrt(x + &1)` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GSYM VK_EXP_HALF_LOG;
                 REAL_ARITH `&2 <= x ==> &0 < x + &1`] THEN
    REWRITE_TAC[REAL_EXP_MONO_LE] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&768 * (x + &1) pow 3 / Th <= &6144 /\
    &8 * (C1 * log(x pow 4 + &2) pow 2 + &1) * (x + &1) pow 3 / Th pow 2
    <= &8 * (abs C1 * &25 * log x pow 2 + &1)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN `(x + &1) pow 3 / Th <= &8` MP_TAC THENL
       [ASM_SIMP_TAC[REAL_LE_LDIV_EQ;
                     REAL_ARITH `&16 <= y /\ y <= t ==> &0 < t`] THEN
        ASM_REAL_ARITH_TAC;
        REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LE_LMUL THEN
      CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `(C1 * log(x pow 4 + &2) pow 2 + &1) * &1` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN
        CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        SUBGOAL_THEN `&0 < Th pow 2` ASSUME_TAC THENL
         [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
        REWRITE_TAC[REAL_POW_2; REAL_MUL_LID] THEN
        MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&8 * Th` THEN
        CONJ_TAC THENL
         [ASM_REAL_ARITH_TAC;
          MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC];
        REWRITE_TAC[REAL_MUL_RID; REAL_LE_RADD] THEN
        MATCH_MP_TAC REAL_LE_LMUL_ABS THEN
        ASM_REWRITE_TAC[REAL_LE_POW_2]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `C3 * exp(&9 / &20 * log(x + &1)) * log Th pow 2
    <= abs C3 * (&2 * sqrt x) * (&25 * log x pow 2) /\
    C2 * log Th pow 2 <= abs C2 * (&25 * log x pow 2)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_LMUL_ABS THEN
    ASM_REWRITE_TAC[REAL_LE_POW_2] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2];
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_LE_POW_2]];
    ALL_TAC] THEN
  ABBREV_TAC
   `SZ = sum {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
                  abs(Im z) < Th}
             (\z. &(rh_primes_zeta_order z) / norm z)` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `sqrt(x + &1) * SZ <= (&2 * sqrt x) * abs C2 * (&25 * log x pow 2)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `sqrt(x + &1) * abs C2 * (&25 * log x pow 2)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN
      CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&1 / &4 <= log x pow 2 /\ log x <= &2 * log x pow 2 /\
    log x pow 2 <= sqrt x * log x pow 2 /\
    abs C1 * log x pow 2 <= abs C1 * sqrt x * log x pow 2`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `log x pow 2 <= sqrt x * log x pow 2` ASSUME_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(SPECL [`2`; `&1 / &2`; `log x`] REAL_POW_LE2) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
      REWRITE_TAC[];
      REWRITE_TAC[REAL_POW_2; REAL_MUL_ASSOC] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN REWRITE_TAC[real_div] THEN
  REAL_ARITH_TAC);;

prioritize_real();;
prioritize_num();;
