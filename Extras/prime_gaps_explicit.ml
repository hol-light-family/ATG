(* ========================================================================= *)
(* The von Mangoldt function in short intervals, by the Riemann hypothesis:  *)
(* the analytic half of Cramer's theorem on the gaps between the primes.     *)
(*                                                                           *)
(*   PG_PSI_SHORT_INTERVAL                                                   *)
(*     |- ?C. !x H. &2 <= x /\ 1 <= H /\ &2 * &H <= x                        *)
(*                  ==> &H pow 2 -                                           *)
(*                      C * (&H * sqrt x * log x +                           *)
(*                           &H * x rpow (&9 / &20) * log x pow 2 + &1)      *)
(*                      <= &H * sum {n | x - &H < &n /\ &n <= x + &H}        *)
(*                                  mangoldt                                 *)
(*                                                                           *)
(* In the usual notation: for a real number x >= 2 and a natural number H    *)
(* with 1 <= H <= x/2,                                                       *)
(*   H (psi(x + H) - psi(x - H))                                             *)
(*     >= H^2 - C (H sqrt(x) log(x) + H x^(9/20) log(x)^2 + 1),              *)
(* where psi is Chebyshev's function: the sum in the theorem is the sum of   *)
(* the von Mangoldt function (mangoldt, Examples/mangoldt.ml) over the       *)
(* natural numbers n with x - H < n <= x + H. For large x the right side is  *)
(* positive as soon as H exceeds a certain multiple of sqrt(x) log(x), and   *)
(* then there is a power of a prime in that interval. This is the analytic   *)
(* half of the theorem of H. Cramer that p' - p = O(sqrt(p) log(p)) for      *)
(* consecutive primes p < p', a consequence of the Riemann hypothesis ("Some *)
(* theorems concerning prime numbers", Arkiv for Matematik, Astronomi och    *)
(* Fysik 15 (1920), no. 5; see also H. L. Montgomery and R. C. Vaughan,      *)
(* Multiplicative Number Theory I, chapter 13). The other half, that the     *)
(* proper powers of primes in a short interval are few, and the theorem      *)
(* itself are in Extras/prime_gaps.ml. The Riemann hypothesis is the theorem *)
(* RH_MAIN_RIEMANN_HYPOTHESIS of RH/riemann_hypothesis.ml, and no statement  *)
(* of this file has a hypothesis.                                            *)
(*                                                                           *)
(* Two statements on the zeros and one on a kernel may be of use elsewhere:  *)
(*                                                                           *)
(*   PG_ZERO_COUNT                                                           *)
(*     |- ?C. !N. sum {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\   *)
(*                         abs(Im z) < &N}                                   *)
(*                    (\z. &(rh_primes_zeta_order z))                        *)
(*                <= C * &N * log(&N + &2)                                   *)
(*   PG_ZERO_TAIL                                                            *)
(*     |- ?C. !N Th. 1 <= N /\ &N <= Th                                      *)
(*                   ==> sum {z | rh_zeta_continuation z = Cx(&0) /\         *)
(*                                &0 < Re z /\ &N <= abs(Im z) /\            *)
(*                                abs(Im z) < Th}                            *)
(*                           (\z. &(rh_primes_zeta_order z) / norm z pow 2)  *)
(*                       <= C * log(Th + &3) / &N                            *)
(*   PG_KERNEL_SECOND                                                        *)
(*     |- !x H s. 1 <= H /\ &H + &1 <= x /\ Re s = &1 / &2                   *)
(*                ==> norm(vsum(0..H-1)                                      *)
(*                          (\j. vk_kernel (x + &j) s -                      *)
(*                               vk_kernel (x - &H + &j) s))                 *)
(*                    <= &H pow 2 / sqrt(x - &H) /\                          *)
(*                    norm(vsum(0..H-1)                                      *)
(*                          (\j. vk_kernel (x + &j) s -                      *)
(*                               vk_kernel (x - &H + &j) s))                 *)
(*                    <= &4 * (x + &H) rpow (&3 / &2) / norm s pow 2         *)
(*                                                                           *)
(* Notation, as in Extras/von_koch_contour.ml. Z(s) = (s - 1) zeta(s) is the *)
(* entire function rh_zeta_continuation, L = Z'/Z is rh_primes_zeta_xi_ld    *)
(* and m(rho) = rh_primes_zeta_order rho is the order of a zero rho of Z.    *)
(* "The zeros" are the zeros of Z in Re s > 0; by the Riemann hypothesis     *)
(* they have the real part 1/2 (VK_XI_ZERO_HALF). Lambda is mangoldt. P(y)   *)
(* is the sum of Lambda(n) (y - n) over the n <= y, and                      *)
(* Q(y) = P(y + 1) - P(y) is the sum of Lambda(n) against the unit trapezoid *)
(* at y, the weight that is 1 up to y and falls linearly to 0 at y + 1. Its  *)
(* kernel is                                                                 *)
(*     D_y(s) = ((y + 1)^(s + 1) - y^(s + 1)) / (s (s + 1)),                 *)
(* the constant vk_kernel y s.                                               *)
(*                                                                           *)
(* The route.                                                                *)
(* - The explicit formula for the unit trapezoid, VK_EXPLICIT_ZEROS of       *)
(*   Extras/von_koch_contour.ml. Let y >= 1, and let Th >= 6 be a height     *)
(*   such that Z has no zero and |L| <= B on the segment from 9/20 + i Th to *)
(*   2 + i Th. Then the remainder                                            *)
(*       R(y) = Q(y) - (y + 1/2) + sum of m(rho) D_y(rho) over |Im rho| < Th *)
(*   satisfies                                                               *)
(*       |R(y)| <= 768 (y + 1)^3 / Th + 8 (B + 1) (y + 1)^3 / Th^2           *)
(*                 + |integral of the integrand over the left side|.         *)
(*   For x >= 2 there is such a height between x^3 and x^3 + 1 with B of the *)
(*   size of log(x)^2 (VK_XI_LD_GOOD_HEIGHT), and the integral is at most    *)
(*   C (y + 1)^(9/20) log(Th)^2 (VK_LEFT_EDGE). So with this one height      *)
(*       |R(y)| <= C x^(9/20) log(x)^2   for all y with 1 <= y <= 2 x - 1    *)
(*   (PG_EXPLICIT_HEIGHT).                                                   *)
(* - The second difference as 2 H unit trapezoids. For a natural number H    *)
(*   with H + 1 <= x the sum of Q(x + j) - Q(x - H + j) over the j < H       *)
(*   telescopes to P(x + H) - 2 P(x) + P(x - H), and this is                 *)
(*       S = sum of Lambda(n) (H - |n - x|) over x - H < n <= x + H,         *)
(*   the sum against the triangle that rises from 0 at x - H to H at x and   *)
(*   falls to 0 at x + H (PG_TRIANGLE). In the same sum of the remainders    *)
(*   the terms y + 1/2 add up to H^2 and the kernels to                      *)
(*       K(s) = sum of D_(x + j)(s) - D_(x - H + j)(s) over j < H.           *)
(*   So if |R(y)| <= E at the 2 H points y = x + j and y = x - H + j, then   *)
(*       |S - H^2| <= 2 H E + sum of m(rho) |K(rho)| over |Im rho| < Th      *)
(*   (PG_EXPLICIT_SECOND). The differences are taken in the explicit formula *)
(*   before anything is estimated, and the contour integration of            *)
(*   Extras/von_koch_contour.ml serves as it stands: the 2 H left sides cost *)
(*   H x^(9/20) log(x)^2 together, less than H sqrt(x).                      *)
(* - The kernel K. The kernels D telescope as well (PG_KERNEL_SUM):          *)
(*       K(s) = ((x + H)^(s + 1) - 2 x^(s + 1) + (x - H)^(s + 1))            *)
(*              / (s (s + 1)).                                               *)
(*   For Re s = 1/2 this gives |K(s)| <= 4 (x + H)^(3/2) / |s|^2, which is   *)
(*   small at a zero of great height. At a zero of small height one uses     *)
(*   |K(s)| <= H^2 / sqrt(x - H): each of the H terms of K is at most        *)
(*   H / sqrt(x - H), because                                                *)
(*       |D_(y + h)(s) - D_y(s)| <= h / sqrt(y)   for y >= 1, h >= 0         *)
(*   (PG_KERNEL_SHIFT). That is the mean value theorem twice: the derivative *)
(*   of (u + 1)^(s + 1) - u^(s + 1) in u is (s + 1) ((u + 1)^s - u^s), and   *)
(*   |(u + 1)^s - u^s| <= |s| / sqrt(u) (PG_CPOW_STEP). Both bounds for K    *)
(*   are PG_KERNEL_SECOND; for 2 H <= x they are at most 2 H^2 / sqrt(x) and *)
(*   16 x sqrt(x) / |s|^2 (PG_KERNEL_SECOND_SQRT).                           *)
(* - The zeros. The sum of m(rho) / |rho| over the zeros with                *)
(*   k <= |Im rho| < k + 1 is at most C log(k + 3) / (k + 1) (VK_ZERO_RING   *)
(*   of Extras/von_koch_contour.ml). There k <= |rho| <= k + 2, so the sum   *)
(*   of m(rho) is at most 2 C log(k + 3) and, for k >= 1, the sum of         *)
(*   m(rho) / |rho|^2 at most 2 C log(k + 3) (1/k - 1/(k + 1))               *)
(*   (PG_ZERO_RING). Adding the rings up,                                    *)
(*       sum of m(rho) over |Im rho| < N  <=  C N log(N + 2)                 *)
(*   (PG_ZERO_COUNT: the number of the zeros up to the height N, with their  *)
(*   orders), and, as the terms 1/k - 1/(k + 1) telescope,                   *)
(*       sum of m(rho) / |rho|^2 over N <= |Im rho| < Th                     *)
(*         <=  C log(Th + 3) / N   for 1 <= N <= Th                          *)
(*   (PG_ZERO_TAIL).                                                         *)
(* - The sum over the zeros. With the first bound for K below the height N   *)
(*   and the second from N on (PG_ZERO_KERNEL_SPLIT),                        *)
(*       sum of m(rho) |K(rho)| over |Im rho| < Th                           *)
(*         <= C (N log(N + 2) H^2 / sqrt(x) + x sqrt(x) log(Th + 3) / N).    *)
(*   Let N be the integer part of x / H. Then N H <= x < 2 N H, and for      *)
(*   x <= Th <= x^3 + 1 both terms are at most a constant times              *)
(*   H sqrt(x) log(x) (PG_ZERO_KERNEL_SUM).                                  *)
(* - The theorem. The weights H - |n - x| lie between 0 and H, so            *)
(*   S <= H (psi(x + H) - psi(x - H)), and S >= H^2 - 2 H E - the sum over   *)
(*   the zeros, with E = C x^(9/20) log(x)^2.                                *)
(* The Riemann hypothesis is used for the size of K at the zeros and of the  *)
(* zeros in the rings (VK_XI_ZERO_HALF), and in the theorems of              *)
(* Extras/von_koch_contour.ml and Extras/von_koch_zeta.ml that are cited.    *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   PG_TELESCOPE          the sum of f(y + j + 1) - f(y + j) over j <= n    *)
(*   PG_RPOW_3_2           y^(3/2) = y sqrt(y) for y > 0                     *)
(*   PG_POW_BOUNDS         x + 2 <= x^2, x <= x^3, 8 <= x^3 <= x^4 - 4 for   *)
(*                         x >= 2                                            *)
(*   PG_ZEROS_FINITE       the zeros with a <= |Im rho| < b are finite in    *)
(*                         number                                            *)
(*   PG_ZERO_SPLIT         a sum over the zeros with a <= |Im rho| < c, cut  *)
(*                         at a height b between a and c                     *)
(*   PG_PAIR_SUM           the sum of f(x + j) - f(x - H + j) over j < H,    *)
(*                         for |f| <= E                                      *)
(*                                                                           *)
(* Needs: Extras/von_koch_contour.ml (vk_kernel, VK_EXPLICIT_ZEROS,          *)
(* VK_LEFT_EDGE, VK_ZERO_RING, VK_ZEROS_FINITE, VK_LOG_LE, VK_EXP_HALF_LOG), *)
(* Extras/von_koch_zeta.ml (VK_XI_ZERO_HALF, VK_XI_LD_GOOD_HEIGHT),          *)
(* RH/rh_primes_zeta.ml (rh_primes_zeta_order) and RH/rh_rational.ml         *)
(* (rh_zeta_continuation). Of HOL Light: Sieve/nt.ml (FINITE_NUM_RANGE_LE),  *)
(* Examples/mangoldt.ml (mangoldt, MANGOLDT_POS_LE, LOG_2_BOUNDS),           *)
(* Library/floor.ml (FLOOR, FLOOR_POS), ANT/algmisc.ml (REAL_LE_LMUL_ABS)    *)
(* and Multivariate/cauchy.ml (IN_SEGMENT_RE_IM) with the files below it,    *)
(* among them Multivariate/canal.ml (COMPLEX_DIFFERENTIABLE_BOUND) and       *)
(* Multivariate/transcendentals.ml (cpow, rpow, log and their lemmas). The   *)
(* Riemann hypothesis, RH_MAIN_RIEMANN_HYPOTHESIS of                         *)
(* RH/riemann_hypothesis.ml, is used through the theorems of the two files   *)
(* of Extras/ named first; that file is needed first, and all the others are *)
(* read by the load of Extras/von_koch_contour.ml.                           *)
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
needs "Sieve/nt.ml";;
needs "RH/rh_rational.ml";;
needs "RH/rh_primes_zeta.ml";;
needs "Extras/von_koch_zeta.ml";;
needs "Extras/von_koch_contour.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Telescoping along the points y, y + 1, ..., y + n + 1.                    *)
(* PG_TELESCOPE: the differences f(y + j + 1) - f(y + j), j <= n, add up to  *)
(* f(y + n + 1) - f(y).                                                      *)
(* PG_KERNEL_SUM: the kernel of the unit trapezoid at y is such a            *)
(* difference, of u^(s + 1) / (s (s + 1)); so the kernels at y, y + 1, ...,  *)
(* y + n add up to ((y + n + 1)^(s + 1) - y^(s + 1)) / (s (s + 1)).          *)
(* ------------------------------------------------------------------------- *)

let PG_TELESCOPE = prove
 (`!f:real->complex y n.
         vsum(0..n) (\j. f((y + &j) + &1) - f(y + &j)) =
         f((y + &n) + &1) - f y`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[VSUM_CLAUSES_NUMSEG; LE_0; REAL_ADD_RID] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_SUC; REAL_ADD_ASSOC] THEN
  CONV_TAC COMPLEX_RING);;

let PG_KERNEL_SUM = prove
 (`!y s n. vsum(0..n) (\j. vk_kernel (y + &j) s) =
            (Cx((y + &n) + &1) cpow (s + Cx(&1)) - Cx y cpow (s + Cx(&1))) /
            (s * (s + Cx(&1)))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`\u. Cx u cpow (s + Cx(&1)) / (s * (s + Cx(&1)))`;
                 `y:real`; `n:num`] PG_TELESCOPE) THEN
  REWRITE_TAC[vk_kernel;
              SIMPLE_COMPLEX_ARITH `(a - b) / c:complex = a / c - b / c`]);;

(* ------------------------------------------------------------------------- *)
(* The kernel as a function of y, for Re s = 1/2.                            *)
(* PG_CPOW_STEP: the function u |-> u^s has the derivative s u^(s - 1), of   *)
(* modulus |s| u^(-1/2) <= |s| / sqrt(y) on the segment from y to y + 1,     *)
(* which has the length 1 (COMPLEX_DIFFERENTIABLE_BOUND).                    *)
(* PG_KERNEL_SHIFT: the function u |-> (u + 1)^(s + 1) - u^(s + 1) has the   *)
(* derivative (s + 1) ((u + 1)^s - u^s), of modulus at most                  *)
(* |s + 1| |s| / sqrt(y) on the segment from y to y + h by PG_CPOW_STEP. The *)
(* segment has the length h, and the kernel is this function divided by      *)
(* s (s + 1).                                                                *)
(* ------------------------------------------------------------------------- *)

let PG_CPOW_STEP = prove
 (`!y s. &1 <= y /\ Re s = &1 / &2
         ==> norm(Cx(y + &1) cpow s - Cx y cpow s) <= norm s / sqrt y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\z:complex. z cpow s`;
                 `\z:complex. s * z cpow (s - Cx(&1))`;
                 `segment[Cx y,Cx(y + &1)]`;
                 `norm(s:complex) / sqrt y`]
        COMPLEX_DIFFERENTIABLE_BOUND) THEN
  REWRITE_TAC[CONVEX_SEGMENT] THEN ANTS_TAC THENL
   [X_GEN_TAC `z:complex` THEN
    DISCH_THEN(MP_TAC o MATCH_MP IN_SEGMENT_RE_IM) THEN
    REWRITE_TAC[RE_CX; IM_CX] THEN STRIP_TAC THEN
    SUBGOAL_THEN `Im z = &0 /\ y <= Re z /\ &0 < Re z`
    STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `real z` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[real]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_AT_WITHIN THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_CPOW THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[COMPLEX_NORM_MUL; real_div] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
      ASM_SIMP_TAC[NORM_CPOW_REAL; RE_SUB; RE_CX; GSYM VK_EXP_HALF_LOG;
                   REAL_ARITH `&1 <= y ==> &0 < y`; GSYM REAL_EXP_NEG;
                   REAL_EXP_MONO_LE] THEN
      MP_TAC(SPECL [`y:real`; `Re z`] LOG_MONO_LE_IMP) THEN
      ASM_REAL_ARITH_TAC];
    DISCH_THEN(MP_TAC o SPECL [`Cx(y + &1)`; `Cx y`]) THEN
    REWRITE_TAC[ENDS_IN_SEGMENT; GSYM CX_SUB; COMPLEX_NORM_CX] THEN
    REWRITE_TAC[REAL_ARITH `abs((y + &1) - y) = &1`; REAL_MUL_RID]]);;

let PG_KERNEL_SHIFT = prove
 (`!y h s. &1 <= y /\ &0 <= h /\ Re s = &1 / &2
           ==> norm(vk_kernel (y + h) s - vk_kernel y s) <= h / sqrt y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < norm s /\ &0 < norm(s + Cx(&1))` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[COMPLEX_NORM_NZ] THEN CONJ_TAC THEN
    DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN
    ASM_REWRITE_TAC[RE_ADD; RE_CX] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\z:complex. (z + Cx(&1)) cpow (s + Cx(&1)) - z cpow (s + Cx(&1))`;
    `\z:complex. (s + Cx(&1)) * ((z + Cx(&1)) cpow s - z cpow s)`;
    `segment[Cx y,Cx(y + h)]`;
    `norm(s + Cx(&1)) * norm(s:complex) / sqrt y`]
   COMPLEX_DIFFERENTIABLE_BOUND) THEN
  REWRITE_TAC[CONVEX_SEGMENT] THEN ANTS_TAC THENL
   [X_GEN_TAC `z:complex` THEN
    DISCH_THEN(MP_TAC o MATCH_MP IN_SEGMENT_RE_IM) THEN
    REWRITE_TAC[RE_CX; IM_CX] THEN STRIP_TAC THEN
    SUBGOAL_THEN `Im z = &0 /\ y <= Re z /\ &0 < Re z /\ &1 <= Re z`
    STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [COMPLEX_DIFF_TAC THEN
      ASM_REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; REAL_ADD_RID;
                      COMPLEX_RING `(s + Cx(&1)) - Cx(&1) = s`] THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; CONV_TAC COMPLEX_RING];
      SUBGOAL_THEN `z = Cx(Re z)` SUBST1_TAC THENL
       [ASM_REWRITE_TAC[COMPLEX_EQ; RE_CX; IM_CX]; ALL_TAC] THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; GSYM CX_ADD] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `norm(s:complex) / sqrt(Re z)` THEN
      ASM_SIMP_TAC[PG_CPOW_STEP] THEN REWRITE_TAC[real_div] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
      MATCH_MP_TAC REAL_LE_INV2 THEN
      ASM_SIMP_TAC[SQRT_MONO_LE; SQRT_POS_LT;
                   REAL_ARITH `&1 <= y ==> &0 < y`]];
    DISCH_THEN(MP_TAC o SPECL [`Cx(y + h)`; `Cx y`]) THEN
    REWRITE_TAC[ENDS_IN_SEGMENT; GSYM CX_SUB; COMPLEX_NORM_CX;
                GSYM CX_ADD] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 <= h ==> abs((y + h) - y) = h`] THEN
    DISCH_TAC THEN
    REWRITE_TAC[vk_kernel; GSYM CX_ADD; SIMPLE_COMPLEX_ARITH
                 `a / d - b / d:complex = (a - b) / d`] THEN
    ASM_SIMP_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_MUL; REAL_LE_LDIV_EQ;
                 REAL_LT_MUL] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
     `a <= b ==> b = c ==> a <= c`)) THEN
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The kernel K of the second difference, for Re s = 1/2.                    *)
(* PG_KERNEL_SECOND: K is a sum of H terms, each at most H / sqrt(x - H) by  *)
(* PG_KERNEL_SHIFT with y = x - H + j >= x - H >= 1 and h = H. By            *)
(* PG_KERNEL_SUM, K(s) s (s + 1) is (x + H)^(s + 1) - 2 x^(s + 1) +          *)
(* (x - H)^(s + 1); the three powers have modulus at most (x + H)^(3/2), and *)
(* |s + 1| >= |s|.                                                           *)
(* PG_KERNEL_SECOND_SQRT: for 2 H <= x, sqrt(x - H) >= sqrt(x) / 2 and       *)
(* (x + H)^(3/2) = (x + H) sqrt(x + H) <= 2 x * 2 sqrt(x) (PG_RPOW_3_2).     *)
(* ------------------------------------------------------------------------- *)

let PG_KERNEL_SECOND = prove
 (`!x H s. 1 <= H /\ &H + &1 <= x /\ Re s = &1 / &2
            ==> norm(vsum(0..H-1)
                      (\j. vk_kernel (x + &j) s - vk_kernel (x - &H + &j) s))
                <= &H pow 2 / sqrt(x - &H) /\
                norm(vsum(0..H-1)
                      (\j. vk_kernel (x + &j) s - vk_kernel (x - &H + &j) s))
                <= &4 * (x + &H) rpow (&3 / &2) / norm s pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= x - &H /\ &0 < x /\ &0 < x + &H`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `H:num` REAL_POS) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `&(CARD(0..H-1)) * &H / sqrt(x - &H)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_NORM_BOUND THEN REWRITE_TAC[FINITE_NUMSEG] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`x - &H + &j`; `&H`; `s:complex`] PG_KERNEL_SHIFT) THEN
      ASM_REWRITE_TAC[REAL_POS; REAL_ARITH `(x - h + j) + h:real = x + j`] THEN
      ANTS_TAC THENL
       [MP_TAC(SPEC `j:num` REAL_POS) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
      REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      REWRITE_TAC[REAL_POS] THEN MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
       [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC SQRT_MONO_LE THEN MP_TAC(SPEC `j:num` REAL_POS) THEN
        REAL_ARITH_TAC];
      ASM_SIMP_TAC[CARD_NUMSEG;
                   ARITH_RULE `1 <= H ==> (H - 1 + 1) - 0 = H`] THEN
      REWRITE_TAC[real_div; REAL_POW_2; REAL_MUL_ASSOC; REAL_LE_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < norm s /\ norm s <= norm(s + Cx(&1))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[COMPLEX_NORM_NZ] THEN DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN
      ASM_REWRITE_TAC[RE_CX] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `2` THEN
      ASM_REWRITE_TAC[ARITH_EQ; NORM_POS_LE; COMPLEX_SQNORM; RE_ADD; IM_ADD;
                      RE_CX; IM_CX] THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[VSUM_SUB_NUMSEG; PG_KERNEL_SUM] THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB] THEN
  REWRITE_TAC[REAL_ARITH `((x - h) + h - &1) + &1 = x`;
              REAL_ARITH `(x + h - &1) + &1 = x + h`;
              SIMPLE_COMPLEX_ARITH `a / d - b / d:complex = (a - b) / d`;
              COMPLEX_NORM_DIV; COMPLEX_NORM_MUL] THEN
  REWRITE_TAC[real_div; REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
  ASM_SIMP_TAC[NORM_POS_LE; REAL_LE_INV_EQ; REAL_LE_MUL] THEN CONJ_TAC THENL
   [MATCH_MP_TAC(NORM_ARITH
     `norm a <= e /\ norm b <= e /\ norm c <= e
      ==> norm((a - b) - (b - c):complex) <= &4 * e`) THEN
    ASM_SIMP_TAC[NORM_CPOW_REAL; REAL_CX; RE_CX; RE_ADD; rpow;
                 REAL_EXP_MONO_LE;
                 REAL_ARITH `&1 <= x - h ==> &0 < x - h`] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN
    MP_TAC(SPEC `H:num` REAL_POS) THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_INV2 THEN ASM_SIMP_TAC[REAL_POW_LT] THEN
    REWRITE_TAC[REAL_POW_2] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE]]);;

let PG_RPOW_3_2 = prove
 (`!y. &0 < y ==> y rpow (&3 / &2) = y * sqrt y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_ARITH `&3 / &2 = &1 + &1 / &2`] THEN
  ASM_SIMP_TAC[RPOW_ADD; RPOW_POW; REAL_POW_1; RPOW_SQRT; REAL_LT_IMP_LE]);;


let PG_KERNEL_SECOND_SQRT = prove
 (`!x H s. 1 <= H /\ &2 * &H <= x /\ Re s = &1 / &2
           ==> norm(vsum(0..H-1)
                     (\j. vk_kernel (x + &j) s - vk_kernel (x - &H + &j) s))
               <= &2 * &H pow 2 / sqrt x /\
               norm(vsum(0..H-1)
                     (\j. vk_kernel (x + &j) s - vk_kernel (x - &H + &j) s))
               <= &16 * x * sqrt x / norm s pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= &H` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < sqrt x /\ sqrt x pow 2 = x` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC SQRT_POS_LT; MATCH_MP_TAC SQRT_POW_2] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`x:real`; `H:num`; `s:complex`] PG_KERNEL_SECOND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `a <= a' /\ b <= b' ==> n <= a /\ n <= b ==> n <= a' /\ n <= b'`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[real_div; REAL_ARITH `&2 * h * i = h * &2 * i`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    SUBGOAL_THEN `&2 * inv(sqrt x) = inv(sqrt x / &2)` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_INV_DIV; real_div]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_RSQRT THEN ASM_REWRITE_TAC[REAL_POW_DIV] THEN
    ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[PG_RPOW_3_2; REAL_ARITH
     `&1 <= h /\ &2 * h <= x ==> &0 < x + h`] THEN
    REWRITE_TAC[REAL_ARITH
     `&4 * (a * b) / n <= &16 * x * s / n <=>
      (a * b) * inv n <= ((&2 * x) * (&2 * s)) * inv n`] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    REWRITE_TAC[REAL_LE_INV_EQ; REAL_LE_POW_2] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LSQRT THEN
      ASM_REWRITE_TAC[REAL_POW_MUL] THEN ASM_REAL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Sums over the zeros of Z in Re s > 0 with a <= |Im s| < b.                *)
(* PG_ZEROS_FINITE: these zeros are finite in number (VK_ZEROS_FINITE).      *)
(* PG_ZERO_SPLIT: for a <= b <= c the zeros with a <= |Im s| < c are those   *)
(* with a <= |Im s| < b and those with b <= |Im s| < c.                      *)
(* PG_ZERO_RING: a zero rho with k <= |Im rho| < k + 1 has Re rho = 1/2, so  *)
(* 0 < |rho| and k <= |rho| <= k + 2. Hence m(rho) <= (k + 2) m(rho) / |rho| *)
(* and, for k >= 1, m(rho) / |rho|^2 <= (1/k) m(rho) / |rho|. The sum of     *)
(* m(rho) / |rho| over the ring is at most C log(k + 3) / (k + 1)            *)
(* (VK_ZERO_RING); (k + 2) / (k + 1) <= 2 and                                *)
(* 1 / (k (k + 1)) = 1/k - 1/(k + 1).                                        *)
(* ------------------------------------------------------------------------- *)

let PG_ZEROS_FINITE = prove
 (`!a b. FINITE {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
                     a <= abs(Im z) /\ abs(Im z) < b}`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
                   abs(Im z) < b}` THEN
  REWRITE_TAC[VK_ZEROS_FINITE] THEN SET_TAC[]);;

let PG_ZERO_SPLIT = prove
 (`!f a b c.
         a <= b /\ b <= c
         ==> sum {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
                      a <= abs(Im z) /\ abs(Im z) < c} f =
             sum {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
                      a <= abs(Im z) /\ abs(Im z) < b} f +
             sum {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
                      b <= abs(Im z) /\ abs(Im z) < c} f`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (rand o rand) SUM_UNION o rand o snd) THEN
  REWRITE_TAC[PG_ZEROS_FINITE] THEN ANTS_TAC THENL
   [REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY; IN_ELIM_THM];
    DISCH_THEN(SUBST1_TAC o SYM) THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_UNION; IN_ELIM_THM]] THEN
  X_GEN_TAC `z:complex` THEN
  ASM_CASES_TAC `rh_zeta_continuation z = Cx(&0)` THEN ASM_REWRITE_TAC[] THEN
  ASM_REAL_ARITH_TAC);;

let PG_ZERO_RING = prove
 (`?C. &0 <= C /\
        !k. sum {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
                     &k <= abs(Im z) /\ abs(Im z) < &k + &1}
                (\z. &(rh_primes_zeta_order z))
            <= C * log(&k + &3) /\
            (1 <= k
             ==> sum {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
                          &k <= abs(Im z) /\ abs(Im z) < &k + &1}
                     (\z. &(rh_primes_zeta_order z) / norm z pow 2)
                 <= C * log(&k + &3) * (inv(&k) - inv(&k + &1)))`,
  X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC VK_ZERO_RING THEN
  EXISTS_TAC `&2 * C` THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `k:num` THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o SPEC `k:num`) THEN
  ABBREV_TAC
   `R = {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
             &k <= abs(Im z) /\ abs(Im z) < &k + &1}` THEN
  ABBREV_TAC `Sr = sum R (\z. &(rh_primes_zeta_order z) / norm z)` THEN
  SUBGOAL_THEN `&0 <= &k /\ &0 <= log(&k + &3)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_POS] THEN MATCH_MP_TAC LOG_POS THEN
    MP_TAC(SPEC `k:num` REAL_POS) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:complex.
        z IN R ==> &0 < norm z /\ &k <= norm z /\ norm z <= &k + &2`
  ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
    MP_TAC(SPEC `z:complex` COMPLEX_NORM_GE_RE_IM) THEN
    MP_TAC(SPEC `z:complex` COMPLEX_NORM_LE_RE_IM) THEN
    MP_TAC(SPEC `z:complex` VK_XI_ZERO_HALF) THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&k + &2) * Sr` THEN
    CONJ_TAC THENL
     [EXPAND_TAC "Sr" THEN REWRITE_TAC[GSYM SUM_LMUL] THEN
      MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN
      ASM_SIMP_TAC[REAL_ARITH `a * m / n:real = (m * a) / n`;
                   REAL_LE_RDIV_EQ] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_POS];
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `(&k + &2) * C * log(&k + &3) / (&k + &1)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[REAL_ARITH
       `a * C * l / b <= (&2 * C) * l <=>
        (C * l) * a / b <= (C * l) * &2`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LE_MUL] THEN
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&0 <= k ==> &0 < k + &1`] THEN
      ASM_REAL_ARITH_TAC];
    DISCH_TAC THEN
    SUBGOAL_THEN `&1 <= &k` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `inv(&k) * Sr` THEN
    CONJ_TAC THENL
     [EXPAND_TAC "Sr" THEN REWRITE_TAC[GSYM SUM_LMUL] THEN
      MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN
      REWRITE_TAC[real_div; REAL_POW_2; REAL_INV_MUL; REAL_ARITH
       `m * i * i <= k * m * i <=> (m * i) * i <= (m * i) * k`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_SIMP_TAC[REAL_LE_MUL; REAL_POS; REAL_LE_INV_EQ; NORM_POS_LE] THEN
      MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `inv(&k) * C * log(&k + &3) / (&k + &1)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_LE_INV_EQ];
        ALL_TAC] THEN
      SUBGOAL_THEN `inv(&k) - inv(&k + &1) = inv(&k) * inv(&k + &1)`
      SUBST1_TAC THENL
       [UNDISCH_TAC `&1 <= &k` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
      REWRITE_TAC[real_div; REAL_ARITH
       `i * C * l * j <= (&2 * C) * l * i * j <=>
        &0 <= C * l * i * j`] THEN
      REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
      ASM_REWRITE_TAC[REAL_LE_INV_EQ] THEN ASM_REAL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The number of the zeros up to a height, and the sum of m(rho) / |rho|^2   *)
(* from a height on.                                                         *)
(* PG_ZERO_COUNT: induction on N. The zeros with |Im rho| < N + 1 are those  *)
(* with |Im rho| < N and those of the ring k = N.                            *)
(* PG_ZERO_TAIL: for natural numbers 1 <= N <= M the sum over                *)
(* N <= |Im rho| < M is at most C log(M + 2) (1/N - 1/M), by induction on M; *)
(* for a real Th >= N take M = floor Th + 1, so that Th < M <= Th + 1.       *)
(* ------------------------------------------------------------------------- *)

let PG_ZERO_COUNT = prove
 (`?C. !N. sum {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
                    abs(Im z) < &N}
               (\z. &(rh_primes_zeta_order z))
           <= C * &N * log(&N + &2)`,
  X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC PG_ZERO_RING THEN
  EXISTS_TAC `C:real` THEN INDUCT_TAC THENL
   [REWRITE_TAC[REAL_ARITH `~(abs x < &0)`; EMPTY_GSPEC; SUM_CLAUSES;
                REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_LE_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\z:complex. &(rh_primes_zeta_order z)`; `&0`; `&N`; `&N + &1`]
   PG_ZERO_SPLIT) THEN
  REWRITE_TAC[REAL_ABS_POS; REAL_POS; REAL_ARITH `n <= n + &1`;
              GSYM REAL_OF_NUM_SUC] THEN
  DISCH_THEN SUBST1_TAC THEN POP_ASSUM MP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o SPEC `N:num`) THEN
  SUBGOAL_THEN `C * &N * log(&N + &2) <= C * &N * log(&N + &3)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
    MATCH_MP_TAC LOG_MONO_LE_IMP THEN MP_TAC(SPEC `N:num` REAL_POS) THEN
    REAL_ARITH_TAC;
    REWRITE_TAC[REAL_ARITH `(n + &1) + &2 = n + &3`] THEN REAL_ARITH_TAC]);;

let PG_ZERO_TAIL = prove
 (`?C. !N Th. 1 <= N /\ &N <= Th
              ==> sum {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
                           &N <= abs(Im z) /\ abs(Im z) < Th}
                      (\z. &(rh_primes_zeta_order z) / norm z pow 2)
                  <= C * log(Th + &3) / &N`,
  X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC PG_ZERO_RING THEN
  EXISTS_TAC `C:real` THEN
  SUBGOAL_THEN
   `!N M. 1 <= N /\ N <= M
          ==> sum {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
                       &N <= abs(Im z) /\ abs(Im z) < &M}
                  (\z. &(rh_primes_zeta_order z) / norm z pow 2)
              <= C * log(&M + &2) * (inv(&N) - inv(&M))`
  ASSUME_TAC THENL
   [GEN_TAC THEN INDUCT_TAC THEN
    REWRITE_TAC[ARITH_RULE `~(1 <= N /\ N <= 0)`] THEN STRIP_TAC THEN
    ASM_CASES_TAC `N = SUC M` THENL
     [ASM_REWRITE_TAC[REAL_ARITH `~(a <= x /\ x < a)`; EMPTY_GSPEC;
                      SUM_CLAUSES; REAL_SUB_REFL; REAL_MUL_RZERO;
                      REAL_LE_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN `N <= M /\ &0 < &N /\ &N <= &M` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LE; REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\z:complex. &(rh_primes_zeta_order z) / norm z pow 2`;
      `&N`; `&M`; `&M + &1`] PG_ZERO_SPLIT) THEN
    ASM_REWRITE_TAC[REAL_ARITH `n <= n + &1`; GSYM REAL_OF_NUM_SUC] THEN
    DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o SPEC `M:num`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `C * log(&M + &2) * (inv(&N) - inv(&M))
      <= C * log(&M + &3) * (inv(&N) - inv(&M))`
    MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC LOG_MONO_LE_IMP THEN MP_TAC(SPEC `M:num` REAL_POS) THEN
        REAL_ARITH_TAC;
        REWRITE_TAC[REAL_SUB_LE] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
        ASM_REWRITE_TAC[]];
      REWRITE_TAC[REAL_ARITH `(m + &1) + &2 = m + &3`] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`N:num`; `Th:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= &N` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
  MP_TAC(SPEC `Th:real` FLOOR_POS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `K:num`) THEN
  MP_TAC(SPEC `Th:real` FLOOR) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `N <= K + 1 /\ &N <= &K + &1` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_ADD] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `sum {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
             &N <= abs(Im z) /\ abs(Im z) < &(K + 1)}
        (\z. &(rh_primes_zeta_order z) / norm z pow 2)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN REWRITE_TAC[PG_ZEROS_FINITE] THEN
    SIMP_TAC[REAL_LE_DIV; REAL_POS; REAL_LE_POW_2] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; GSYM REAL_OF_NUM_ADD] THEN
    GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`N:num`; `K + 1`]) THEN
  ASM_REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
  REWRITE_TAC[REAL_SUB_LE; REAL_ARITH `a - b <= a <=> &0 <= b`;
              REAL_LE_INV_EQ] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC LOG_POS THEN MP_TAC(SPEC `K:num` REAL_POS) THEN
    REAL_ARITH_TAC;
    MATCH_MP_TAC LOG_MONO_LE_IMP THEN MP_TAC(SPEC `K:num` REAL_POS) THEN
    ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC;
    MP_TAC(SPEC `K:num` REAL_POS) THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The sum of m(rho) |K(rho)| over the zeros with |Im rho| < Th.             *)
(* PG_ZERO_KERNEL_SPLIT: below the height N each |K(rho)| is at most         *)
(* 2 H^2 / sqrt(x), and PG_ZERO_COUNT counts the zeros; from N on            *)
(* |K(rho)| <= 16 x sqrt(x) / |rho|^2, and PG_ZERO_TAIL bounds the sum.      *)
(* PG_POW_BOUNDS: the powers of x >= 2 that bound the arguments of the       *)
(* logarithms: x + 2 <= x^2, 8 <= x^3, x <= x^3 and x^3 + 4 <= x^4.          *)
(* PG_ZERO_KERNEL_SUM: N is the integer part of x / H, so that               *)
(* N H <= x < (N + 1) H <= 2 N H and 1 <= N <= x <= Th. Then                 *)
(* log(N + 2) <= log(x^2) and log(Th + 3) <= log(x^4),                       *)
(* N H^2 / sqrt(x) <= H sqrt(x) and x sqrt(x) / N <= 2 H sqrt(x).            *)
(* ------------------------------------------------------------------------- *)

let PG_ZERO_KERNEL_SPLIT = prove
 (`?C. &0 <= C /\
       !x H N Th.
         1 <= H /\ &2 * &H <= x /\ 1 <= N /\ &N <= Th
         ==> sum {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
                      abs(Im z) < Th}
                 (\z. &(rh_primes_zeta_order z) *
                      norm(vsum(0..H-1)
                            (\j. vk_kernel (x + &j) z -
                                 vk_kernel (x - &H + &j) z)))
             <= C * (&N * log(&N + &2) * &H pow 2 / sqrt x +
                     x * sqrt x * log(Th + &3) / &N)`,
  X_CHOOSE_TAC `C1:real` PG_ZERO_COUNT THEN
  X_CHOOSE_TAC `C2:real` PG_ZERO_TAIL THEN
  EXISTS_TAC `&2 * abs C1 + &16 * abs C2` THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 <= x /\ &0 <= sqrt x /\ &0 <= log(&N + &2) /\ &0 <= log(Th + &3)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `H:num` REAL_POS) THEN MP_TAC(SPEC `N:num` REAL_POS) THEN
    REPEAT STRIP_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\z. &(rh_primes_zeta_order z) *
         norm(vsum(0..H-1)
               (\j. vk_kernel (x + &j) z - vk_kernel (x - &H + &j) z))`;
    `&0`; `&N`; `Th:real`] PG_ZERO_SPLIT) THEN
  ASM_REWRITE_TAC[REAL_POS; REAL_ABS_POS] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(REAL_ARITH
   `&0 <= c1 * b /\ &0 <= c2 * a /\
    s1 <= &2 * c1 * a /\ s2 <= &16 * c2 * b
    ==> s1 + s2 <= (&2 * c1 + &16 * c2) * (a + b)`) THEN
  REPEAT CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[REAL_ABS_POS; REAL_POS; REAL_LE_DIV];
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[REAL_ABS_POS; REAL_POS; REAL_LE_DIV; REAL_LE_POW_2];
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `sum {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
               abs(Im z) < &N}
          (\z. &(rh_primes_zeta_order z)) * &2 * &H pow 2 / sqrt x` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM SUM_RMUL] THEN MATCH_MP_TAC SUM_LE THEN
      REWRITE_TAC[VK_ZEROS_FINITE; IN_ELIM_THM] THEN
      X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
      MP_TAC(SPECL [`x:real`; `H:num`; `z:complex`] PG_KERNEL_SECOND_SQRT) THEN
      ASM_SIMP_TAC[VK_XI_ZERO_HALF];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `(abs C1 * &N * log(&N + &2)) * &2 * &H pow 2 / sqrt x` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_DIV; REAL_POS; REAL_LE_POW_2] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `C1 * &N * log(&N + &2)` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_SIMP_TAC[REAL_LE_MUL; REAL_POS] THEN REAL_ARITH_TAC;
      REWRITE_TAC[real_div] THEN REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `sum {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
               &N <= abs(Im z) /\ abs(Im z) < Th}
          (\z. &(rh_primes_zeta_order z) / norm z pow 2) *
      &16 * x * sqrt x` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM SUM_RMUL] THEN MATCH_MP_TAC SUM_LE THEN
      REWRITE_TAC[PG_ZEROS_FINITE; IN_ELIM_THM] THEN
      X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
      REWRITE_TAC[REAL_ARITH
       `m / n * &16 * x * s = m * &16 * x * s / n`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
      MP_TAC(SPECL [`x:real`; `H:num`; `z:complex`] PG_KERNEL_SECOND_SQRT) THEN
      ASM_SIMP_TAC[VK_XI_ZERO_HALF];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(abs C2 * log(Th + &3) / &N) * &16 * x * sqrt x` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_SIMP_TAC[REAL_LE_MUL; REAL_POS] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `C2 * log(Th + &3) / &N` THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_SIMP_TAC[REAL_LE_DIV; REAL_POS] THEN REAL_ARITH_TAC;
      REWRITE_TAC[real_div] THEN REAL_ARITH_TAC]]);;

let PG_POW_BOUNDS = prove
 (`!x. &2 <= x
       ==> x + &2 <= x pow 2 /\ &8 <= x pow 3 /\ x <= x pow 3 /\
           x pow 3 + &4 <= x pow 4`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`&2`; `x:real`; `x:real`] REAL_LE_RMUL) THEN
  MP_TAC(SPECL [`&2`; `x:real`; `(x:real) pow 2`] REAL_LE_RMUL) THEN
  MP_TAC(SPECL [`&2`; `x:real`; `(x:real) pow 3`] REAL_LE_RMUL) THEN
  ASM_SIMP_TAC[REAL_POW_LE; REAL_ARITH `&2 <= x ==> &0 <= x`] THEN
  ASM_REAL_ARITH_TAC);;

let PG_ZERO_KERNEL_SUM = prove
 (`?C. &0 <= C /\
       !x H Th.
         &2 <= x /\ 1 <= H /\ &2 * &H <= x /\ x <= Th /\ Th <= x pow 3 + &1
         ==> sum {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
                      abs(Im z) < Th}
                 (\z. &(rh_primes_zeta_order z) *
                      norm(vsum(0..H-1)
                            (\j. vk_kernel (x + &j) z -
                                 vk_kernel (x - &H + &j) z)))
             <= C * &H * sqrt x * log x`,
  X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC PG_ZERO_KERNEL_SPLIT THEN
  EXISTS_TAC `&10 * C` THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= &H /\ &0 < &H` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LE; REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `x / &H` FLOOR_POS) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  MP_TAC(SPEC `x / &H` FLOOR) THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_LT_LDIV_EQ] THEN STRIP_TAC THEN
  SUBGOAL_THEN `1 <= N` ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `1 <= N <=> ~(N = 0)`] THEN
    DISCH_THEN SUBST_ALL_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= &N /\ &0 < &N` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LE; REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&H <= &N * &H /\ &N <= &N * &H` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`&N - &1`; `&H`] REAL_LE_MUL) THEN
    MP_TAC(SPECL [`&N`; `&H - &1`] REAL_LE_MUL) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < sqrt x /\ sqrt x * sqrt x = x` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_POW_2] THEN
    CONJ_TAC THENL [MATCH_MP_TAC SQRT_POS_LT; MATCH_MP_TAC SQRT_POW_2] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `x:real` PG_POW_BOUNDS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 <= log x /\
    &0 <= log(&N + &2) /\ log(&N + &2) <= &2 * log x /\
    &0 <= log(Th + &3) /\ log(Th + &3) <= &4 * log x`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    (MATCH_MP_TAC LOG_POS ORELSE MATCH_MP_TAC VK_LOG_LE) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:real`; `H:num`; `N:num`; `Th:real`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `x <= y ==> s <= x ==> s <= y`) THEN
  REWRITE_TAC[REAL_ARITH `(&10 * c) * t = c * &10 * t`] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH
   `a <= &2 * t /\ b <= &8 * t ==> a + b <= &10 * t`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[REAL_ARITH
     `n * l * h pow 2 / s:real = ((n * h) * h * l) / s`] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    REWRITE_TAC[REAL_ARITH
     `(&2 * h * s * l) * s = (s * s) * h * &2 * l`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_LMUL; REAL_POS];
    REWRITE_TAC[REAL_ARITH `x * s * l / n:real = (x * s * l) / n`] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    REWRITE_TAC[REAL_ARITH
     `(&8 * h * s * l) * n = (&2 * n * h) * s * &4 * l`] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_LMUL; REAL_LT_IMP_LE] THEN
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The second difference of P as a sum against a triangle.                   *)
(* PG_TRIANGLE: the sum over j < H telescopes to                             *)
(* (P(x + H) - P(x)) - (P(x) - P(x - H)) (PG_TELESCOPE). The three sums are  *)
(* written as sums over the n with 1 <= n <= x + H, with the term 0 where n  *)
(* is beyond the bound, and so is the sum on the right, as x - H >= 1. Term  *)
(* by term, the weights (x + H - n) - 2 (x - n) + (x - H - n) cancel for     *)
(* n <= x - H, and they are H - |n - x| for x - H < n <= x and for x < n.    *)
(* ------------------------------------------------------------------------- *)

let PG_TRIANGLE = prove
 (`!x H. 1 <= H /\ &H + &1 <= x
         ==> vsum(0..H-1)
              (\j. (vsum {n | 1 <= n /\ &n <= (x + &j) + &1}
                         (\n. Cx(mangoldt n) * Cx(((x + &j) + &1) - &n)) -
                    vsum {n | 1 <= n /\ &n <= x + &j}
                         (\n. Cx(mangoldt n) * Cx((x + &j) - &n))) -
                   (vsum {n | 1 <= n /\ &n <= (x - &H + &j) + &1}
                         (\n. Cx(mangoldt n) * Cx(((x - &H + &j) + &1) - &n)) -
                    vsum {n | 1 <= n /\ &n <= x - &H + &j}
                         (\n. Cx(mangoldt n) * Cx((x - &H + &j) - &n)))) =
             Cx(sum {n | x - &H < &n /\ &n <= x + &H}
                    (\n. mangoldt n * (&H - abs(&n - x))))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `P = \y. vsum {n | 1 <= n /\ &n <= y}
                 (\n. Cx(mangoldt n) * Cx(y - &n))` THEN
  SUBGOAL_THEN
   `!y. vsum {n | 1 <= n /\ &n <= y} (\n. Cx(mangoldt n) * Cx(y - &n)) = P y`
   (fun th -> REWRITE_TAC[th])
  THENL [EXPAND_TAC "P" THEN REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[VSUM_SUB_NUMSEG; PG_TELESCOPE] THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB] THEN
  REWRITE_TAC[REAL_ARITH `((x - h) + h - &1) + &1 = x`;
              REAL_ARITH `(x + h - &1) + &1 = x + h`] THEN
  EXPAND_TAC "P" THEN
  REWRITE_TAC[GSYM CX_MUL; VSUM_CX; GSYM CX_SUB; CX_INJ] THEN
  ABBREV_TAC `A = {n | 1 <= n /\ &n <= x + &H}` THEN
  SUBGOAL_THEN `FINITE(A:num->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "A" THEN REWRITE_TAC[FINITE_NUM_RANGE_LE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{n | 1 <= n /\ &n <= x} = {n | n IN A /\ &n <= x} /\
    {n | 1 <= n /\ &n <= x - &H} = {n | n IN A /\ &n <= x - &H} /\
    {n | x - &H < &n /\ &n <= x + &H} = {n | n IN A /\ x - &H < &n}`
   (REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC)
  THENL
   [EXPAND_TAC "A" THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; GSYM REAL_OF_NUM_LE] THEN
    REPEAT CONJ_TAC THEN X_GEN_TAC `n:num` THEN
    MP_TAC(SPEC `H:num` REAL_POS) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_RESTRICT_SET; GSYM SUM_SUB] THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  ASM_SIMP_TAC[REAL_ARITH `n <= x ==> abs(n - x) = x - n`;
               REAL_ARITH `~(n <= x) ==> abs(n - x) = n - x`] THEN
  MP_TAC(SPEC `H:num` REAL_POS) THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The explicit formula at one height for all y from 1 to 2 x - 1.           *)
(* PG_EXPLICIT_HEIGHT: for x >= 2 let Th be a good height between x^3 and    *)
(* x^3 + 1 (VK_XI_LD_GOOD_HEIGHT); log(Th) and log(x^3 + 2) are at most      *)
(* 4 log(x). For 1 <= y <= 2 x - 1, (y + 1)^3 <= 8 x^3 <= 8 Th <= Th^2, so   *)
(* the three terms of VK_EXPLICIT_ZEROS are at most 6144,                    *)
(* 8 (16 |C1| l^2 + 1) and 32 |C3| X l^2, where l = log(x) >= 1/2,           *)
(* X = x^(9/20) >= 1, (y + 1)^(9/20) <= 2 X, and C1, C3 are the constants of *)
(* VK_XI_LD_GOOD_HEIGHT and VK_LEFT_EDGE; and 1 <= 4 l^2 <= 4 X l^2.         *)
(* ------------------------------------------------------------------------- *)

let PG_EXPLICIT_HEIGHT = prove
 (`?C. &0 <= C /\
       !x. &2 <= x
           ==> ?Th. x pow 3 <= Th /\ Th <= x pow 3 + &1 /\
                    !y. &1 <= y /\ y + &1 <= &2 * x
                        ==> norm((vsum {n | 1 <= n /\ &n <= y + &1}
                                       (\n. Cx(mangoldt n) *
                                            Cx((y + &1) - &n)) -
                                  vsum {n | 1 <= n /\ &n <= y}
                                       (\n. Cx(mangoldt n) * Cx(y - &n))) -
                                 Cx(y + &1 / &2) +
                                 vsum {z | rh_zeta_continuation z = Cx(&0) /\
                                           &0 < Re z /\ abs(Im z) < Th}
                                      (\z. Cx(&(rh_primes_zeta_order z)) *
                                           vk_kernel y z))
                            <= C * x rpow (&9 / &20) * log x pow 2`,
  X_CHOOSE_THEN `C1:real` (LABEL_TAC "good") VK_XI_LD_GOOD_HEIGHT THEN
  X_CHOOSE_THEN `C3:real` (LABEL_TAC "left") VK_LEFT_EDGE THEN
  EXISTS_TAC `&24608 + &128 * abs C1 + &32 * abs C3` THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  MP_TAC(SPEC `x:real` PG_POW_BOUNDS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&1 / &2 <= log x` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `log(&2)` THEN
    REWRITE_TAC[LOG_2_BOUNDS] THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "good" (MP_TAC o SPEC `(x:real) pow 3`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `Th:real` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:real` THEN STRIP_TAC THEN
  ABBREV_TAC `B = C1 * log(x pow 3 + &2) pow 2` THEN
  SUBGOAL_THEN `&0 <= B` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `&2:real`) THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    MESON_TAC[NORM_POS_LE; REAL_LE_TRANS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= log Th /\ log Th <= &4 * log x /\
    &0 <= log(x pow 3 + &2) /\ log(x pow 3 + &2) <= &4 * log x`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    (MATCH_MP_TAC LOG_POS ORELSE MATCH_MP_TAC VK_LOG_LE) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&1 <= x rpow (&9 / &20) /\ &0 <= exp(&9 / &20 * log(y + &1)) /\
    exp(&9 / &20 * log(y + &1)) <= &2 * x rpow (&9 / &20)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[rpow; REAL_ARITH `&2 <= x ==> &0 < x`; REAL_EXP_POS_LE] THEN
    CONJ_TAC THENL
     [MP_TAC(SPEC `&9 / &20 * log x` REAL_EXP_LE_X) THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `&2 * exp(&9 / &20 * log x) = exp(log(&2) + &9 / &20 * log x)`
    SUBST1_TAC THENL
     [SIMP_TAC[REAL_EXP_ADD; EXP_LOG; REAL_ARITH `&0 < &2`]; ALL_TAC] THEN
    REWRITE_TAC[REAL_EXP_MONO_LE] THEN
    MP_TAC(SPECL [`y + &1`; `&2 * x`] LOG_MONO_LE_IMP) THEN
    ASM_SIMP_TAC[LOG_MUL; REAL_ARITH `&0 < &2`;
                 REAL_ARITH `&2 <= x ==> &0 < x`] THEN
    MP_TAC LOG_2_BOUNDS THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `X = x rpow (&9 / &20)` THEN
  SUBGOAL_THEN
   `&0 < Th /\ (y + &1) pow 3 <= &8 * Th /\ &8 * Th <= Th pow 2`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&2 * x) pow 3` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
        REWRITE_TAC[REAL_POW_MUL] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
        ASM_REAL_ARITH_TAC];
      REWRITE_TAC[REAL_POW_2] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`y:real`; `Th:real`; `B:real`] VK_EXPLICIT_ZEROS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  USE_THEN "left" (MP_TAC o SPECL [`y:real`; `Th:real`]) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(y + &1) pow 3 / Th <= &8 /\
    (B + &1) * (y + &1) pow 3 / Th pow 2 <= (B + &1) * &1 /\
    B <= abs C1 * (&4 * log x) pow 2 /\
    C3 * exp(&9 / &20 * log(y + &1)) * log Th pow 2
    <= abs C3 * (&2 * X) * (&4 * log x) pow 2 /\
    (&1 / &2) pow 2 <= log x pow 2 /\
    &1 * log x pow 2 <= X * log x pow 2 /\
    abs C1 * &1 * log x pow 2 <= abs C1 * X * log x pow 2`
  MP_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_LDIV_EQ];
      MATCH_MP_TAC REAL_LE_LMUL THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_POW_LT] THEN ASM_REAL_ARITH_TAC;
      EXPAND_TAC "B" THEN MATCH_MP_TAC REAL_LE_LMUL_ABS THEN
      ASM_SIMP_TAC[REAL_LE_POW_2; REAL_POW_LE2];
      MATCH_MP_TAC REAL_LE_LMUL_ABS THEN
      ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_MUL2; REAL_LE_POW_2; REAL_POW_LE2];
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2];
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2]];
    REPEAT(POP_ASSUM MP_TAC) THEN REWRITE_TAC[real_div] THEN
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The explicit formula for the second difference.                           *)
(* PG_PAIR_SUM: a sum over j < H of differences f(x + j) - f(x - H + j) has  *)
(* a norm of at most 2 H E if |f(y)| <= E for x - H <= y <= x + H - 1.       *)
(* PG_EXPLICIT_SECOND: for f the remainder of the explicit formula, that sum *)
(* is S - H^2 + the sum of m(rho) K(rho): by PG_TRIANGLE for the sums with   *)
(* Lambda, as (x + j + 1/2) - (x - H + j + 1/2) = H, and by an exchange of   *)
(* the sum over j with the sum over the zeros.                               *)
(* ------------------------------------------------------------------------- *)

let PG_PAIR_SUM = prove
 (`!f:real->complex x H E.
         (!y. x - &H <= y /\ y + &1 <= x + &H ==> norm(f y) <= E)
         ==> 1 <= H
             ==> norm(vsum(0..H-1) (\j. f(x + &j) - f(x - &H + &j)))
                 <= &2 * &H * E`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `&(CARD(0..H-1)) * &2 * E` THEN CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_NORM_BOUND THEN
    REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; LE_0] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 <= &j /\ &j + &1 <= &H` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_LE] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC(NORM_ARITH
     `norm a <= e /\ norm b <= e ==> norm(a - b:complex) <= &2 * e`) THEN
    CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[CARD_NUMSEG;
                 ARITH_RULE `1 <= H ==> (H - 1 + 1) - 0 = H`] THEN
    REAL_ARITH_TAC]);;

let PG_EXPLICIT_SECOND = prove
 (`!x H Th E.
         1 <= H /\ &H + &1 <= x /\
         (!y. x - &H <= y /\ y + &1 <= x + &H
              ==> norm((vsum {n | 1 <= n /\ &n <= y + &1}
                             (\n. Cx(mangoldt n) * Cx((y + &1) - &n)) -
                        vsum {n | 1 <= n /\ &n <= y}
                             (\n. Cx(mangoldt n) * Cx(y - &n))) -
                       Cx(y + &1 / &2) +
                       vsum {z | rh_zeta_continuation z = Cx(&0) /\
                                 &0 < Re z /\ abs(Im z) < Th}
                            (\z. Cx(&(rh_primes_zeta_order z)) *
                                 vk_kernel y z))
                  <= E)
         ==> abs(sum {n | x - &H < &n /\ &n <= x + &H}
                     (\n. mangoldt n * (&H - abs(&n - x))) - &H pow 2)
             <= &2 * &H * E +
                sum {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
                         abs(Im z) < Th}
                    (\z. &(rh_primes_zeta_order z) *
                         norm(vsum(0..H-1)
                               (\j. vk_kernel (x + &j) z -
                                    vk_kernel (x - &H + &j) z)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP PG_PAIR_SUM) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `Zs = {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
              abs(Im z) < Th}` THEN
  SUBGOAL_THEN `FINITE(Zs:complex->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "Zs" THEN REWRITE_TAC[VK_ZEROS_FINITE]; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_RING
   `((q1 - c1) + v1) - ((q2 - c2) + v2):complex =
    (q1 - q2) + (v1 - v2) + (c2 - c1)`] THEN
  ASM_SIMP_TAC[GSYM VSUM_SUB; GSYM COMPLEX_SUB_LDISTRIB; GSYM CX_SUB;
               REAL_ARITH
                `((x - h + j) + &1 / &2) - ((x + j) + &1 / &2) = --h`] THEN
  ASM_SIMP_TAC[VSUM_ADD_NUMSEG; PG_TRIANGLE; VSUM_CONST_NUMSEG; COMPLEX_CMUL;
               ARITH_RULE `1 <= H ==> (H - 1 + 1) - 0 = H`] THEN
  MP_TAC(ISPECL
   [`\j z. Cx(&(rh_primes_zeta_order z)) *
           (vk_kernel (x + &j) z - vk_kernel (x - &H + &j) z)`;
    `0..H-1`; `Zs:complex->bool`] VSUM_SWAP) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG] THEN DISCH_THEN SUBST1_TAC THEN
  SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
  REWRITE_TAC[GSYM CX_MUL; REAL_ARITH `h * --h:real = --(h pow 2)`;
              CX_NEG] THEN
  GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [GSYM COMPLEX_NORM_CX] THEN
  REWRITE_TAC[CX_SUB] THEN
  MATCH_MP_TAC(NORM_ARITH
   `norm w <= s
    ==> norm(a + w + --b) <= e ==> norm(a - b:complex) <= e + s`) THEN
  MATCH_MP_TAC VSUM_NORM_LE THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_NUM;
                  REAL_LE_REFL]);;

(* ------------------------------------------------------------------------- *)
(* The sum of Lambda over the interval (x - H, x + H]. The height is that of *)
(* PG_EXPLICIT_HEIGHT; the points y = x + j and y = x - H + j, j < H, have   *)
(* 1 <= x - H <= y and y + 1 <= x + H <= 2 x, and x <= x^3 <= Th. Term by    *)
(* term S <= H (psi(x + H) - psi(x - H)). The constant is 2 C1 + C2 with the *)
(* constants of PG_EXPLICIT_HEIGHT and PG_ZERO_KERNEL_SUM, which are not     *)
(* negative.                                                                 *)
(* ------------------------------------------------------------------------- *)

let PG_PSI_SHORT_INTERVAL = prove
 (`?C. !x H. &2 <= x /\ 1 <= H /\ &2 * &H <= x
             ==> &H pow 2 -
                 C * (&H * sqrt x * log x +
                      &H * x rpow (&9 / &20) * log x pow 2 + &1)
                 <= &H * sum {n | x - &H < &n /\ &n <= x + &H} mangoldt`,
  X_CHOOSE_THEN `C1:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "height"))
    PG_EXPLICIT_HEIGHT THEN
  X_CHOOSE_THEN `C2:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "zeros"))
    PG_ZERO_KERNEL_SUM THEN
  EXISTS_TAC `&2 * C1 + C2` THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= &H /\ &H + &1 <= x` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH
     `&1 <= h /\ &2 * h <= x ==> &1 <= h /\ h + &1 <= x`) THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LE];
    ALL_TAC] THEN
  USE_THEN "height" (MP_TAC o SPEC `x:real`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Th:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`x:real`; `H:num`; `Th:real`;
                 `C1 * x rpow (&9 / &20) * log x pow 2`]
        PG_EXPLICIT_SECOND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:real` THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "zeros" (MP_TAC o SPECL [`x:real`; `H:num`; `Th:real`]) THEN
  ANTS_TAC THENL
   [MP_TAC(SPEC `x:real` PG_POW_BOUNDS) THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum {n | x - &H < &n /\ &n <= x + &H}
        (\n. mangoldt n * (&H - abs(&n - x)))
    <= &H * sum {n | x - &H < &n /\ &n <= x + &H} mangoldt`
  MP_TAC THENL
   [REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_LE THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{n | 1 <= n /\ &n <= x + &H}` THEN
      REWRITE_TAC[FINITE_NUM_RANGE_LE; SUBSET; IN_ELIM_THM;
                  GSYM REAL_OF_NUM_LE] THEN
      GEN_TAC THEN ASM_REAL_ARITH_TAC;
      X_GEN_TAC `n:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[MANGOLDT_POS_LE] THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= C1 * &H * sqrt x * log x /\
    &0 <= C2 * &H * x rpow (&9 / &20) * log x pow 2`
  MP_TAC THENL
   [CONJ_TAC THEN REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_REWRITE_TAC[REAL_POS; REAL_LE_POW_2] THENL
     [MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

prioritize_real();;
prioritize_num();;
