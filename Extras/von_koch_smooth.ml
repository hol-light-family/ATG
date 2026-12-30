(* ========================================================================= *)
(* Von Koch's theorem with a smooth weight, for an entire function of        *)
(* polynomial growth whose zeros in Re s > 0 lie on the critical line: the   *)
(* sum of a(n) w((n - x) / (eta x)) over a window [x, x + eta x], and the    *)
(* sum of a(n) W(n) for a weight W with two derivatives.                     *)
(*                                                                           *)
(*   VON_KOCH_GENERAL_SMOOTH                                                 *)
(*     |- ?C. !f a e m K w w1 w2 W x eta.                                    *)
(*          f holomorphic_on (:complex) /\ &1 <= K /\                        *)
(*          (!s. &1 / &10 <= Re s                                            *)
(*               ==> norm(f s) <= K * (norm s + &1) pow m) /\                *)
(*          (!t. &1 / &4 <= norm(f(Cx(&2) + ii * Cx t))) /\                  *)
(*          (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\            *)
(*          abs e <= &1 /\                                                   *)
(*          (!n. 1 <= n ==> norm(a n) <= (&m + &1) * mangoldt n) /\          *)
(*          (!s. &1 < Re s                                                   *)
(*               ==> Cx e / (s - Cx(&1)) - complex_derivative f s / f s =    *)
(*                   dseries a s) /\                                         *)
(*          (!v. (w has_real_derivative w1 v) (atreal v)) /\                 *)
(*          (!v. (w1 has_real_derivative w2 v) (atreal v)) /\                *)
(*          w2 real_continuous_on (:real) /\                                 *)
(*          (!v. v <= &0 \/ &1 <= v ==> w v = &0) /\                         *)
(*          (!v. abs(w v) <= W) /\ (!v. abs(w2 v) <= W) /\                   *)
(*          &2 <= x /\ &0 < eta /\ eta <= &1                                 *)
(*          ==> norm(vsum {n | 1 <= n /\ x <= &n /\ &n <= x + eta * x}       *)
(*                        (\n. a n * Cx(w((&n - x) / (eta * x)))) -          *)
(*                   Cx(e * eta * x *                                        *)
(*                      real_integral (real_interval[&0,&1]) w))             *)
(*              <= C * W * sqrt x *                                          *)
(*                 (log K + (&m + &1) * (&1 + log(inv eta)))                 *)
(*   VON_KOCH_GENERAL_WEIGHT                                                 *)
(*     |- ?C. !f a e m K W W1 W2 x1 x2 B0 B2 A N.                            *)
(*          f holomorphic_on (:complex) /\ &1 <= K /\                        *)
(*          (!s. &1 / &10 <= Re s                                            *)
(*               ==> norm(f s) <= K * (norm s + &1) pow m) /\                *)
(*          (!t. &1 / &4 <= norm(f(Cx(&2) + ii * Cx t))) /\                  *)
(*          (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\            *)
(*          abs e <= &1 /\                                                   *)
(*          (!n. 1 <= n ==> norm(a n) <= (&m + &1) * mangoldt n) /\          *)
(*          (!s. &1 < Re s                                                   *)
(*               ==> Cx e / (s - Cx(&1)) - complex_derivative f s / f s =    *)
(*                   dseries a s) /\                                         *)
(*          &1 <= x1 /\ x1 <= x2 /\                                          *)
(*          (!u. (W has_real_derivative W1 u) (atreal u)) /\                 *)
(*          (!u. (W1 has_real_derivative W2 u) (atreal u)) /\                *)
(*          W2 real_continuous_on real_interval[x1,x2] /\                    *)
(*          (!u. u <= x1 \/ x2 <= u ==> W u = &0) /\                         *)
(*          (!u. abs(W u) <= B0) /\ (!u. abs(W2 u) <= B2) /\ &1 <= N /\      *)
(*          B0 * (x2 - x1) * N <= A * sqrt x1 /\                             *)
(*          B2 * (x2 - x1) * x2 * sqrt x2 <= A * N                           *)
(*          ==> norm(vsum {n | 1 <= n /\ &n <= x2} (\n. a n * Cx(W(&n))) -   *)
(*                   Cx(e * real_integral (real_interval[x1,x2]) W))         *)
(*              <= C * A * (log K + (&m + &1) * log(N + &1))                 *)
(*                                                                           *)
(* In both theorems f is an admissible function in the sense of              *)
(* Extras/von_koch_zeta.ml (vk_admissible m K f, written out here) whose     *)
(* zeros in Re s > 0 have the real part 1/2, a is a sequence with            *)
(* |a(n)| <= (m + 1) Lambda(n) (mangoldt, Examples/mangoldt.ml) and e a real *)
(* number with |e| <= 1 such that e/(s - 1) - f'/f(s) is the Dirichlet       *)
(* series of a (dseries, Sieve/dseries.ml) for Re s > 1: the hypotheses of   *)
(* VON_KOCH_GENERAL_CESARO_SHARP of Extras/von_koch_cesaro.ml.               *)
(*                                                                           *)
(* The first theorem. w is a function on the real line with w' = w1 and      *)
(* w1' = w2 at every point, w2 continuous, and w = 0 outside the open        *)
(* interval from 0 to 1; the number W bounds |w| and |w2|. For x >= 2 and    *)
(* 0 < eta <= 1 the sum of the a(n) w((n - x) / (eta x)) over the n of the   *)
(* window [x, x + eta x] is e eta x times the integral of w from 0 to 1,     *)
(* with an error of at most                                                  *)
(*   C W sqrt x (log K + (m + 1) (1 + log(1 / eta))),                        *)
(* and C does not depend on f, a, e, m, K, w, W, x or eta. Nothing is asked  *)
(* of w at the points 0 and 1: the hypotheses give w = w1 = 0 there. The     *)
(* weight need not be positive, and it need not be smooth: two derivatives   *)
(* are enough, the second one continuous. For eta below 1 / sqrt x the       *)
(* estimate holds and says no more than the trivial bound.                   *)
(*                                                                           *)
(* The second theorem is the general form. W is a function on the real       *)
(* line with W' = W1 and W1' = W2 at every point, W2 continuous on the       *)
(* interval [x1,x2], 1 <= x1 <= x2, and W = 0 outside the open interval      *)
(* from x1 to x2; B0 bounds |W| and B2 bounds |W2|; A and N >= 1 are         *)
(* numbers with                                                              *)
(*   B0 (x2 - x1) N <= A sqrt x1   and   B2 (x2 - x1) x2 sqrt x2 <= A N.     *)
(* Then the sum of the a(n) W(n) is e times the integral of W, with an       *)
(* error of at most C A (log K + (m + 1) log(N + 1)). The first theorem is   *)
(* the case W(u) = w((u - x) / (eta x)) on [x, x + eta x], with N = 1 / eta  *)
(* and A = 3 W sqrt x.                                                       *)
(*                                                                           *)
(* In the statements & embeds the natural numbers in the real numbers and    *)
(* Cx the real numbers in the complex numbers; (w has_real_derivative d)     *)
(* (atreal v) says that w has the derivative d at the point v, so that w1    *)
(* and w2 are the first and the second derivative of w as functions on the   *)
(* line; real_integral (real_interval[a,b]) is the integral over [a,b] of    *)
(* Multivariate/realanalysis.ml (the functions here are continuous). The     *)
(* window is closed; w vanishes at 0 and at 1, so its two ends do not        *)
(* count. For eta = 1 it is [x, 2 x].                                        *)
(*                                                                           *)
(* For the zeta function (f(s) = (s - 1) zeta(s), a = Lambda, e = 1) the     *)
(* first theorem says that the sum of Lambda(n) w((n - x) / (eta x)) is      *)
(* eta x times the integral of w up to O(sqrt x (1 + log(1 / eta))). In      *)
(* general the error is linear in log K and in m, and this is what a count   *)
(* of the prime ideals of a number field with norm in a short interval       *)
(* needs: there log K is of the size of the logarithm of the discriminant    *)
(* and m of the size of the degree (Extras/prime_ideal_theorem.ml). From     *)
(* the theorem with the Cesaro weight alone one gets the same main term      *)
(* with an error that has 1 / eta in the place of 1 + log(1 / eta), which    *)
(* is too much for short intervals.                                          *)
(*                                                                           *)
(* The explicit formula with a smooth weight and its Mellin transform is     *)
(* classical (H. Iwaniec and E. Kowalski, Analytic number theory, 2004,      *)
(* chapter 5; for the estimates under the Riemann hypothesis                 *)
(* H. L. Montgomery and R. C. Vaughan, Multiplicative number theory I,       *)
(* chapter 13). Here the contour stays in the half-plane Re s > 0, as in the *)
(* other files of von Koch's theorem: no functional equation and no gamma    *)
(* function. And the weight has two derivatives only: its transform decays   *)
(* like 1 / |s|^2, which is enough, as the sum of the 1 / |rho|^2 over the   *)
(* zeros rho converges.                                                      *)
(*                                                                           *)
(* Notation. M(s), the kernel of the weight W on [x1,x2], is the integral of *)
(* W(u) u^(s - 1) over [x1,x2] (the Mellin transform of W), written          *)
(*   integral (interval[lift x1,lift x2])                                    *)
(*            (\t. Cx(W(drop t)) * Cx(drop t) cpow (s - Cx(&1)));            *)
(* N(s) = e/(s - 1) - f'/f(s); c = m + 1; the height of a rectangle is       *)
(* written Th. The Cesaro sum of a at y is the sum of the a(n) (1 - n/y)     *)
(* over the n <= y, and y^s / (s (s + 1)) is the Cesaro kernel.              *)
(*                                                                           *)
(* The route.                                                                *)
(* - The kernel. M is an entire function (VKS_KERNEL_HOLOMORPHIC) and M(1)   *)
(*   is the integral of W (VKS_KERNEL_AT_1). Two integrations by parts,      *)
(*   made as one application of the fundamental theorem of calculus to       *)
(*   W1(u) u^(s + 1) - (s + 1) W(u) u^s, give                                *)
(*     s (s + 1) M(s) = the integral of W2(u) u^(s + 1) over [x1,x2]         *)
(*   (VKS_PARTS_INTEGRAL, VKS_KERNEL_PARTS); the integrated terms vanish as  *)
(*   W = W1 = 0 at x1 and at x2 (VKS_WEIGHT_ENDS). Hence                     *)
(*     |M(s)| <= B0 (x2 - x1) x1^(Re s - 1)             for Re s <= 1,       *)
(*     |M(s)| <= B2 (x2 - x1) x2^(Re s + 1) / |s|^2     for Re s > 0         *)
(*   (VKS_KERNEL_BOUND1, VKS_KERNEL_BOUND2).                                 *)
(* - The weight as an integral of Cesaro weights. For every real c, W(c) is  *)
(*   the integral of W2(y) max(y - c, 0) over [x1,x2] (VKS_WEIGHT_TAYLOR).   *)
(*   So the sum of the a(n) W(n) is the integral of W2(y) y times the        *)
(*   Cesaro sum of a at y (VKS_WEIGHT_SUM), and by the formula above M(s)    *)
(*   is the integral of W2(y) y times the Cesaro kernel.                     *)
(* - Perron's formula for M. For each y > 0 the integral of N times the      *)
(*   Cesaro kernel from 2 - i Th to 2 + i Th is 2 pi i times the Cesaro sum  *)
(*   at y, up to 384 c y^2 / Th (VK_CESARO_RIGHT_EDGE of                     *)
(*   Extras/von_koch_cesaro.ml). Multiplied by W2(y) y and integrated over   *)
(*   [x1,x2] this is Perron's formula for M: the integral of N M over the    *)
(*   same segment is 2 pi i times the sum of the a(n) W(n), up to            *)
(*   384 c B2 (x2 - x1) x2^3 / Th (VKS_RIGHT_EDGE). The one exchange of two  *)
(*   integrals is VKS_KERNEL_EXCHANGE, by Fubini's theorem for a continuous  *)
(*   function on a rectangle (VKS_FUBINI_RECT).                              *)
(* - The theorem for a kernel. VON_KOCH_GENERAL_KERNEL of                    *)
(*   Extras/von_koch_cesaro.ml is the explicit formula on the rectangle      *)
(*   [9/20,2] x [-Th,Th] for a kernel k that is holomorphic in Re s > 0,     *)
(*   with |k(s)| <= A N / (N + |s|)^2 on the lines Re s = 9/20 and           *)
(*   Re s = 1/2, |k(s)| <= R / |s|^2 in the strip between 9/20 and 2, and    *)
(*   Perron's formula with the error R / Th: the sum S of that formula is    *)
(*   e k(1) up to C A (log K + c log(N + 1)). For x1 >= 1 the two bounds     *)
(*   for M give |M(s)| N <= A and |M(s)| |s|^2 <= A N on the two lines,      *)
(*   which is the decay 4 A N / (N + |s|)^2 (VKS_DECAY_MIN,                  *)
(*   VKS_KERNEL_LINES): N is the height at which the two bounds cross. In    *)
(*   the strip |M(s)| <= B2 (x2 - x1) x2^3 / |s|^2 (VKS_KERNEL_STRIP). This  *)
(*   is VON_KOCH_GENERAL_WEIGHT, with the constant 4 C.                      *)
(* - The window. W(u) = w((u - x) / h) with h = eta x has the derivatives    *)
(*   w1((u - x) / h) / h and w2((u - x) / h) / h^2 (VKS_WINDOW_DERIV) and    *)
(*   the integral h times that of w (VKS_WINDOW_INTEGRAL). With B0 = W,      *)
(*   B2 = W / h^2, N = 1 / eta and A = 3 W sqrt x the two conditions hold,   *)
(*   as x + h <= 2 x; and log(1 / eta + 1) <= 1 + log(1 / eta). This is      *)
(*   VON_KOCH_GENERAL_SMOOTH, with the constant 3 |C|.                       *)
(*                                                                           *)
(* The file needs Extras/von_koch_zeta.ml (vk_admissible),                   *)
(* Extras/von_koch_contour.ml (VK_MANGOLDT_BOUND, VK_VSUM_SCALE) and         *)
(* Extras/von_koch_cesaro.ml (VK_CESARO_RIGHT_EDGE,                          *)
(* VON_KOCH_GENERAL_KERNEL). Of HOL Light it uses                            *)
(* FUBINI_HAS_ABSOLUTE_INTEGRAL and INTEGRAL_SWAP_CONTINUOUS                 *)
(* (Multivariate/measure.ml), FUNDAMENTAL_THEOREM_OF_CALCULUS,               *)
(* HAS_INTEGRAL_BOUND and ABSOLUTELY_INTEGRABLE_CONTINUOUS                   *)
(* (Multivariate/integration.ml), HOLOMORPHIC_ON_INTEGRAL_LOCAL,             *)
(* PATH_INTEGRAL_INTEGRAL and PATH_INTEGRABLE_CONTINUOUS_LINEPATH            *)
(* (Multivariate/cauchy.ml), HAS_VECTOR_DERIVATIVE_REAL_COMPLEX              *)
(* (Multivariate/canal.ml), HAS_COMPLEX_DERIVATIVE_CPOW and the lemmas on    *)
(* cpow, rpow and log (Multivariate/transcendentals.ml),                     *)
(* REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS_INTERIOR_STRONG,                     *)
(* HAS_REAL_INTEGRAL_AFFINITY and REAL_DIFF_CHAIN_ATREAL                     *)
(* (Multivariate/realanalysis.ml), HOLOMORPHIC_DSERIES_ABS                   *)
(* (Sieve/dseries.ml) and SEGMENT_VERTICAL_LINE (Sieve/perron.ml). All of    *)
(* these are read by the load of Extras/von_koch_cesaro.ml.                  *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/von_koch_zeta.ml";;
type_invention_error := false;;
needs "Extras/von_koch_contour.ml";;
type_invention_error := false;;
needs "Extras/von_koch_cesaro.ml";;
type_invention_error := false;;
needs "Examples/mangoldt.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Multivariate/canal.ml";;
needs "Multivariate/integration.ml";;
needs "Multivariate/measure.ml";;
needs "Multivariate/cauchy.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Sieve/dseries.ml";;
needs "Sieve/perron.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Two lemmas that are not on the weight.                                    *)
(* VKS_FUBINI_RECT: for a continuous function on a rectangle the inner       *)
(* integral is an integrable function of the outer variable, and the two     *)
(* iterated integrals agree (FUBINI_HAS_ABSOLUTE_INTEGRAL for the function   *)
(* that is 0 outside the rectangle, and INTEGRAL_SWAP_CONTINUOUS).           *)
(* VKS_DECAY_MIN: a number x with x <= A / N and x <= A N / r^2 is at most   *)
(* 4 A N / (N + r)^2, as N + r <= 2 max(N,r). This makes one bound of        *)
(* quadratic decay out of the two bounds for the kernel.                     *)
(* ------------------------------------------------------------------------- *)

let VKS_FUBINI_RECT = prove
 (`!f:real^1->real^1->complex a b c d.
     (\z. f (fstcart z) (sndcart z)) continuous_on
     interval[pastecart a c,pastecart b d]
     ==> (\x. integral (interval[c,d]) (f x)) integrable_on interval[a,b] /\
         integral (interval[a,b]) (\x. integral (interval[c,d]) (f x)) =
         integral (interval[c,d]) (\y. integral (interval[a,b]) (\x. f x y))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [ALL_TAC; MATCH_MP_TAC INTEGRAL_SWAP_CONTINUOUS THEN ASM_REWRITE_TAC[]] THEN
  ONCE_REWRITE_TAC[GSYM INTEGRABLE_RESTRICT_UNIV] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ABSOLUTELY_INTEGRABLE_CONTINUOUS) THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV] THEN
  DISCH_THEN(MP_TAC o MATCH_MP ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE o
    CONJUNCT1 o CONJUNCT2 o MATCH_MP FUBINI_HAS_ABSOLUTE_INTEGRAL) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:real^1` THEN
  REWRITE_TAC[PASTECART_IN_PCROSS; GSYM PCROSS_INTERVAL; FSTCART_PASTECART;
              SNDCART_PASTECART] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[INTEGRAL_0] THEN
  REWRITE_TAC[INTEGRAL_RESTRICT_UNIV; ETA_AX]);;

let VKS_DECAY_MIN = prove
 (`!A N r x. &0 <= A /\ &1 <= N /\ &0 <= r /\ &0 <= x /\
             x * N <= A /\ x * r pow 2 <= A * N
             ==> x * (N + r) pow 2 <= &4 * A * N`,
  REPEAT STRIP_TAC THEN
  DISJ_CASES_TAC(REAL_ARITH `r <= N \/ N <= r`) THENL
   [TRANS_TAC REAL_LE_TRANS `x * (&2 * N) pow 2` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
      SUBGOAL_THEN `(x * N) * (&4 * N) <= A * (&4 * N)` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]];
    TRANS_TAC REAL_LE_TRANS `x * (&2 * r) pow 2` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
      UNDISCH_TAC `x * r pow 2 <= A * N` THEN REAL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Derivatives. A function W of a real variable with the derivative W1 at u  *)
(* gives the function t |-> Cx(W(drop t)) of a vector of dimension one,      *)
(* with the vector derivative Cx W1 at lift u (VKS_CX_DERIV); the power      *)
(* u^z of a positive real number u has the derivative z u^(z - 1) in u       *)
(* (VKS_CPOW_DERIV); and VKS_PROD_DERIV is the product rule for              *)
(* A P - c B Q. A function with a derivative at every point is continuous on *)
(* every set (VKS_DERIV_CONTINUOUS).                                         *)
(* ------------------------------------------------------------------------- *)

let VKS_CX_DERIV = prove
 (`!W W1 u. (W has_real_derivative W1) (atreal u)
            ==> ((\t. Cx(W(drop t))) has_vector_derivative Cx W1)
                (at (lift u))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HAS_REAL_VECTOR_DERIVATIVE_AT] THEN
  REWRITE_TAC[has_vector_derivative] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`lift o W o drop`; `\x:real^1. Cx(drop x)`;
    `\x:real^1. drop x % lift W1`; `\x:real^1. Cx(drop x)`; `lift u`]
   DIFF_CHAIN_AT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN
    REWRITE_TAC[linear; DROP_ADD; DROP_CMUL; CX_ADD; CX_MUL; COMPLEX_CMUL];
    ALL_TAC] THEN
  REWRITE_TAC[o_DEF; LIFT_DROP; DROP_CMUL; CX_MUL; COMPLEX_CMUL]);;

let VKS_CPOW_DERIV = prove
 (`!z t. &0 < drop t
         ==> ((\x. Cx(drop x) cpow z) has_vector_derivative
              z * Cx(drop t) cpow (z - Cx(&1))) (at t)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(INST [`\w:complex. w cpow z`,`f:complex->complex`;
               `z * Cx(drop t) cpow (z - Cx(&1))`,`f':complex`;
               `t:real^1`,`a:real^1`] HAS_VECTOR_DERIVATIVE_REAL_COMPLEX) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_CPOW THEN ASM_REWRITE_TAC[RE_CX]);;

let VKS_PROD_DERIV = prove
 (`!A A' B B' P P' Q Q' c (t:real^1).
     (A has_vector_derivative A') (at t) /\
     (B has_vector_derivative B') (at t) /\
     (P has_vector_derivative P') (at t) /\
     (Q has_vector_derivative Q') (at t)
     ==> ((\x. A x * P x - c * B x * Q x) has_vector_derivative
          ((A t * P' + A' * P t) - c * (B t * Q' + B' * Q t))) (at t)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_SUB THEN
  CONJ_TAC THENL
   [ALL_TAC; MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_COMPLEX_LMUL] THEN
  MATCH_MP_TAC(REWRITE_RULE[]
   (ISPEC `( * ):complex->complex->complex`
     HAS_VECTOR_DERIVATIVE_BILINEAR_AT)) THEN
  ASM_REWRITE_TAC[BILINEAR_COMPLEX_MUL]);;

let VKS_DERIV_CONTINUOUS = prove
 (`!W W1 s. (!u. (W has_real_derivative W1 u) (atreal u))
            ==> W real_continuous_on s`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[REAL_CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN] THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  MATCH_MP_TAC REAL_CONTINUOUS_ATREAL_WITHINREAL THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_IMP_CONTINUOUS_ATREAL THEN
  EXISTS_TAC `(W1:real->real) x` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The weight at the ends of its support. A function that vanishes on one    *)
(* side of a point a and has a derivative at a has the derivative 0 there:   *)
(* the difference quotients on that side are 0 (VKS_DERIV_ZERO_SIDE). So a   *)
(* function W with the derivative W1 on the whole line that vanishes outside *)
(* the open interval from x1 to x2 has W = W1 = 0 at x1 and at x2            *)
(* (VKS_WEIGHT_ENDS): nothing need be asked of the weight at the ends.       *)
(* ------------------------------------------------------------------------- *)

let VKS_DERIV_ZERO_SIDE = prove
 (`!W W' a. (W has_real_derivative W') (atreal a) /\
            ((!u. u <= a ==> W u = &0) \/ (!u. a <= u ==> W u = &0))
            ==> W' = &0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[HAS_REAL_DERIVATIVE_ATREAL; REALLIM_ATREAL] THEN
  ASM_CASES_TAC `W' = &0` THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC `abs W'`) ASSUME_TAC) THEN
  ASM_REWRITE_TAC[GSYM REAL_ABS_NZ] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  FIRST_X_ASSUM DISJ_CASES_TAC THENL
   [DISCH_THEN(MP_TAC o SPEC `a - d / &2`);
    DISCH_THEN(MP_TAC o SPEC `a + d / &2`)] THEN
  ASM_SIMP_TAC[REAL_LE_REFL;
    REAL_ARITH `&0 < d ==> a - d / &2 <= a /\ a <= a + d / &2`] THEN
  REWRITE_TAC[REAL_SUB_REFL; real_div; REAL_MUL_LZERO; REAL_SUB_LZERO;
              REAL_ABS_NEG; REAL_LT_REFL] THEN
  ASM_REAL_ARITH_TAC);;

let VKS_WEIGHT_ENDS = prove
 (`!W W1 x1 x2.
     (!u. (W has_real_derivative W1 u) (atreal u)) /\
     (!u. u <= x1 \/ x2 <= u ==> W u = &0)
     ==> W x1 = &0 /\ W x2 = &0 /\ W1 x1 = &0 /\ W1 x2 = &0`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[REAL_LE_REFL] THEN
  MATCH_MP_TAC VKS_DERIV_ZERO_SIDE THEN EXISTS_TAC `W:real->real` THENL
   [EXISTS_TAC `x1:real`; EXISTS_TAC `x2:real`] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The kernel of a weight W on the interval from x1 to x2, 0 < x1: the       *)
(* integral of W(u) u^(s - 1) over the interval, written                     *)
(*   integral (interval[lift x1,lift x2])                                    *)
(*            (\t. Cx(W(drop t)) * Cx(drop t) cpow (s - Cx(&1))).            *)
(* VKS_PARTS_INTEGRAL: integration by parts twice, as one application of the *)
(* fundamental theorem of calculus to W1(u) u^(s + 1) - (s + 1) W(u) u^s: if *)
(* W' = W1 and W1' = W2 on the interval and W and W1 vanish at its ends, the *)
(* integral of W2(u) u^(s + 1) - (s + 1) s W(u) u^(s - 1) is 0, for every s. *)
(* VKS_CPOW_CONTINUOUS, VKS_KERNEL_CONTINUOUS: for a continuous function g   *)
(* the integrand g(u) u^z is continuous on the interval.                     *)
(* VKS_KERNEL_BOUND: its integral is at most B M (x2 - x1) in absolute value *)
(* when |g| <= B and u^(Re z) <= M on the interval.                          *)
(* VKS_KERNEL_HOLOMORPHIC: the kernel is an entire function of s             *)
(* (HOLOMORPHIC_ON_INTEGRAL_LOCAL: on the disc of radius 1 about z the       *)
(* integrand is at most |W(u)| exp((|Re z| + 2) (|log x1| + |log x2|))).     *)
(* ------------------------------------------------------------------------- *)

let VKS_PARTS_INTEGRAL = prove
 (`!W W1 W2 x1 x2 s.
     &0 < x1 /\ x1 <= x2 /\
     (!u. x1 <= u /\ u <= x2
          ==> (W has_real_derivative W1 u) (atreal u) /\
              (W1 has_real_derivative W2 u) (atreal u)) /\
     W x1 = &0 /\ W x2 = &0 /\ W1 x1 = &0 /\ W1 x2 = &0
     ==> ((\t. Cx(W2(drop t)) * Cx(drop t) cpow (s + Cx(&1)) -
               (s + Cx(&1)) * s * Cx(W(drop t)) *
               Cx(drop t) cpow (s - Cx(&1)))
          has_integral Cx(&0)) (interval[lift x1,lift x2])`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\t:real^1. Cx(W1(drop t)) * Cx(drop t) cpow (s + Cx(&1)) -
                (s + Cx(&1)) * Cx(W(drop t)) * Cx(drop t) cpow s`;
    `\t:real^1. Cx(W2(drop t)) * Cx(drop t) cpow (s + Cx(&1)) -
                (s + Cx(&1)) * s * Cx(W(drop t)) *
                Cx(drop t) cpow (s - Cx(&1))`;
    `lift x1`; `lift x2`] FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
  ASM_REWRITE_TAC[LIFT_DROP; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO;
                  COMPLEX_SUB_REFL] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `t:real^1` THEN REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN
  STRIP_TAC THEN MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_AT_WITHIN THEN
  SUBGOAL_THEN `&0 < drop t` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `((\t. Cx(W1(drop t))) has_vector_derivative Cx(W2(drop t))) (at t) /\
    ((\t. Cx(W(drop t))) has_vector_derivative Cx(W1(drop t))) (at t)`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `drop t`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN (MP_TAC o MATCH_MP VKS_CX_DERIV)) THEN
    REWRITE_TAC[LIFT_DROP] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`s + Cx(&1)`; `t:real^1`] VKS_CPOW_DERIV) THEN
  MP_TAC(SPECL [`s:complex`; `t:real^1`] VKS_CPOW_DERIV) THEN
  ASM_REWRITE_TAC[COMPLEX_RING `(s + Cx(&1)) - Cx(&1) = s`] THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\t:real^1. Cx(W1(drop t))`; `Cx(W2(drop t))`;
    `\t:real^1. Cx(W(drop t))`; `Cx(W1(drop t))`;
    `\x:real^1. Cx(drop x) cpow (s + Cx(&1))`;
    `(s + Cx(&1)) * Cx(drop t) cpow s`;
    `\x:real^1. Cx(drop x) cpow s`; `s * Cx(drop t) cpow (s - Cx(&1))`;
    `s + Cx(&1)`; `t:real^1`] VKS_PROD_DERIV) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  CONV_TAC COMPLEX_RING);;

let VKS_CPOW_CONTINUOUS = prove
 (`!z x1 x2. &0 < x1
             ==> (\t. Cx(drop t) cpow z) continuous_on
                 interval[lift x1,lift x2]`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
  X_GEN_TAC `t:real^1` THEN REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN
  STRIP_TAC THEN MATCH_MP_TAC DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN
  MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_IMP_DIFFERENTIABLE THEN
  EXISTS_TAC `z * Cx(drop t) cpow (z - Cx(&1))` THEN
  MATCH_MP_TAC VKS_CPOW_DERIV THEN ASM_REAL_ARITH_TAC);;

let VKS_KERNEL_CONTINUOUS = prove
 (`!g x1 x2 z.
     &0 < x1 /\ g real_continuous_on real_interval[x1,x2]
     ==> (\t. Cx(g(drop t)) * Cx(drop t) cpow z) continuous_on
         interval[lift x1,lift x2]`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN
  ASM_SIMP_TAC[VKS_CPOW_CONTINUOUS] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [REAL_CONTINUOUS_ON]) THEN
  REWRITE_TAC[IMAGE_LIFT_REAL_INTERVAL] THEN
  DISCH_THEN(MP_TAC o MATCH_MP CONTINUOUS_ON_CX_DROP) THEN
  REWRITE_TAC[o_THM; LIFT_DROP]);;

let VKS_KERNEL_BOUND = prove
 (`!g x1 x2 z B M.
     &0 < x1 /\ x1 <= x2 /\ g real_continuous_on real_interval[x1,x2] /\
     (!u. x1 <= u /\ u <= x2
          ==> abs(g u) <= B /\ exp(Re z * log u) <= M)
     ==> norm(integral (interval[lift x1,lift x2])
                (\t. Cx(g(drop t)) * Cx(drop t) cpow z))
         <= (B * M) * (x2 - x1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `content(interval[lift x1,lift x2]) = x2 - x1`
   (SUBST1_TAC o SYM)
  THENL [ASM_SIMP_TAC[CONTENT_1; LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC HAS_INTEGRAL_BOUND THEN
  EXISTS_TAC `\t:real^1. Cx(g(drop t)) * Cx(drop t) cpow z` THEN
  REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `x1:real`) THEN
    ASM_REWRITE_TAC[REAL_LE_REFL] THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MP_TAC(SPEC `Re z * log x1` REAL_EXP_POS_LT) THEN ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC INTEGRABLE_INTEGRAL THEN
    MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC VKS_KERNEL_CONTINUOUS THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `t:real^1` THEN REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN
    STRIP_TAC THEN REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
    SUBGOAL_THEN `norm(Cx(drop t) cpow z) = exp(Re z * log(drop t))`
    SUBST1_TAC THENL
     [MP_TAC(SPECL [`Cx(drop t)`; `z:complex`] NORM_CPOW_REAL) THEN
      REWRITE_TAC[REAL_CX; RE_CX] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `drop t`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_REWRITE_TAC[REAL_ABS_POS; REAL_EXP_POS_LE]]);;

let VKS_KERNEL_HOLOMORPHIC = prove
 (`!W x1 x2.
     &0 < x1 /\ W real_continuous_on real_interval[x1,x2]
     ==> (\s. integral (interval[lift x1,lift x2])
                (\t. Cx(W(drop t)) * Cx(drop t) cpow (s - Cx(&1))))
         holomorphic_on (:complex)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\s:complex. \t:real^1. Cx(W(drop t)) * Cx(drop t) cpow (s - Cx(&1))`;
    `(:complex)`; `interval[lift x1,lift x2]`]
   HOLOMORPHIC_ON_INTEGRAL_LOCAL) THEN
  REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_CPOW_RIGHT THEN
    SIMP_TAC[HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_ID; HOLOMORPHIC_ON_CONST];
    X_GEN_TAC `z:complex` THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC VKS_KERNEL_CONTINUOUS THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `z:complex` THEN EXISTS_TAC `ball(z:complex,&1)` THEN
    EXISTS_TAC
     `\t:real^1.
         lift(abs(W(drop t)) *
              exp((abs(Re z) + &2) * (abs(log x1) + abs(log x2))))` THEN
    REWRITE_TAC[OPEN_BALL; CENTRE_IN_BALL; REAL_LT_01; LIFT_DROP] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
      SUBGOAL_THEN
       `(\u. abs(W u) *
             exp((abs(Re z) + &2) * (abs(log x1) + abs(log x2))))
        real_continuous_on real_interval[x1,x2]`
      MP_TAC THENL
       [MATCH_MP_TAC REAL_CONTINUOUS_ON_RMUL THEN
        MATCH_MP_TAC REAL_CONTINUOUS_ON_ABS THEN ASM_REWRITE_TAC[ETA_AX];
        REWRITE_TAC[REAL_CONTINUOUS_ON; IMAGE_LIFT_REAL_INTERVAL; o_DEF]];
      MAP_EVERY X_GEN_TAC [`w:complex`; `t:real^1`] THEN
      REWRITE_TAC[IN_BALL; IN_INTERVAL_1; LIFT_DROP] THEN STRIP_TAC THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      SUBGOAL_THEN `&0 < drop t` ASSUME_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[NORM_CPOW_REAL; REAL_CX; RE_CX; REAL_EXP_MONO_LE] THEN
      MATCH_MP_TAC(REAL_ARITH `abs(a * b) <= c ==> a * b <= c`) THEN
      REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
      REWRITE_TAC[REAL_ABS_POS] THEN CONJ_TAC THENL
       [MP_TAC(SPEC `z - w:complex` COMPLEX_NORM_GE_RE_IM) THEN
        UNDISCH_TAC `dist(z:complex,w) < &1` THEN
        REWRITE_TAC[dist; RE_SUB; RE_CX] THEN REAL_ARITH_TAC;
        MP_TAC(SPECL [`x1:real`; `drop t`] LOG_MONO_LE_IMP) THEN
        MP_TAC(SPECL [`drop t`; `x2:real`] LOG_MONO_LE_IMP) THEN
        ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]]]);;

(* ------------------------------------------------------------------------- *)
(* The kernel after two integrations by parts, its two bounds and its value  *)
(* at 1, for a weight W with W' = W1 and W1' = W2 on the whole line, W2      *)
(* continuous on the interval and W = 0 outside the open interval.           *)
(* VKS_KERNEL_PARTS: the kernel is the integral of W2(u) u^(s + 1) divided   *)
(* by s (s + 1), for s other than 0 and -1 (VKS_PARTS_INTEGRAL and           *)
(* VKS_WEIGHT_ENDS).                                                         *)
(* VKS_KERNEL_BOUND1: it is at most B (x2 - x1) x1^(Re s - 1) for Re s <= 1  *)
(* when |W| <= B, as u^(Re s - 1) falls.                                     *)
(* VKS_KERNEL_BOUND2: it is at most B (x2 - x1) x2^(Re s + 1) / |s|^2 for    *)
(* Re s > 0 when |W2| <= B, as u^(Re s + 1) grows and |s + 1| >= |s|.        *)
(* VKS_HAS_INTEGRAL_CX turns an integral of a real function into the         *)
(* integral of the complex-valued function t |-> Cx(g(drop t)), and          *)
(* VKS_KERNEL_AT_1: the value of the kernel at 1 is the integral of W.       *)
(* ------------------------------------------------------------------------- *)

let VKS_KERNEL_PARTS = prove
 (`!W W1 W2 x1 x2 s.
     &0 < x1 /\ x1 <= x2 /\
     (!u. (W has_real_derivative W1 u) (atreal u)) /\
     (!u. (W1 has_real_derivative W2 u) (atreal u)) /\
     W2 real_continuous_on real_interval[x1,x2] /\
     (!u. u <= x1 \/ x2 <= u ==> W u = &0) /\
     ~(s = Cx(&0)) /\ ~(s + Cx(&1) = Cx(&0))
     ==> integral (interval[lift x1,lift x2])
           (\t. Cx(W(drop t)) * Cx(drop t) cpow (s - Cx(&1))) =
         integral (interval[lift x1,lift x2])
           (\t. Cx(W2(drop t)) * Cx(drop t) cpow (s + Cx(&1))) /
         (s * (s + Cx(&1)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `W real_continuous_on real_interval[x1,x2]` ASSUME_TAC THENL
   [MATCH_MP_TAC VKS_DERIV_CONTINUOUS THEN EXISTS_TAC `W1:real->real` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`W:real->real`; `x1:real`; `x2:real`; `s - Cx(&1)`]
    VKS_KERNEL_CONTINUOUS) THEN
  MP_TAC(ISPECL [`W2:real->real`; `x1:real`; `x2:real`; `s + Cx(&1)`]
    VKS_KERNEL_CONTINUOUS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP INTEGRABLE_CONTINUOUS) THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP INTEGRABLE_CONTINUOUS) THEN
  MP_TAC(SPECL [`W:real->real`; `W1:real->real`; `W2:real->real`;
                `x1:real`; `x2:real`; `s:complex`] VKS_PARTS_INTEGRAL) THEN
  MP_TAC(SPECL [`W:real->real`; `W1:real->real`; `x1:real`; `x2:real`]
    VKS_WEIGHT_ENDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP INTEGRAL_UNIQUE) THEN
  ASM_SIMP_TAC[INTEGRAL_SUB; INTEGRAL_COMPLEX_LMUL;
               INTEGRABLE_COMPLEX_LMUL] THEN
  UNDISCH_TAC `~(s = Cx(&0))` THEN UNDISCH_TAC `~(s + Cx(&1) = Cx(&0))` THEN
  CONV_TAC COMPLEX_FIELD);;

let VKS_KERNEL_BOUND1 = prove
 (`!W x1 x2 B s.
     &0 < x1 /\ x1 <= x2 /\ W real_continuous_on real_interval[x1,x2] /\
     (!u. x1 <= u /\ u <= x2 ==> abs(W u) <= B) /\ Re s <= &1
     ==> norm(integral (interval[lift x1,lift x2])
                (\t. Cx(W(drop t)) * Cx(drop t) cpow (s - Cx(&1))))
         <= B * (x2 - x1) * x1 rpow (Re s - &1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`W:real->real`; `x1:real`; `x2:real`; `s - Cx(&1)`;
                 `B:real`; `x1 rpow (Re s - &1)`] VKS_KERNEL_BOUND) THEN
  ANTS_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `u:real` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN
  ASM_REWRITE_TAC[rpow; RE_SUB; RE_CX; REAL_EXP_MONO_LE] THEN
  MATCH_MP_TAC(REAL_ARITH
   `(&1 - a) * x <= (&1 - a) * u ==> (a - &1) * u <= (a - &1) * x`) THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REWRITE_TAC[]);;

let VKS_KERNEL_BOUND2 = prove
 (`!W W1 W2 x1 x2 B s.
     &0 < x1 /\ x1 <= x2 /\
     (!u. (W has_real_derivative W1 u) (atreal u)) /\
     (!u. (W1 has_real_derivative W2 u) (atreal u)) /\
     W2 real_continuous_on real_interval[x1,x2] /\
     (!u. u <= x1 \/ x2 <= u ==> W u = &0) /\
     (!u. x1 <= u /\ u <= x2 ==> abs(W2 u) <= B) /\ &0 < Re s
     ==> norm(integral (interval[lift x1,lift x2])
                (\t. Cx(W(drop t)) * Cx(drop t) cpow (s - Cx(&1))))
         <= B * (x2 - x1) * x2 rpow (Re s + &1) / norm s pow 2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 < norm(s:complex) /\ norm(s:complex) <= norm(s + Cx(&1))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[COMPLEX_NORM_NZ] THEN DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN
      REWRITE_TAC[RE_CX] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `2` THEN
      REWRITE_TAC[COMPLEX_SQNORM; ARITH; NORM_POS_LE; RE_ADD; IM_ADD; RE_CX;
                  IM_CX; REAL_ADD_RID] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`W:real->real`; `W1:real->real`; `W2:real->real`;
                `x1:real`; `x2:real`; `s:complex`] VKS_KERNEL_PARTS) THEN
  ASM_REWRITE_TAC[GSYM COMPLEX_NORM_NZ] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`W2:real->real`; `x1:real`; `x2:real`; `s + Cx(&1)`;
                 `B:real`; `x2 rpow (Re s + &1)`] VKS_KERNEL_BOUND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `u:real` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `&0 < x2 /\ &0 < u` STRIP_ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[rpow; RE_ADD; RE_CX; REAL_EXP_MONO_LE] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_MUL; real_div] THEN
  ONCE_REWRITE_TAC[REAL_ARITH
   `B * (x2 - x1) * M * i = ((B * M) * (x2 - x1)) * i`] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN
  ASM_REWRITE_TAC[NORM_POS_LE; REAL_LE_INV_EQ] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[NORM_POS_LE];
    MATCH_MP_TAC REAL_LE_INV2 THEN ASM_SIMP_TAC[REAL_POW_LT] THEN
    REWRITE_TAC[REAL_POW_2] THEN
    ASM_SIMP_TAC[REAL_LE_LMUL; REAL_LT_IMP_LE]]);;

let VKS_HAS_INTEGRAL_CX = prove
 (`!g i a b.
     (g has_real_integral i) (real_interval[a,b])
     ==> ((\t. Cx(g(drop t))) has_integral Cx i) (interval[lift a,lift b])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HAS_REAL_INTEGRAL] THEN
  DISCH_THEN(MP_TAC o ISPEC `\x:real^1. Cx(drop x)` o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] HAS_INTEGRAL_LINEAR)) THEN
  REWRITE_TAC[o_DEF; LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[linear; DROP_ADD; DROP_CMUL; CX_ADD; CX_MUL; COMPLEX_CMUL]);;

let VKS_KERNEL_AT_1 = prove
 (`!W x1 x2.
     &0 < x1 /\ x1 <= x2 /\ W real_continuous_on real_interval[x1,x2]
     ==> integral (interval[lift x1,lift x2])
           (\t. Cx(W(drop t)) * Cx(drop t) cpow (Cx(&1) - Cx(&1))) =
         Cx(real_integral (real_interval[x1,x2]) W)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRAL_UNIQUE THEN
  MATCH_MP_TAC HAS_INTEGRAL_EQ THEN
  EXISTS_TAC `\t:real^1. Cx(W(drop t))` THEN CONJ_TAC THENL
   [X_GEN_TAC `t:real^1` THEN REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `~(drop t = &0)` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[COMPLEX_SUB_REFL; cpow; CX_INJ; COMPLEX_MUL_LZERO;
                    CEXP_0; COMPLEX_MUL_RID];
    MATCH_MP_TAC VKS_HAS_INTEGRAL_CX THEN
    MATCH_MP_TAC REAL_INTEGRABLE_INTEGRAL THEN
    MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The weight as an integral of Cesaro weights (VKS_WEIGHT_TAYLOR): for      *)
(* every real c, W(c) is the integral of W2(y) max(y - c, 0) over the        *)
(* interval. The function W1(y) max(y - c, 0) - W(max(y,c)) is continuous,   *)
(* and off the point c it has the derivative W2(y) max(y - c, 0): below c it *)
(* is the constant -W(c), above c it is W1(y) (y - c) - W(y). Its values at  *)
(* the ends are 0 and -W(max(x1,c)) = -W(c), by VKS_WEIGHT_ENDS.             *)
(* ------------------------------------------------------------------------- *)

let VKS_WEIGHT_TAYLOR = prove
 (`!W W1 W2 x1 x2 c.
     &0 < x1 /\ x1 <= x2 /\
     (!u. (W has_real_derivative W1 u) (atreal u)) /\
     (!u. (W1 has_real_derivative W2 u) (atreal u)) /\
     W2 real_continuous_on real_interval[x1,x2] /\
     (!u. u <= x1 \/ x2 <= u ==> W u = &0)
     ==> ((\y. W2 y * max (y - c) (&0)) has_real_integral W c)
         (real_interval[x1,x2])`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`W:real->real`; `W1:real->real`; `x1:real`; `x2:real`]
    VKS_WEIGHT_ENDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\y. (W1:real->real) y * max (y - c) (&0) - W(max y c)`;
    `\y. (W2:real->real) y * max (y - c) (&0)`;
    `{c:real}`; `x1:real`; `x2:real`]
   REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS_INTERIOR_STRONG) THEN
  ASM_REWRITE_TAC[COUNTABLE_SING] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_CONTINUOUS_ON_SUB THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN CONJ_TAC THENL
         [REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC VKS_DERIV_CONTINUOUS THEN
          EXISTS_TAC `W2:real->real` THEN ASM_REWRITE_TAC[];
          MATCH_MP_TAC REAL_CONTINUOUS_ON_MAX THEN
          SIMP_TAC[REAL_CONTINUOUS_ON_SUB; REAL_CONTINUOUS_ON_ID;
                   REAL_CONTINUOUS_ON_CONST]];
        SUBGOAL_THEN `(\y. (W:real->real)(max y c)) = W o (\y. max y c)`
        SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
        MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_CONTINUOUS_ON_MAX THEN
          REWRITE_TAC[REAL_CONTINUOUS_ON_ID; REAL_CONTINUOUS_ON_CONST];
          MATCH_MP_TAC VKS_DERIV_CONTINUOUS THEN
          EXISTS_TAC `W1:real->real` THEN ASM_REWRITE_TAC[]]];
      X_GEN_TAC `y:real` THEN
      REWRITE_TAC[IN_DIFF; IN_SING; IN_REAL_INTERVAL] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(DISJ_CASES_TAC o MATCH_MP (REAL_ARITH
       `~(y = c) ==> y < c \/ c < y`))
      THENL
       [MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
        MAP_EVERY EXISTS_TAC [`\y:real. --((W:real->real) c)`; `c - y`] THEN
        REPEAT CONJ_TAC THENL
         [ASM_REAL_ARITH_TAC;
          X_GEN_TAC `z:real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
          SUBGOAL_THEN `max (z - c) (&0) = &0 /\ max z c = c`
           (fun th -> REWRITE_TAC[th])
          THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
          SUBGOAL_THEN `max (y - c) (&0) = &0` SUBST1_TAC THENL
           [ASM_REAL_ARITH_TAC;
            REWRITE_TAC[REAL_MUL_RZERO; HAS_REAL_DERIVATIVE_CONST]]];
        MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
        MAP_EVERY EXISTS_TAC
         [`\y. (W1:real->real) y * (y - c) - W y`; `y - c`] THEN
        REPEAT CONJ_TAC THENL
         [ASM_REAL_ARITH_TAC;
          X_GEN_TAC `z:real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
          SUBGOAL_THEN `max (z - c) (&0) = z - c /\ max z c = z`
           (fun th -> REWRITE_TAC[th]) THEN
          ASM_REAL_ARITH_TAC;
          SUBGOAL_THEN
           `W2 y * max (y - c) (&0) =
            (W1 y * (&1 - &0) + W2 y * (y - c)) - W1 y`
          SUBST1_TAC THENL
           [SUBGOAL_THEN `max (y - c) (&0) = y - c` SUBST1_TAC THENL
             [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
            ALL_TAC] THEN
          MATCH_MP_TAC HAS_REAL_DERIVATIVE_SUB THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC HAS_REAL_DERIVATIVE_MUL_ATREAL THEN
          ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_SUB THEN
          REWRITE_TAC[HAS_REAL_DERIVATIVE_ID; HAS_REAL_DERIVATIVE_CONST]]]];
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `(W:real->real)(max x1 c) = W c /\ W(max x2 c) = &0`
     (fun th -> ASM_REWRITE_TAC[th] THEN REAL_ARITH_TAC) THEN
    CONJ_TAC THENL
     [ASM_CASES_TAC `c <= x1` THENL
       [ASM_SIMP_TAC[REAL_LE_REFL; REAL_ARITH `c <= x1 ==> max x1 c = x1`];
        ASM_SIMP_TAC[REAL_ARITH `~(c <= x1) ==> max x1 c = c`]];
      FIRST_X_ASSUM MATCH_MP_TAC THEN REAL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The exchange of two integrals. For a function g that is continuous on the *)
(* interval from x1 to x2, 0 < x1, and a function D that is continuous on a  *)
(* segment from p to q of the complex plane,                                 *)
(*   the integral over the interval of g(y) times the integral over the      *)
(*   segment of D(s) y^s                                                     *)
(* is the integral over the segment of D(s) times the integral over the      *)
(* interval of g(y) y^s (VKS_KERNEL_EXCHANGE, by VKS_FUBINI_RECT): the       *)
(* integrand g(y) D(s) y^s is continuous on the rectangle of the pairs (y,x) *)
(* with s = linepath(p,q) x. On the left y^s is written                      *)
(* cexp(s * Cx(log y)), as Perron's formula writes it, on the right          *)
(* Cx y cpow s, as the kernel has it. VKS_CONTINUOUS_FST and                 *)
(* VKS_CONTINUOUS_SND: a continuous function of y, and a continuous function *)
(* of s, are continuous on the rectangle.                                    *)
(* ------------------------------------------------------------------------- *)

let VKS_CONTINUOUS_FST = prove
 (`!g x1 x2 (c:real^1) d.
     g real_continuous_on real_interval[x1,x2]
     ==> (\z. Cx(g(drop(fstcart z)))) continuous_on
         interval[pastecart (lift x1) c,pastecart (lift x2) d]`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\z:real^(1,1)finite_sum. Cx(g(drop(fstcart z)))) =
    (\t. Cx(g(drop t))) o fstcart`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
  SIMP_TAC[LINEAR_CONTINUOUS_ON; LINEAR_FSTCART] THEN
  MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
  EXISTS_TAC `interval[lift x1,lift x2]` THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [REAL_CONTINUOUS_ON]) THEN
    REWRITE_TAC[IMAGE_LIFT_REAL_INTERVAL] THEN
    DISCH_THEN(MP_TAC o MATCH_MP CONTINUOUS_ON_CX_DROP) THEN
    REWRITE_TAC[o_THM; LIFT_DROP];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_PASTECART;
                GSYM PCROSS_INTERVAL; PASTECART_IN_PCROSS;
                FSTCART_PASTECART] THEN
    SIMP_TAC[]]);;

let VKS_CONTINUOUS_SND = prove
 (`!D:complex->complex p q (a:real^1) b.
     D continuous_on segment[p,q]
     ==> (\z. D(linepath(p,q) (sndcart z))) continuous_on
         interval[pastecart a (vec 0),pastecart b (vec 1)]`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\z:real^(1,1)finite_sum.
        (D:complex->complex)(linepath(p,q) (sndcart z))) =
    D o linepath(p,q) o sndcart`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
    SIMP_TAC[LINEAR_CONTINUOUS_ON; LINEAR_SNDCART; CONTINUOUS_ON_LINEPATH];
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `segment[p:complex,q]` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM PATH_IMAGE_LINEPATH; path_image; IMAGE_o] THEN
    MATCH_MP_TAC IMAGE_SUBSET THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_PASTECART;
                GSYM PCROSS_INTERVAL; PASTECART_IN_PCROSS;
                SNDCART_PASTECART] THEN
    SIMP_TAC[]]);;

let VKS_KERNEL_EXCHANGE = prove
 (`!D g x1 x2 p q.
     &0 < x1 /\ g real_continuous_on real_interval[x1,x2] /\
     D continuous_on segment[p,q]
     ==> ((\t. Cx(g(drop t)) *
               path_integral (linepath(p,q))
                 (\s. D s * cexp(s * Cx(log(drop t)))))
          has_integral
          path_integral (linepath(p,q))
            (\s. D s * integral (interval[lift x1,lift x2])
                         (\t. Cx(g(drop t)) * Cx(drop t) cpow s)))
         (interval[lift x1,lift x2])`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!y. (\s. D s * cexp(s * Cx(log y))) path_integrable_on linepath(p,q)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC PATH_INTEGRABLE_CONTINUOUS_LINEPATH THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN ASM_REWRITE_TAC[ETA_AX] THEN
    SUBGOAL_THEN
     `(\s. cexp(s * Cx(log y))) = cexp o (\s. s * Cx(log y))`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
    REWRITE_TAC[CONTINUOUS_ON_CEXP] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN
    REWRITE_TAC[CONTINUOUS_ON_ID; CONTINUOUS_ON_CONST];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\(t:real^1) (x:real^1).
        (Cx(g(drop t)) *
         D(linepath(p,q) x) * cexp(linepath(p,q) x * Cx(log(drop t)))) *
        (q - p)`;
    `lift x1`; `lift x2`; `vec 0:real^1`; `vec 1:real^1`]
   VKS_FUBINI_RECT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN
    REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN
    ASM_SIMP_TAC[VKS_CONTINUOUS_FST] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN
    ASM_SIMP_TAC[VKS_CONTINUOUS_SND] THEN
    SUBGOAL_THEN
     `(\z:real^(1,1)finite_sum.
         cexp(linepath(p,q) (sndcart z) * Cx(log(drop(fstcart z))))) =
      cexp o (\z. linepath(p,q) (sndcart z) * Cx(log(drop(fstcart z))))`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
    REWRITE_TAC[CONTINUOUS_ON_CEXP] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`\s:complex. s`; `p:complex`; `q:complex`;
                     `lift x1`; `lift x2`] VKS_CONTINUOUS_SND) THEN
      REWRITE_TAC[CONTINUOUS_ON_ID];
      MATCH_MP_TAC VKS_CONTINUOUS_FST THEN
      MATCH_MP_TAC REAL_CONTINUOUS_ON_LOG THEN
      REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o MATCH_MP INTEGRABLE_INTEGRAL) SUBST1_TAC) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `t:real^1` THEN
    ASM_SIMP_TAC[GSYM PATH_INTEGRAL_COMPLEX_LMUL] THEN
    REWRITE_TAC[PATH_INTEGRAL_INTEGRAL; VECTOR_DERIVATIVE_LINEPATH_AT];
    REWRITE_TAC[PATH_INTEGRAL_INTEGRAL; VECTOR_DERIVATIVE_LINEPATH_AT] THEN
    AP_TERM_TAC THEN ABS_TAC THEN
    GEN_REWRITE_TAC RAND_CONV
     [COMPLEX_RING `(d * i) * r = (d * r) * i:complex`] THEN
    ASM_SIMP_TAC[GSYM INTEGRAL_COMPLEX_LMUL; INTEGRABLE_CONTINUOUS;
                 VKS_KERNEL_CONTINUOUS] THEN
    MATCH_MP_TAC INTEGRAL_EQ THEN X_GEN_TAC `t:real^1` THEN
    REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < drop t` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[cpow; CX_INJ; REAL_LT_IMP_NZ; GSYM CX_LOG] THEN
    CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* The sum against the integral (VKS_WEIGHT_SUM). For a sequence a the       *)
(* integral over the interval of W2(y) y times the Cesaro sum of a at y,     *)
(* the sum of the a(n) (1 - n/y) over the n <= y, is the sum of the          *)
(* a(n) W(n) over the n <= x2: y times the Cesaro sum is the sum of the      *)
(* a(n) max(y - n, 0) over the n <= x2 (VK_VSUM_SCALE of                     *)
(* Extras/von_koch_contour.ml), a finite sum, and VKS_WEIGHT_TAYLOR          *)
(* integrates each term.                                                     *)
(* ------------------------------------------------------------------------- *)

let VKS_WEIGHT_SUM = prove
 (`!a:num->complex W W1 W2 x1 x2.
     &0 < x1 /\ x1 <= x2 /\
     (!u. (W has_real_derivative W1 u) (atreal u)) /\
     (!u. (W1 has_real_derivative W2 u) (atreal u)) /\
     W2 real_continuous_on real_interval[x1,x2] /\
     (!u. u <= x1 \/ x2 <= u ==> W u = &0)
     ==> ((\t. Cx(W2(drop t)) * Cx(drop t) *
               vsum {n | 1 <= n /\ &n <= drop t}
                    (\n. a n * Cx(&1 - &n / drop t)))
          has_integral
          vsum {n | 1 <= n /\ &n <= x2} (\n. a n * Cx(W(&n))))
         (interval[lift x1,lift x2])`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_INTEGRAL_EQ THEN
  EXISTS_TAC
   `\t:real^1. vsum {n | 1 <= n /\ &n <= x2}
                    (\n. a n * Cx(W2(drop t) * max (drop t - &n) (&0)))` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `t:real^1` THEN REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `&0 < drop t` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[VK_VSUM_SCALE] THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUM_RANGE_LE] THEN
    TRANS_TAC EQ_TRANS
     `vsum {n | 1 <= n /\ &n <= drop t}
           (\n. (a:num->complex) n *
                Cx(W2(drop t) * max (drop t - &n) (&0)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_SUPERSET THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN CONJ_TAC THEN
      X_GEN_TAC `n:num` THEN STRIP_TAC THENL
       [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
        SUBGOAL_THEN `max (drop t - &n) (&0) = &0` SUBST1_TAC THENL
         [UNDISCH_TAC `~(1 <= n /\ &n <= drop t)` THEN
          ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
          REWRITE_TAC[REAL_MUL_RZERO; COMPLEX_MUL_RZERO; COMPLEX_VEC_0]]];
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `n:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      SUBGOAL_THEN `max (drop t - &n) (&0) = drop t - &n` SUBST1_TAC THENL
       [ASM_REAL_ARITH_TAC; REWRITE_TAC[CX_MUL] THEN CONV_TAC COMPLEX_RING]];
    MATCH_MP_TAC HAS_INTEGRAL_VSUM THEN
    REWRITE_TAC[FINITE_NUM_RANGE_LE] THEN X_GEN_TAC `n:num` THEN
    DISCH_TAC THEN MATCH_MP_TAC HAS_INTEGRAL_COMPLEX_LMUL THEN
    MP_TAC(ISPECL [`\y. (W2:real->real) y * max (y - &n) (&0)`;
                   `(W:real->real)(&n)`; `x1:real`; `x2:real`]
      VKS_HAS_INTEGRAL_CX) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC VKS_WEIGHT_TAYLOR THEN EXISTS_TAC `W1:real->real` THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Perron's formula for the kernel of a weight (VKS_RIGHT_EDGE), for a       *)
(* sequence a with |a(n)| <= c Lambda(n) whose Dirichlet series is           *)
(* N(s) = e/(s - 1) - f'/f(s) in Re s > 1. For every y > 0 the integral of   *)
(* N(s) y^s / (s (s + 1)) from 2 - i Th to 2 + i Th is 2 pi i times the      *)
(* Cesaro sum of a at y, up to 384 c y^2 / Th (VK_CESARO_RIGHT_EDGE of       *)
(* Extras/von_koch_cesaro.ml). Multiplied by W2(y) y and integrated over the *)
(* interval, the left side becomes the integral of N times the kernel        *)
(* (VKS_KERNEL_EXCHANGE with D(s) = N(s) / (s (s + 1)), which is continuous  *)
(* on the line as the Dirichlet series is holomorphic in Re s > 1, and       *)
(* VKS_KERNEL_PARTS), and the right side becomes 2 pi i times the sum of the *)
(* a(n) W(n) (VKS_WEIGHT_SUM). The error is at most the integral of          *)
(* |W2(y)| y 384 c y^2 / Th, which is at most                                *)
(* 384 c B (x2 - x1) x2^3 / Th when |W2| <= B.                               *)
(* ------------------------------------------------------------------------- *)

let VKS_RIGHT_EDGE = prove
 (`!f a e c W W1 W2 x1 x2 B.
     &0 <= c /\ (!n. 1 <= n ==> norm(a n) <= c * mangoldt n) /\
     (!s. &1 < Re s
          ==> Cx e / (s - Cx(&1)) - complex_derivative f s / f s =
              dseries a s) /\
     &0 < x1 /\ x1 <= x2 /\
     (!u. (W has_real_derivative W1 u) (atreal u)) /\
     (!u. (W1 has_real_derivative W2 u) (atreal u)) /\
     W2 real_continuous_on real_interval[x1,x2] /\
     (!u. u <= x1 \/ x2 <= u ==> W u = &0) /\
     (!u. x1 <= u /\ u <= x2 ==> abs(W2 u) <= B)
     ==> !Th. &6 <= Th
              ==> norm(path_integral
                         (linepath(Cx(&2) + ii * Cx(--Th),
                                   Cx(&2) + ii * Cx Th))
                         (\s. (Cx e / (s - Cx(&1)) -
                               complex_derivative f s / f s) *
                              integral (interval[lift x1,lift x2])
                                (\t. Cx(W(drop t)) *
                                     Cx(drop t) cpow (s - Cx(&1)))) -
                       Cx(&2) * Cx pi * ii *
                       vsum {n | 1 <= n /\ &n <= x2} (\n. a n * Cx(W(&n))))
                  <= (&384 * c * B * (x2 - x1) * x2 pow 3) / Th`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= B /\ &0 < x2 /\ &0 < Th` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `x1:real`) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:complex->complex`; `a:num->complex`; `e:real`; `c:real`]
    VK_CESARO_RIGHT_EDGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o GEN `y:real` o SPECL [`y:real`; `Th:real`]) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `p = Cx(&2) + ii * Cx(--Th)` THEN
  ABBREV_TAC `q = Cx(&2) + ii * Cx Th` THEN DISCH_TAC THEN
  SUBGOAL_THEN `!s. s IN segment[p,q] ==> Re s = &2` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["p"; "q"] THEN
    REWRITE_TAC[CX_NEG; COMPLEX_MUL_RNEG; GSYM complex_sub;
                SEGMENT_VERTICAL_LINE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\s. (Cx e / (s - Cx(&1)) - complex_derivative f s / f s) /
         (s * (s + Cx(&1)))) continuous_on segment[p,q]`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_EQ THEN
    EXISTS_TAC `\s. dseries a s / (s * (s + Cx(&1)))` THEN CONJ_TAC THENL
     [X_GEN_TAC `s:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `{s | Re s > &1}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_IMP_CONTINUOUS_ON THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN REPEAT CONJ_TAC THENL
       [REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC HOLOMORPHIC_DSERIES_ABS THEN
        MAP_EVERY EXISTS_TAC [`c:real`; `1`] THEN
        X_GEN_TAC `n:num` THEN DISCH_TAC THEN
        TRANS_TAC REAL_LE_TRANS `c * mangoldt n` THEN ASM_SIMP_TAC[] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(SPEC `n:num` VK_MANGOLDT_BOUND) THEN
        ASM_REWRITE_TAC[COMPLEX_NORM_CX] THEN REAL_ARITH_TAC;
        SIMP_TAC[HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_ADD; HOLOMORPHIC_ON_ID;
                 HOLOMORPHIC_ON_CONST];
        REWRITE_TAC[IN_ELIM_THM; real_gt; COMPLEX_ENTIRE] THEN
        X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
        DISCH_THEN(DISJ_CASES_THEN (MP_TAC o AP_TERM `Re`)) THEN
        REWRITE_TAC[RE_ADD; RE_CX] THEN ASM_REAL_ARITH_TAC];
      REWRITE_TAC[SUBSET; IN_ELIM_THM; real_gt] THEN ASM_SIMP_TAC[] THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:num->complex`; `W:real->real`; `W1:real->real`;
                 `W2:real->real`; `x1:real`; `x2:real`] VKS_WEIGHT_SUM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `Cx(&2) * Cx pi * ii` o
    MATCH_MP HAS_INTEGRAL_COMPLEX_LMUL) THEN
  REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
  MP_TAC(ISPECL
   [`\s. (Cx e / (s - Cx(&1)) - complex_derivative f s / f s) /
         (s * (s + Cx(&1)))`;
    `\u. (W2:real->real) u * u`; `x1:real`; `x2:real`; `p:complex`;
    `q:complex`] VKS_KERNEL_EXCHANGE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN
    ASM_REWRITE_TAC[ETA_AX; REAL_CONTINUOUS_ON_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. (\s. (Cx e / (s - Cx(&1)) - complex_derivative f s / f s) /
             (s * (s + Cx(&1))) * cexp(s * Cx(log y))) =
        (\s. (Cx e / (s - Cx(&1)) - complex_derivative f s / f s) *
             cexp(s * Cx(log y)) / (s * (s + Cx(&1))))`
   (fun th -> REWRITE_TAC[th])
  THENL [REWRITE_TAC[FUN_EQ_THM; complex_div; COMPLEX_MUL_AC]; ALL_TAC] THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP HAS_INTEGRAL_SUB) THEN
  DISCH_THEN(MP_TAC o
    SPEC `(B * x2) * (&384 * c * x2 pow 2 / Th)` o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] (ONCE_REWRITE_RULE
     [TAUT `a /\ b /\ c <=> b /\ a /\ c`] HAS_INTEGRAL_BOUND))) THEN
  ASM_SIMP_TAC[CONTENT_1; LIFT_DROP] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_POW_2];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `t:real^1` THEN REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `&0 < drop t` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[CX_MUL; COMPLEX_RING
     `(w * y) * g - c2 * cp * i * w * y * p =
      (w * y) * (g - c2 * cp * i * p:complex)`] THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS];
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_ABS_POS] THEN
      ASM_REAL_ARITH_TAC;
      FIRST_X_ASSUM(MP_TAC o SPEC `drop t` o check (is_forall o concl)) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `a = a' /\ b = b' ==> a <= b ==> a' <= b'`) THEN
  CONJ_TAC THENL
   [ALL_TAC; REWRITE_TAC[real_div] THEN REAL_ARITH_TAC] THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC PATH_INTEGRAL_EQ THEN REWRITE_TAC[PATH_IMAGE_LINEPATH] THEN
  X_GEN_TAC `s:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(s = Cx(&0)) /\ ~(s + Cx(&1) = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN
    ASM_SIMP_TAC[RE_ADD; RE_CX] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`W:real->real`; `W1:real->real`; `W2:real->real`;
                `x1:real`; `x2:real`; `s:complex`] VKS_KERNEL_PARTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `integral (interval[lift x1,lift x2])
      (\t. Cx(W2(drop t) * drop t) * Cx(drop t) cpow s) =
    integral (interval[lift x1,lift x2])
      (\t. Cx(W2(drop t)) * Cx(drop t) cpow (s + Cx(&1)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC INTEGRAL_EQ THEN X_GEN_TAC `t:real^1` THEN
    REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(drop t = &0)` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[CX_MUL; CPOW_ADD; CPOW_N; CX_INJ; COMPLEX_POW_1] THEN
    CONV_TAC COMPLEX_RING;
    REWRITE_TAC[complex_div; COMPLEX_MUL_AC]]);;

(* ------------------------------------------------------------------------- *)
(* The kernel of a weight on the interval from x1 to x2, 1 <= x1, in the     *)
(* strip and on the two lines.                                               *)
(* VKS_KERNEL_STRIP: for 0 < Re s <= 2 it is at most                         *)
(* B (x2 - x1) x2^3 / |s|^2 when |W2| <= B (VKS_KERNEL_BOUND2, and           *)
(* x2^(Re s + 1) <= x2^3).                                                   *)
(* VKS_KERNEL_LINES: let |W| <= B0, |W2| <= B2 and                           *)
(*   B0 (x2 - x1) N <= A sqrt x1,    B2 (x2 - x1) x2 sqrt x2 <= A N          *)
(* with N >= 1. Then on the lines Re s = 9/20 and Re s = 1/2 the kernel is   *)
(* at most 4 A N / (N + |s|)^2: there x1^(Re s - 1) <= 1 / sqrt x1 and       *)
(* x2^(Re s + 1) <= x2 sqrt x2, so that the kernel X has X N <= A            *)
(* (VKS_KERNEL_BOUND1) and X |s|^2 <= A N (VKS_KERNEL_BOUND2), and           *)
(* VKS_DECAY_MIN makes one bound of the two.                                 *)
(* ------------------------------------------------------------------------- *)

let VKS_KERNEL_STRIP = prove
 (`!W W1 W2 x1 x2 B s.
     &1 <= x1 /\ x1 <= x2 /\
     (!u. (W has_real_derivative W1 u) (atreal u)) /\
     (!u. (W1 has_real_derivative W2 u) (atreal u)) /\
     W2 real_continuous_on real_interval[x1,x2] /\
     (!u. u <= x1 \/ x2 <= u ==> W u = &0) /\
     (!u. x1 <= u /\ u <= x2 ==> abs(W2 u) <= B) /\
     &0 < Re s /\ Re s <= &2
     ==> norm(integral (interval[lift x1,lift x2])
                (\t. Cx(W(drop t)) * Cx(drop t) cpow (s - Cx(&1))))
         <= (B * (x2 - x1) * x2 pow 3) / norm s pow 2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`W:real->real`; `W1:real->real`; `W2:real->real`;
                `x1:real`; `x2:real`; `B:real`; `s:complex`]
    VKS_KERNEL_BOUND2) THEN
  ASM_SIMP_TAC[REAL_ARITH `&1 <= x1 ==> &0 < x1`] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  REWRITE_TAC[real_div; REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  REWRITE_TAC[REAL_LE_INV_EQ; REAL_LE_POW_2; GSYM REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `x1:real`) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM RPOW_POW] THEN MATCH_MP_TAC RPOW_MONO_LE THEN
  ASM_REAL_ARITH_TAC);;

let VKS_KERNEL_LINES = prove
 (`!W W1 W2 x1 x2 B0 B2 A N s.
     &1 <= x1 /\ x1 <= x2 /\
     (!u. (W has_real_derivative W1 u) (atreal u)) /\
     (!u. (W1 has_real_derivative W2 u) (atreal u)) /\
     W2 real_continuous_on real_interval[x1,x2] /\
     (!u. u <= x1 \/ x2 <= u ==> W u = &0) /\
     (!u. x1 <= u /\ u <= x2 ==> abs(W u) <= B0) /\
     (!u. x1 <= u /\ u <= x2 ==> abs(W2 u) <= B2) /\
     &0 <= A /\ &1 <= N /\
     B0 * (x2 - x1) * N <= A * sqrt x1 /\
     B2 * (x2 - x1) * x2 * sqrt x2 <= A * N /\
     (Re s = &9 / &20 \/ Re s = &1 / &2)
     ==> norm(integral (interval[lift x1,lift x2])
                (\t. Cx(W(drop t)) * Cx(drop t) cpow (s - Cx(&1))))
         <= (&4 * A) * N / (N + norm s) pow 2`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `&0 < x1 /\ &0 < x2 /\ &1 <= x2 /\ &0 < N /\ &0 <= B0 /\ &0 <= B2 /\
    &0 < Re s /\ Re s <= &1 / &2`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `!u. x1 <= u /\ u <= x2 ==> abs(W2 u) <= B2` THEN
    DISCH_THEN(MP_TAC o SPEC `x1:real`) THEN
    UNDISCH_TAC `!u. x1 <= u /\ u <= x2 ==> abs((W:real->real) u) <= B0` THEN
    DISCH_THEN(MP_TAC o SPEC `x1:real`) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < sqrt x1 /\ &0 < norm(s:complex)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT; COMPLEX_NORM_NZ] THEN
    DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN REWRITE_TAC[RE_CX] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `W real_continuous_on real_interval[x1,x2]` ASSUME_TAC THENL
   [MATCH_MP_TAC VKS_DERIV_CONTINUOUS THEN EXISTS_TAC `W1:real->real` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`W:real->real`; `W1:real->real`; `W2:real->real`;
                `x1:real`; `x2:real`; `B2:real`; `s:complex`]
    VKS_KERNEL_BOUND2) THEN
  MP_TAC(SPECL [`W:real->real`; `x1:real`; `x2:real`; `B0:real`;
                `s:complex`] VKS_KERNEL_BOUND1) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `X = norm(integral (interval[lift x1,lift x2])
               (\t. Cx(W(drop t)) * Cx(drop t) cpow (s - Cx(&1))))` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= X` ASSUME_TAC THENL
   [EXPAND_TAC "X" THEN REWRITE_TAC[NORM_POS_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `X * N <= A` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_RCANCEL_IMP THEN EXISTS_TAC `sqrt x1` THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS `B0 * (x2 - x1) * N` THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS
     `((B0 * (x2 - x1) * inv(sqrt x1)) * N) * sqrt x1` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      UNDISCH_TAC `X <= B0 * (x2 - x1) * x1 rpow (Re s - &1)` THEN
      MATCH_MP_TAC(REAL_ARITH `b <= c ==> x <= b ==> x <= c`) THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      TRANS_TAC REAL_LE_TRANS `x1 rpow (--(&1 / &2))` THEN CONJ_TAC THENL
       [MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REAL_ARITH_TAC;
        ASM_SIMP_TAC[RPOW_NEG; RPOW_SQRT; REAL_LT_IMP_LE; REAL_LE_REFL]];
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC `&0 < sqrt x1` THEN
      CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `X * norm(s:complex) pow 2 <= A * N` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `B2 * (x2 - x1) * x2 * sqrt x2` THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS
     `(B2 * (x2 - x1) * x2 rpow (Re s + &1) / norm(s:complex) pow 2) *
      norm s pow 2` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(B2 * (x2 - x1) * x2 rpow (Re s + &1) / norm(s:complex) pow 2) *
      norm s pow 2 = B2 * (x2 - x1) * x2 rpow (Re s + &1)`
    SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < norm(s:complex)` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `x2 rpow (&1 + &1 / &2)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[RPOW_ADD; RPOW_POW; RPOW_SQRT; REAL_LT_IMP_LE;
                   REAL_POW_1; REAL_LE_REFL]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`A:real`; `N:real`; `norm(s:complex)`; `X:real`]
    VKS_DECAY_MIN) THEN
  ASM_REWRITE_TAC[NORM_POS_LE] THEN
  SUBGOAL_THEN `&0 < (N + norm(s:complex)) pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[real_div; REAL_ARITH `(a * b) * n * i = (a * b * n) * i`] THEN
  REWRITE_TAC[GSYM real_div] THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The theorem for a weight (VON_KOCH_GENERAL_WEIGHT): the theorem           *)
(* VON_KOCH_GENERAL_KERNEL of Extras/von_koch_cesaro.ml for the kernel of W, *)
(* with 4 A in the place of A and R = 384 (m + 1) B2 (x2 - x1) x2^3. The     *)
(* kernel is entire (VKS_KERNEL_HOLOMORPHIC), its value at 1 is the integral *)
(* of W (VKS_KERNEL_AT_1), it has the decay 4 A N / (N + |s|)^2 on the two   *)
(* lines (VKS_KERNEL_LINES), it is at most R / |s|^2 in the strip            *)
(* (VKS_KERNEL_STRIP, as 384 (m + 1) >= 1), and Perron's formula holds for   *)
(* it with the error R / Th (VKS_RIGHT_EDGE with c = m + 1). A >= 0 follows  *)
(* from the second condition on A.                                           *)
(* ------------------------------------------------------------------------- *)

let VON_KOCH_GENERAL_WEIGHT = prove
 (`?C. !f a e m K W W1 W2 x1 x2 B0 B2 A N.
          f holomorphic_on (:complex) /\ &1 <= K /\
          (!s. &1 / &10 <= Re s
               ==> norm(f s) <= K * (norm s + &1) pow m) /\
          (!t. &1 / &4 <= norm(f(Cx(&2) + ii * Cx t))) /\
          (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\
          abs e <= &1 /\
          (!n. 1 <= n ==> norm(a n) <= (&m + &1) * mangoldt n) /\
          (!s. &1 < Re s
               ==> Cx e / (s - Cx(&1)) - complex_derivative f s / f s =
                   dseries a s) /\
          &1 <= x1 /\ x1 <= x2 /\
          (!u. (W has_real_derivative W1 u) (atreal u)) /\
          (!u. (W1 has_real_derivative W2 u) (atreal u)) /\
          W2 real_continuous_on real_interval[x1,x2] /\
          (!u. u <= x1 \/ x2 <= u ==> W u = &0) /\
          (!u. abs(W u) <= B0) /\ (!u. abs(W2 u) <= B2) /\ &1 <= N /\
          B0 * (x2 - x1) * N <= A * sqrt x1 /\
          B2 * (x2 - x1) * x2 * sqrt x2 <= A * N
          ==> norm(vsum {n | 1 <= n /\ &n <= x2} (\n. a n * Cx(W(&n))) -
                   Cx(e * real_integral (real_interval[x1,x2]) W))
              <= C * A * (log K + (&m + &1) * log(N + &1))`,
  X_CHOOSE_TAC `C:real` VON_KOCH_GENERAL_KERNEL THEN
  EXISTS_TAC `&4 * C` THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < x1 /\ &0 < x2 /\ &0 < N /\ &0 <= B2 /\ &0 <= &m`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_POS] THEN FIRST_ASSUM(MP_TAC o SPEC `x1:real`) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= A` ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= A * N` MP_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `B2 * (x2 - x1) * x2 * sqrt x2` THEN
      ASM_REWRITE_TAC[] THEN
      REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
      ASM_SIMP_TAC[SQRT_POS_LE; REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_LE_MUL_EQ]];
    ALL_TAC] THEN
  SUBGOAL_THEN `W real_continuous_on real_interval[x1,x2]` ASSUME_TAC THENL
   [MATCH_MP_TAC VKS_DERIV_CONTINUOUS THEN EXISTS_TAC `W1:real->real` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`f:complex->complex`; `a:num->complex`; `e:real`; `&m + &1`;
    `W:real->real`; `W1:real->real`; `W2:real->real`; `x1:real`; `x2:real`;
    `B2:real`] VKS_RIGHT_EDGE) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`m:num`; `K:real`; `f:complex->complex`; `e:real`;
    `\s. integral (interval[lift x1,lift x2])
           (\t. Cx(W(drop t)) * Cx(drop t) cpow (s - Cx(&1)))`;
    `&4 * A`; `N:real`; `&384 * (&m + &1) * B2 * (x2 - x1) * x2 pow 3`;
    `vsum {n | 1 <= n /\ &n <= x2} (\n. (a:num->complex) n * Cx(W(&n)))`]) THEN
  ASM_SIMP_TAC[VKS_KERNEL_AT_1; vk_admissible] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN EXISTS_TAC `(:complex)` THEN
      REWRITE_TAC[SUBSET_UNIV] THEN MATCH_MP_TAC VKS_KERNEL_HOLOMORPHIC THEN
      ASM_REWRITE_TAC[];
      ASM_REAL_ARITH_TAC;
      X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC VKS_KERNEL_LINES THEN
      MAP_EVERY EXISTS_TAC
       [`W1:real->real`; `W2:real->real`; `B0:real`; `B2:real`] THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `s:complex` THEN STRIP_TAC THEN
      MP_TAC(SPECL [`W:real->real`; `W1:real->real`; `W2:real->real`;
                    `x1:real`; `x2:real`; `B2:real`; `s:complex`]
        VKS_KERNEL_STRIP) THEN
      ASM_REWRITE_TAC[] THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
      REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      REWRITE_TAC[REAL_LE_INV_EQ; REAL_LE_POW_2] THEN
      MATCH_MP_TAC(REAL_ARITH
       `&0 <= (&383 + &384 * m) * x ==> x <= &384 * (m + &1) * x`) THEN
      MATCH_MP_TAC REAL_LE_MUL THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC];
    REWRITE_TAC[CX_MUL] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The window. For a function w on the line and numbers x and h > 0 the      *)
(* weight is W(u) = w((u - x) / h), on the interval from x to x + h.         *)
(* VKS_WINDOW_DERIV: if w' = w1 on the line, then W' is w1((u - x) / h) / h  *)
(* (the chain rule).                                                         *)
(* VKS_WINDOW_INTEGRAL: the integral of W over the interval is h times the   *)
(* integral of w from 0 to 1 (HAS_REAL_INTEGRAL_AFFINITY).                   *)
(* ------------------------------------------------------------------------- *)

let VKS_WINDOW_DERIV = prove
 (`!w w1 x h u.
     (!v. (w has_real_derivative w1 v) (atreal v))
     ==> ((\u. w((u - x) / h)) has_real_derivative w1((u - x) / h) / h)
         (atreal u)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\u:real. (u - x) / h`; `w:real->real`; `(&1 - &0) / h`;
    `(w1:real->real)((u - x) / h)`; `u:real`] REAL_DIFF_CHAIN_ATREAL) THEN
  ASM_REWRITE_TAC[o_DEF] THEN ANTS_TAC THENL
   [MATCH_MP_TAC HAS_REAL_DERIVATIVE_CDIV_ATREAL THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_SUB THEN
    REWRITE_TAC[HAS_REAL_DERIVATIVE_ID; HAS_REAL_DERIVATIVE_CONST];
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC]);;

let VKS_WINDOW_INTEGRAL = prove
 (`!w x h.
     &0 < h /\ w real_integrable_on real_interval[&0,&1]
     ==> ((\u. w((u - x) / h)) has_real_integral
          h * real_integral (real_interval[&0,&1]) w)
         (real_interval[x,x + h])`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`w:real->real`; `real_integral (real_interval[&0,&1]) w`; `&0`; `&1`;
    `inv h`; `--(x / h)`] HAS_REAL_INTEGRAL_AFFINITY) THEN
  ASM_SIMP_TAC[REAL_INTEGRABLE_INTEGRAL; REAL_INV_EQ_0; REAL_LT_IMP_NZ;
               REAL_INV_INV; REAL_ABS_INV;
               REAL_ARITH `&0 < h ==> abs h = h`] THEN
  MATCH_MP_TAC EQ_IMP THEN MK_COMB_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    GEN_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[real_div] THEN
    REAL_ARITH_TAC;
    SUBGOAL_THEN `(\u. h * (u - --(x / h))) = (\u. h * u + x)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN UNDISCH_TAC `&0 < h` THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    REWRITE_TAC[IMAGE_AFFINITY_REAL_INTERVAL; REAL_INTERVAL_EQ_EMPTY] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    AP_TERM_TAC THEN REWRITE_TAC[CONS_11; PAIR_EQ] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The theorem for the window (VON_KOCH_GENERAL_SMOOTH): the theorem         *)
(* VON_KOCH_GENERAL_WEIGHT for W(u) = w((u - x) / h), h = eta x, on the      *)
(* interval from x to x + h, with W1(u) = w1((u - x) / h) / h,               *)
(* W2(u) = w2((u - x) / h) / h^2, B0 = W, B2 = W / h^2, N = 1 / eta and      *)
(* A = 3 W sqrt x. The two conditions on A: B0 h N = W x <= 3 W x, and       *)
(* B2 h (x + h) sqrt(x + h) is at most (W / h) 3 x sqrt x = A N, as          *)
(* x + h <= 2 x and sqrt(x + h) <= (3/2) sqrt x. The weight vanishes at the  *)
(* n < x, so the sum over the n <= x + h is the sum over the window; the     *)
(* integral of W is h times that of w (VKS_WINDOW_INTEGRAL); and             *)
(* log(1 / eta + 1) = log(1 / eta) + log(1 + eta) <= log(1 / eta) + 1.       *)
(* ------------------------------------------------------------------------- *)

let VON_KOCH_GENERAL_SMOOTH = prove
 (`?C. !f a e m K w w1 w2 W x eta.
          f holomorphic_on (:complex) /\ &1 <= K /\
          (!s. &1 / &10 <= Re s
               ==> norm(f s) <= K * (norm s + &1) pow m) /\
          (!t. &1 / &4 <= norm(f(Cx(&2) + ii * Cx t))) /\
          (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\
          abs e <= &1 /\
          (!n. 1 <= n ==> norm(a n) <= (&m + &1) * mangoldt n) /\
          (!s. &1 < Re s
               ==> Cx e / (s - Cx(&1)) - complex_derivative f s / f s =
                   dseries a s) /\
          (!v. (w has_real_derivative w1 v) (atreal v)) /\
          (!v. (w1 has_real_derivative w2 v) (atreal v)) /\
          w2 real_continuous_on (:real) /\
          (!v. v <= &0 \/ &1 <= v ==> w v = &0) /\
          (!v. abs(w v) <= W) /\ (!v. abs(w2 v) <= W) /\
          &2 <= x /\ &0 < eta /\ eta <= &1
          ==> norm(vsum {n | 1 <= n /\ x <= &n /\ &n <= x + eta * x}
                        (\n. a n * Cx(w((&n - x) / (eta * x)))) -
                   Cx(e * eta * x * real_integral (real_interval[&0,&1]) w))
              <= C * W * sqrt x *
                 (log K + (&m + &1) * (&1 + log(inv eta)))`,
  X_CHOOSE_TAC `C:real` VON_KOCH_GENERAL_WEIGHT THEN
  EXISTS_TAC `&3 * abs C` THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 < x /\ &0 < eta * x /\ eta * x <= x /\ &0 <= W /\ &0 < sqrt x`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT; REAL_LT_MUL;
                 REAL_ARITH `&2 <= x ==> &0 < x`] THEN
    CONJ_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      FIRST_ASSUM(MP_TAC o SPEC `&0`) THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `h = eta * x` THEN
  SUBGOAL_THEN `&1 <= x /\ x <= x + h /\ &1 <= inv eta`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_INV_1_LE] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!u. ((\u. w((u - x) / h)) has_real_derivative w1((u - x) / h) / h)
         (atreal u)) /\
    (!u. ((\u. w1((u - x) / h) / h) has_real_derivative
          w2((u - x) / h) / h / h) (atreal u))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN GEN_TAC THENL
     [ALL_TAC; MATCH_MP_TAC HAS_REAL_DERIVATIVE_CDIV_ATREAL] THEN
    MATCH_MP_TAC VKS_WINDOW_DERIV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\u. w2((u - x) / h) / h / h) real_continuous_on real_interval[x,x + h]`
  ASSUME_TAC THENL
   [REWRITE_TAC[real_div] THEN
    REPEAT(MATCH_MP_TAC REAL_CONTINUOUS_ON_RMUL) THEN
    SUBGOAL_THEN
     `(\u. (w2:real->real)((u - x) * inv h)) = w2 o (\u. (u - x) * inv h)`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_CONTINUOUS_ON_RMUL THEN
      MATCH_MP_TAC REAL_CONTINUOUS_ON_SUB THEN
      REWRITE_TAC[REAL_CONTINUOUS_ON_ID; REAL_CONTINUOUS_ON_CONST];
      MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real)` THEN
      ASM_REWRITE_TAC[SUBSET_UNIV]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. u <= x \/ x + h <= u ==> (w:real->real)((u - x) / h) = &0`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_LE_RDIV_EQ] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!u. abs((w2:real->real)((u - x) / h) / h / h) <= W / h / h`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[REAL_ABS_DIV] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < h ==> abs h = h`; REAL_LE_DIV2_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `W * ((x + h) - x) * inv eta <= (&3 * W * sqrt x) * sqrt x`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `W * ((x + h) - x) * inv eta = W * x /\
      (&3 * W * sqrt x) * sqrt x = &3 * W * x`
     (CONJUNCTS_THEN SUBST1_TAC)
    THENL
     [CONJ_TAC THENL
       [EXPAND_TAC "h" THEN UNDISCH_TAC `&0 < eta` THEN
        CONV_TAC REAL_FIELD;
        MP_TAC(SPEC `x:real` SQRT_POW_2) THEN
        ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN CONV_TAC REAL_RING];
      MATCH_MP_TAC(REAL_ARITH `&0 <= w * x ==> w * x <= &3 * w * x`) THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `W / h / h * ((x + h) - x) * (x + h) * sqrt(x + h)
    <= (&3 * W * sqrt x) * inv eta`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `W / h / h * ((x + h) - x) * (x + h) * sqrt(x + h) =
      W / h * (x + h) * sqrt(x + h) /\
      (&3 * W * sqrt x) * inv eta = W / h * (&2 * x) * &3 / &2 * sqrt x`
     (CONJUNCTS_THEN SUBST1_TAC)
    THENL
     [CONJ_TAC THENL
       [UNDISCH_TAC `&0 < h` THEN CONV_TAC REAL_FIELD;
        EXPAND_TAC "h" THEN UNDISCH_TAC `&0 < eta` THEN
        UNDISCH_TAC `&0 < x` THEN CONV_TAC REAL_FIELD];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LSQRT THEN CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_POW_MUL; SQRT_POW_2; REAL_LT_IMP_LE] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`f:complex->complex`; `a:num->complex`; `e:real`; `m:num`; `K:real`;
    `\u. (w:real->real)((u - x) / h)`;
    `\u. (w1:real->real)((u - x) / h) / h`;
    `\u. (w2:real->real)((u - x) / h) / h / h`;
    `x:real`; `x + h`; `W:real`; `W / h / h`; `&3 * W * sqrt x`;
    `inv eta`]) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `vsum {n | 1 <= n /\ &n <= x + h}
         (\n. (a:num->complex) n * Cx(w((&n - x) / h))) =
    vsum {n | 1 <= n /\ x <= &n /\ &n <= x + h}
         (\n. a n * Cx(w((&n - x) / h)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC VSUM_SUPERSET THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `n:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(w:real->real)((&n - x) / h) = &0` SUBST1_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC `~(1 <= n /\ x <= &n /\ &n <= x + h)` THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_VEC_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `e * real_integral (real_interval[x,x + h]) (\u. w((u - x) / h)) =
    e * eta * x * real_integral (real_interval[&0,&1]) w`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `real_integral (real_interval[x,x + h]) (\u. w((u - x) / h)) =
      h * real_integral (real_interval[&0,&1]) w`
    SUBST1_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN
      MATCH_MP_TAC VKS_WINDOW_INTEGRAL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
      MATCH_MP_TAC VKS_DERIV_CONTINUOUS THEN EXISTS_TAC `w1:real->real` THEN
      ASM_REWRITE_TAC[];
      EXPAND_TAC "h" THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  SUBGOAL_THEN
   `&0 <= log K /\ &0 <= log(inv eta + &1) /\
    log(inv eta + &1) <= &1 + log(inv eta)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LOG_POS; REAL_ARITH `&1 <= i ==> &1 <= i + &1`] THEN
    SUBGOAL_THEN `inv eta + &1 = inv eta * (&1 + eta)` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < eta` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    ASM_SIMP_TAC[LOG_MUL; REAL_LT_INV_EQ;
                 REAL_ARITH `&0 < eta ==> &0 < &1 + eta`] THEN
    MP_TAC(SPEC `eta:real` LOG_LE) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= &3 * W * sqrt x /\ &0 <= &m + &1`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
       [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      MP_TAC(SPEC `m:num` REAL_POS) THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `abs C * (&3 * W * sqrt x) *
    (log K + (&m + &1) * log(inv eta + &1))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_ADD THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[REAL_ARITH
     `(&3 * c) * w * s * l = c * (&3 * w * s) * l`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_LE_LADD] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]]);;

prioritize_real();;
prioritize_num();;
