(* ========================================================================= *)
(* Von Koch's theorem: the prime number theorem with the error term of the   *)
(* Riemann hypothesis.                                                       *)
(*                                                                           *)
(*   VON_KOCH_PSI                                                            *)
(*     |- ?C. !x. &2 <= x                                                    *)
(*                ==> abs(sum {n | 1 <= n /\ &n <= x} mangoldt - x)          *)
(*                    <= C * sqrt x * log x pow 2                            *)
(*   VON_KOCH_THETA                                                          *)
(*     |- ?C. !x. &2 <= x                                                    *)
(*                ==> abs(sum {p | prime p /\ &p <= x} (\p. log(&p)) - x)    *)
(*                    <= C * sqrt x * log x pow 2                            *)
(*   VON_KOCH_PI                                                             *)
(*     |- ?C. !x. &2 <= x                                                    *)
(*                ==> abs(&(CARD {p | prime p /\ &p <= x}) -                 *)
(*                        real_integral (real_interval[&2,x])                *)
(*                                      (\t. inv(log t)))                    *)
(*                    <= C * sqrt x * log x                                  *)
(*   RH_PSI_ERROR_POWER                                                      *)
(*     |- !e. &0 < e                                                         *)
(*            ==> ?C. !x. &2 <= x                                            *)
(*                        ==> abs(sum {n | 1 <= n /\ &n <= x} mangoldt - x)  *)
(*                            <= C * x rpow (&1 / &2 + e)                    *)
(*                                                                           *)
(* In the usual notation, for real x >= 2:                                   *)
(*   psi(x) = x + O(sqrt(x) log(x)^2),   theta(x) = x + O(sqrt(x) log(x)^2), *)
(*   pi(x) = Li(x) + O(sqrt(x) log(x)),                                      *)
(*   psi(x) = x + O(x^(1/2 + e)) for every e > 0.                            *)
(* H. von Koch proved in 1901 that the Riemann hypothesis implies these      *)
(* estimates ("Sur la distribution des nombres premiers", Acta Mathematica   *)
(* 24, 159-182). The Riemann hypothesis is a theorem of this repository      *)
(* (RH_MAIN_RIEMANN_HYPOTHESIS, RH/riemann_hypothesis.ml), so they are       *)
(* stated without a hypothesis. (HOL Light has the prime number theorem, PNT *)
(* of 100/pnt.ml, and for theta the error term x / log(x)^A for every A,     *)
(* PNT_THETA_ERROR of Sieve/pnt_error.ml.) In the statements:                *)
(*                                                                           *)
(* - x is a real number and & embeds the natural numbers in the reals.       *)
(*   psi(x) is the sum of von Mangoldt's function over the natural numbers   *)
(*   from 1 to x: mangoldt n (Examples/mangoldt.ml of HOL Light) is log p if *)
(*   n is a power p^k, k >= 1, of a prime p, and 0 otherwise. theta(x) is    *)
(*   the sum of log p over the primes p <= x, and pi(x) is the number of     *)
(*   these primes, the cardinality of their set.                             *)
(* - Li(x) is the integral of 1 / log t from 2 to x, written out with the    *)
(*   integral of Multivariate/realanalysis.ml: there is no constant for it.  *)
(*   The integrand is continuous on [2,x], so it is integrable there         *)
(*   (REAL_INTEGRABLE_CONTINUOUS) and real_integral is its integral. The     *)
(*   logarithmic integral from 0 is li(x) = Li(x) + 1.045..., and replacing  *)
(*   Li by li changes the constant C only. At x = 2 the interval is a point, *)
(*   Li(2) = 0 and pi(2) = 1.                                                *)
(* - log is the natural logarithm, and rpow is the power with a real         *)
(*   exponent.                                                               *)
(*                                                                           *)
(* The theorem for psi is the last theorem of Extras/von_koch_contour.ml,    *)
(* which stands on Extras/von_koch_zeta.ml and Extras/von_koch_disc.ml; the  *)
(* route is set out at the head of each of these files. In short: by         *)
(* Perron's formula (PERRON_SERIES of Sieve/perron.ml) for the weight that   *)
(* is 1 up to x and falls linearly to 0 at x + 1, psi(x) is, up to a term of *)
(* the size of log x and an error that is small when the segment is long,    *)
(* the integral of -zeta'/zeta against a kernel of the size of               *)
(* x^(Re s) / |s| over a vertical segment to the right of 1. The residue     *)
(* theorem on a rectangle that crosses the critical line                     *)
(* (RH_RECTANGLE_RESIDUES of RH/rh_rectangle.ml) turns the integral into     *)
(* x + 1/2, from the pole at 1, a sum over the zeros rho of zeta in the      *)
(* rectangle, each term of the size of sqrt(x) / |rho| as Re rho = 1/2, and  *)
(* the integrals over the three other sides. The number of the zeros in a    *)
(* window of height 1 and the size of zeta'/zeta on those sides are bounded  *)
(* by powers of the logarithm of the height: this comes from a local formula *)
(* for the logarithmic derivative of a holomorphic function on a disc, by    *)
(* the theorem of Borel and Caratheodory and a factorization by Blaschke     *)
(* factors.                                                                  *)
(*                                                                           *)
(* This file derives the other three statements from the first.              *)
(*                                                                           *)
(* - theta. With N the integer part of x, psi(x) and theta(x) are sums over  *)
(*   1..N (VK_NUM_LE_REAL), and psi(x) - theta(x) is the sum of mangoldt     *)
(*   over the proper prime powers up to N: it is not negative, and it is at  *)
(*   most sqrt(N) log(N)^2 by PRIME_POWER_SUM_BOUND of Sieve/vaughan.ml. So  *)
(*     theta(x) <= psi(x) <= theta(x) + sqrt(x) log(x)^2   for x >= 1        *)
(*   (VK_PSI_THETA), and the constant C + 1 serves for theta.                *)
(* - pi, by partial summation against f(t) = 1 / log t, where                *)
(*   f'(t) = -1 / (t log(t)^2). ABEL_SUMMATION of Sieve/sums.ml is stated    *)
(*   with the sums over the n with y < n <= t for real y and t. For the      *)
(*   sequence that is log p at the primes p and 0 elsewhere, and y = 2,      *)
(*   these sums are theta(t) - log 2 (SUM_PRIMES_INTERVAL of                 *)
(*   Sieve/primes.ml, VK_SUM_PRIMES_ABOVE_2), and the sum of the terms times *)
(*   f is pi(x) - 1:                                                         *)
(*     integral over [2,x] of (theta(t) - log 2) f'(t)                       *)
(*       = (theta(x) - log 2) f(x) - (pi(x) - 1).                            *)
(*   The fundamental theorem of calculus for (t - log 2) f(t) is             *)
(*     integral over [2,x] of f(t) + (t - log 2) f'(t)                       *)
(*       = (x - log 2) f(x) - (2 - log 2) f(2).                              *)
(*   Their difference is the identity (VK_PI_LI_INTEGRAL)                    *)
(*     pi(x) - Li(x) = (theta(x) - x) / log x + 2 / log 2 +                  *)
(*                     integral over [2,x] of (theta(t) - t) / (t log(t)^2). *)
(*   If abs(theta(t) - t) <= C sqrt(t) log(t)^2 for 2 <= t <= x, then the    *)
(*   first term is at most C sqrt(x) log(x), and the integrand is at most    *)
(*   C / sqrt(t) in absolute value, with the integral                        *)
(*   2 C (sqrt(x) - sqrt(2)). As log x >= log 2 > 2/3 and sqrt(x) > 7/5,     *)
(*     abs(pi(x) - Li(x)) <= (4 C + 4) sqrt(x) log(x)                        *)
(*   (VK_PI_OF_THETA). No integer part is taken here: the real number x      *)
(*   enters as the bound of the sums and of the interval, and x = 2 is no    *)
(*   special case.                                                           *)
(* - The exponent 1/2 + e. log x = (2 / e) log(x^(e/2)) < (2 / e) x^(e/2),   *)
(*   so log(x)^2 <= (2 / e)^2 x^e for x >= 1 (VK_LOG_POW_2_LE_RPOW), and     *)
(*   sqrt(x) x^e = x^(1/2 + e).                                              *)
(*                                                                           *)
(* VK_PSI_NUM, VK_THETA_NUM and VK_PI_NUM are the first three statements at  *)
(* the natural numbers n >= 2, with sum(1..n) mangoldt and                   *)
(* CARD {p | prime p /\ p <= n}, as HOL Light writes psi and pi there        *)
(* (PSI_BOUND of Examples/mangoldt.ml, PNT of 100/pnt.ml).                   *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   VK_NUM_LE_REAL          the natural numbers n <= x are those up to the  *)
(*                           integer part of x                               *)
(*   VK_PSI_THETA            0 <= psi(x) - theta(x) <= sqrt(x) log(x)^2      *)
(*   VK_SUM_PRIMES_ABOVE_2   a sum over the primes in the interval (2,t]     *)
(*   VK_PI_LI_INTEGRAL       the identity for pi(x) - Li(x)                  *)
(*   VK_PI_OF_THETA          the bound for pi from a bound for theta         *)
(*   VK_LOG_POW_2_LE_RPOW    log(x)^2 <= (2 / e)^2 x^e                       *)
(*                                                                           *)
(* Needs: Extras/von_koch_contour.ml (VON_KOCH_PSI). Of HOL Light:           *)
(* Sieve/vaughan.ml (PRIME_POWER_SUM_BOUND), Sieve/sums.ml (ABEL_SUMMATION,  *)
(* HAS_REAL_INTEGRAL_ABS_BOUND) and Sieve/primes.ml (SUM_PRIMES_INTERVAL,    *)
(* FINITE_PRIMES_LE_REAL), which the proof of the Riemann hypothesis does    *)
(* not load; and Sieve/nt.ml (LOG_2_LOWER), Examples/mangoldt.ml             *)
(* (MANGOLDT_PRIMEPOW, MANGOLDT_POS_LE), Library/prime.ml, Library/floor.ml, *)
(* Multivariate/realanalysis.ml (the integral and the derivative of real     *)
(* functions, REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS, REAL_DIFF_TAC) and       *)
(* Multivariate/transcendentals.ml (log, rpow), which it loads.              *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/von_koch_contour.ml";;
type_invention_error := false;;
needs "Sieve/sums.ml";;
type_invention_error := false;;
needs "Sieve/vaughan.ml";;
type_invention_error := false;;
needs "Sieve/primes.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* VK_NUM_LE_REAL: the natural numbers n <= x, for a real number x >= 0, are *)
(* those up to N, the integer part of x.                                     *)
(* ------------------------------------------------------------------------- *)

let VK_NUM_LE_REAL = prove
 (`!x. &0 <= x ==> ?N. !n. &n <= x <=> n <= N`,
  GEN_TAC THEN DISCH_THEN(X_CHOOSE_TAC `N:num` o MATCH_MP FLOOR_POS) THEN
  EXISTS_TAC `N:num` THEN
  ASM_MESON_TAC[REAL_LE_FLOOR; INTEGER_CLOSED; REAL_OF_NUM_LE]);;

(* ------------------------------------------------------------------------- *)
(* From psi to theta: theta(x) <= psi(x) <= theta(x) + sqrt(x) log(x)^2.     *)
(*                                                                           *)
(* VK_PSI_THETA: with N the integer part of x both sums run over 1..N, and   *)
(* their difference is the sum of mangoldt over the proper prime powers: it  *)
(* is not negative, term by term, and PRIME_POWER_SUM_BOUND bounds it by     *)
(* sqrt(N) log(N)^2.                                                         *)
(* VON_KOCH_THETA: the constant of VON_KOCH_PSI and 1 more.                  *)
(* ------------------------------------------------------------------------- *)

let VK_PSI_THETA = prove
 (`!x. &1 <= x
       ==> sum {p | prime p /\ &p <= x} (\p. log(&p))
           <= sum {n | 1 <= n /\ &n <= x} mangoldt /\
           sum {n | 1 <= n /\ &n <= x} mangoldt
           <= sum {p | prime p /\ &p <= x} (\p. log(&p)) +
              sqrt x * log x pow 2`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `x:real` VK_NUM_LE_REAL) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  SUBGOAL_THEN `&N <= x /\ 1 <= N` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LE_REFL]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `{p | prime p /\ p <= N} = {p | p IN 1..N /\ prime p}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_NUMSEG] THEN SMT_TAC[PRIME_GE_2];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM numseg; SUM_RESTRICT_SET] THEN
  MATCH_MP_TAC(REAL_ARITH
   `!a. &0 <= p - t /\ p - t <= a /\ a <= b ==> t <= p /\ p <= t + b`) THEN
  EXISTS_TAC `sqrt(&N) * log(&N) pow 2` THEN
  ASM_SIMP_TAC[GSYM SUM_SUB_NUMSEG; PRIME_POWER_SUM_BOUND] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN REWRITE_TAC[] THEN
    SMT_TAC[MANGOLDT_PRIMEPOW; EXP_1; MANGOLDT_POS_LE; LE_REFL];
    ASM_SMT_TAC[REAL_LE_MUL2; SQRT_POS_LE; REAL_POS; SQRT_MONO_LE;
                REAL_LE_POW_2; REAL_POW_LE2; LOG_POS; REAL_OF_NUM_LE;
                LOG_MONO_LE_IMP]]);;

let VON_KOCH_THETA = prove
 (`?C. !x. &2 <= x
           ==> abs(sum {p | prime p /\ &p <= x} (\p. log(&p)) - x)
               <= C * sqrt x * log x pow 2`,
  X_CHOOSE_TAC `C:real` VON_KOCH_PSI THEN EXISTS_TAC `C + &1` THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:real`) THEN
  MP_TAC(SPEC `x:real` VK_PSI_THETA) THEN ASM_REWRITE_TAC[] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* From theta to pi by partial summation.                                    *)
(*                                                                           *)
(* VK_SUM_PRIMES_ABOVE_2: a sum over the primes in the interval (2,t] is     *)
(* the sum over the primes up to t without its term at 2.                    *)
(* ------------------------------------------------------------------------- *)

let VK_SUM_PRIMES_ABOVE_2 = prove
 (`!g t. &2 <= t
         ==> sum {n | &2 < &n /\ &n <= t} (\n. if prime n then g n else &0) =
             sum {p | prime p /\ &p <= t} g - g 2`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[SUM_PRIMES_INTERVAL] THEN
  AP_TERM_TAC THEN
  SUBGOAL_THEN `{p | prime p /\ &p <= &2} = {2}`
   (fun th -> REWRITE_TAC[th; SUM_SING]) THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING; REAL_OF_NUM_LE] THEN
  SMT_TAC[PRIME_GE_2; PRIME_2]);;

(* ------------------------------------------------------------------------- *)
(* VK_PI_LI_INTEGRAL: the identity                                           *)
(*                                                                           *)
(*   pi(x) - Li(x) = (theta(x) - x) / log x + 2 / log 2 +                    *)
(*                   integral over [2,x] of (theta(t) - t) / (t log(t)^2)    *)
(*                                                                           *)
(* for x >= 2, where Li(x) is the integral of 1 / log t over [2,x]. Put      *)
(* f(t) = 1 / log t, so that f'(t) = -1 / (t log(t)^2) on [2,x].             *)
(* ABEL_SUMMATION for the sequence log p at the primes p and 0 elsewhere,    *)
(* on the interval (2,x], is                                                 *)
(*   integral of (theta(t) - log 2) f'(t) =                                  *)
(*   (theta(x) - log 2) f(x) - (pi(x) - 1),                                  *)
(* and the fundamental theorem of calculus for (t - log 2) f(t) is           *)
(*   integral of f(t) + (t - log 2) f'(t) =                                  *)
(*   (x - log 2) f(x) - (2 - log 2) f(2).                                    *)
(* The integral of f exists since f is continuous. Subtract.                 *)
(* ------------------------------------------------------------------------- *)

let VK_PI_LI_INTEGRAL = prove
 (`!x. &2 <= x
       ==> ((\t. (sum {p | prime p /\ &p <= t} (\p. log(&p)) - t) /
                 (t * log t pow 2))
            has_real_integral
            (&(CARD {p | prime p /\ &p <= x}) -
             real_integral (real_interval[&2,x]) (\t. inv(log t)) -
             (sum {p | prime p /\ &p <= x} (\p. log(&p)) - x) / log x -
             &2 / log(&2)))
           (real_interval[&2,x])`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!t. t IN real_interval[&2,x] ==> &0 < t /\ &0 < log t`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_REAL_INTERVAL] THEN SMT_TAC[LOG_POS_LT]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\p. if prime p then log(&p) else &0`; `\t. inv(log t)`;
    `\t. --(inv t) / log t pow 2`; `x:real`; `&2`] ABEL_SUMMATION) THEN
  MP_TAC(ISPECL
   [`\t. (t - log(&2)) * inv(log t)`;
    `\t. inv(log t) + (t - log(&2)) * --(inv t) / log t pow 2`;
    `&2`; `x:real`] REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT
   `(a /\ b) /\ (p ==> q ==> r) ==> (a ==> p) ==> (b ==> q) ==> r`) THEN
  CONJ_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN REAL_DIFF_TAC THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. (if prime p then log(&p) else &0) * inv(log(&p)) =
        if prime p then &1 else &0`
   (fun th -> REWRITE_TAC[th]) THENL
   [SMT_TAC[REAL_MUL_RINV; LOG_POS_LT; PRIME_GE_2; REAL_OF_NUM_LE;
            REAL_MUL_LZERO];
    ALL_TAC] THEN
  ASM_SIMP_TAC[VK_SUM_PRIMES_ABOVE_2; SUM_CONST; FINITE_PRIMES_LE_REAL;
               REAL_MUL_RID] THEN
  MP_TAC(ISPECL [`\t. inv(log t)`; `&2`; `x:real`]
    REAL_INTEGRABLE_CONTINUOUS) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC REAL_CONTINUOUS_ON_INV THEN
    ASM_SIMP_TAC[REAL_CONTINUOUS_ON_LOG; REAL_LT_IMP_NZ];
    REWRITE_TAC[HAS_REAL_INTEGRAL_INTEGRAL]] THEN
  DISCH_THEN(fun li -> DISCH_THEN(fun ftc -> DISCH_THEN(fun abel ->
    MP_TAC(MATCH_MP HAS_REAL_INTEGRAL_SUB (CONJ
     (MATCH_MP HAS_REAL_INTEGRAL_SUB (CONJ ftc abel)) li))))) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(MESON[HAS_REAL_INTEGRAL_EQ]
   `(!t. t IN s ==> f t = g t) /\ i = j
    ==> (f has_real_integral i) s ==> (g has_real_integral j) s`) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `t:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[VK_SUM_PRIMES_ABOVE_2] THEN
    REWRITE_TAC[real_div; REAL_INV_MUL] THEN REAL_ARITH_TAC;
    MP_TAC(SPEC `&2` LOG_POS_LT) THEN CONV_TAC REAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The bound for pi from a bound for theta, with the constants written out.  *)
(*                                                                           *)
(* VK_PI_OF_THETA: if abs(theta(t) - t) <= C sqrt(t) log(t)^2 on [2,x], then *)
(* the integrand of VK_PI_LI_INTEGRAL is at most C / sqrt(t) in absolute     *)
(* value, and the integral of that over [2,x] is 2 C (sqrt x - sqrt 2); so   *)
(*   abs(pi(x) - Li(x)) <= C sqrt(x) log(x) + 2 / log 2 + 2 C sqrt(x),       *)
(* and 2 / log 2 <= 3 <= 4 sqrt(x) log(x), 2 <= 3 log(x). (C >= 0 by the     *)
(* hypothesis at t = 2.) At x = 2 the interval is a point, pi(2) = 1,        *)
(* Li(2) = 0, and the statement holds as for every other x.                  *)
(* VON_KOCH_PI: the constant 4 C + 4, for the constant C of VON_KOCH_THETA.  *)
(* ------------------------------------------------------------------------- *)

let VK_PI_OF_THETA = prove
 (`!C x. &2 <= x /\
         (!t. &2 <= t /\ t <= x
              ==> abs(sum {p | prime p /\ &p <= t} (\p. log(&p)) - t)
                  <= C * sqrt t * log t pow 2)
         ==> abs(&(CARD {p | prime p /\ &p <= x}) -
                 real_integral (real_interval[&2,x]) (\t. inv(log t)))
             <= (&4 * C + &4) * sqrt x * log x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&2 / &3 <= log(&2) /\ log(&2) <= log x /\ &7 / &5 <= sqrt x`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[LOG_2_LOWER; LOG_MONO_LE_IMP; REAL_LE_RSQRT;
                REAL_ARITH `(&7 / &5) pow 2 <= &2`];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= C` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `&2`) THEN
    ASM_SMT_TAC[REAL_LE_MUL_EQ; REAL_LT_MUL; SQRT_POS_LT; REAL_POW_LT];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\t. (sum {p | prime p /\ &p <= t} (\p. log(&p)) - t) /
         (t * log t pow 2)`;
    `\t. C * inv(sqrt t)`; `real_interval[&2,x]`;
    `&(CARD {p | prime p /\ &p <= x}) -
     real_integral (real_interval[&2,x]) (\t. inv(log t)) -
     (sum {p | prime p /\ &p <= x} (\p. log(&p)) - x) / log x -
     &2 / log(&2)`;
    `C * (&2 * sqrt x - &2 * sqrt(&2))`] HAS_REAL_INTEGRAL_ABS_BOUND) THEN
  ASM_SIMP_TAC[VK_PI_LI_INTEGRAL] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL THEN
      MP_TAC(ISPECL [`\t. &2 * sqrt t`; `\t. inv(sqrt t)`; `&2`; `x:real`]
        REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN
      X_GEN_TAC `t:real` THEN STRIP_TAC THEN
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN REAL_DIFF_TAC THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[REAL_INV_MUL] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `t:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < t /\ &0 < log t` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[LOG_POS_LT]; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ABS_MUL; REAL_ABS_POW;
                 REAL_ARITH `&0 < t ==> abs t = t`; REAL_LE_LDIV_EQ;
                 REAL_LT_MUL; REAL_POW_LT] THEN
    ASM_SIMP_TAC[REAL_ARITH `(C * inv s) * t * l = C * t / s * l`;
                 REAL_DIV_SQRT; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abs((sum {p | prime p /\ &p <= x} (\p. log(&p)) - x) / log x)
    <= C * sqrt x * log x /\
    &0 <= &2 / log(&2) /\ &2 / log(&2) <= &3`
  MP_TAC THENL
   [SUBGOAL_THEN `&0 < log(&2) /\ &0 < log x` STRIP_ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < t ==> abs t = t`;
                 REAL_LE_LDIV_EQ; REAL_LE_RDIV_EQ] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:real`) THEN
    ASM_REWRITE_TAC[REAL_LE_REFL] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= C * sqrt(&2) /\
    &0 <= (C * sqrt x) * (&3 / &2 * log x - &1) /\
    &7 / &5 * &2 / &3 <= sqrt x * log x`
  MP_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[SQRT_POS_LE; REAL_POS];
      REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC];
    ASM_REAL_ARITH_TAC]);;

let VON_KOCH_PI = prove
 (`?C. !x. &2 <= x
           ==> abs(&(CARD {p | prime p /\ &p <= x}) -
                   real_integral (real_interval[&2,x]) (\t. inv(log t)))
               <= C * sqrt x * log x`,
  X_CHOOSE_TAC `C:real` VON_KOCH_THETA THEN EXISTS_TAC `&4 * C + &4` THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC VK_PI_OF_THETA THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The classical weaker form, with the exponent 1/2 + e for every e > 0.     *)
(*                                                                           *)
(* VK_LOG_POW_2_LE_RPOW: log x = (2 / e) log(x^(e/2)) < (2 / e) x^(e/2), so  *)
(* that log(x)^2 <= (2 / e)^2 x^e for x >= 1.                                *)
(* RH_PSI_ERROR_POWER: with the constant C of VON_KOCH_PSI the constant is   *)
(* abs(C) (2 / e)^2, and sqrt(x) x^e = x^(1/2 + e).                          *)
(* ------------------------------------------------------------------------- *)

let VK_LOG_POW_2_LE_RPOW = prove
 (`!e x. &0 < e /\ &1 <= x ==> log x pow 2 <= (&2 / e) pow 2 * x rpow e`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `x rpow e = (x rpow (e / &2)) pow 2` SUBST1_TAC THENL
   [REWRITE_TAC[REAL_POW_2] THEN ASM_SIMP_TAC[GSYM RPOW_ADD] THEN
    AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_POW_MUL] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
  ASM_SIMP_TAC[LOG_POS] THEN
  MP_TAC(SPEC `x rpow (e / &2)` LOG_LT_X) THEN
  ASM_SIMP_TAC[RPOW_POS_LT; LOG_RPOW] THEN
  ASM_SMT_TAC[REAL_LE_RDIV_EQ; REAL_HALF;
              REAL_FIELD `&0 < e ==> &2 / e * y = y / (e / &2)`]);;

let RH_PSI_ERROR_POWER = prove
 (`!e. &0 < e
       ==> ?C. !x. &2 <= x
                   ==> abs(sum {n | 1 <= n /\ &n <= x} mangoldt - x)
                       <= C * x rpow (&1 / &2 + e)`,
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  X_CHOOSE_TAC `C:real` VON_KOCH_PSI THEN
  EXISTS_TAC `abs C * (&2 / e) pow 2` THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < x /\ &0 <= x /\ &1 <= x` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:real`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  ASM_SIMP_TAC[RPOW_ADD; RPOW_SQRT] THEN
  TRANS_TAC REAL_LE_TRANS `abs C * sqrt x * log x pow 2` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC[REAL_ABS_LE; REAL_LE_MUL; SQRT_POS_LE; REAL_LE_POW_2];
    REWRITE_TAC[REAL_ARITH `(a * k) * s * r = a * s * k * r`] THEN
    REPEAT(MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[REAL_ABS_POS; SQRT_POS_LE; VK_LOG_POW_2_LE_RPOW]]);;

(* ------------------------------------------------------------------------- *)
(* VK_PSI_NUM, VK_THETA_NUM, VK_PI_NUM: the first three statements at the    *)
(* natural numbers n >= 2, in the forms in which HOL Light writes psi(n) and *)
(* pi(n): sum(1..n) mangoldt and CARD {p | prime p /\ p <= n}.               *)
(* ------------------------------------------------------------------------- *)

let VK_PSI_NUM = prove
 (`?C. !n. 2 <= n
           ==> abs(sum(1..n) mangoldt - &n) <= C * sqrt(&n) * log(&n) pow 2`,
  X_CHOOSE_TAC `C:real` VON_KOCH_PSI THEN EXISTS_TAC `C:real` THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `&n`) THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_LE; GSYM numseg]);;

let VK_THETA_NUM = prove
 (`?C. !n. 2 <= n
           ==> abs(sum {p | prime p /\ p <= n} (\p. log(&p)) - &n)
               <= C * sqrt(&n) * log(&n) pow 2`,
  X_CHOOSE_TAC `C:real` VON_KOCH_THETA THEN EXISTS_TAC `C:real` THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `&n`) THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_LE]);;

let VK_PI_NUM = prove
 (`?C. !n. 2 <= n
           ==> abs(&(CARD {p | prime p /\ p <= n}) -
                   real_integral (real_interval[&2,&n]) (\t. inv(log t)))
               <= C * sqrt(&n) * log(&n)`,
  X_CHOOSE_TAC `C:real` VON_KOCH_PI THEN EXISTS_TAC `C:real` THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `&n`) THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_LE]);;

prioritize_real();;
prioritize_num();;
