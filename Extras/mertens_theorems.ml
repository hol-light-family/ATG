(* ========================================================================= *)
(* Mertens's theorems with the error term of the Riemann hypothesis.         *)
(*                                                                           *)
(*   RH_MERTENS_RECIP                                                        *)
(*     |- ?M C. !x. &2 <= x                                                  *)
(*                  ==> abs(sum {p | prime p /\ &p <= x} (\p. inv(&p)) -     *)
(*                          log(log x) - M)                                  *)
(*                      <= C * log x / sqrt x                                *)
(*   RH_MERTENS_PRODUCT                                                      *)
(*     |- ?c C. &0 < c /\                                                    *)
(*              !x. &2 <= x                                                  *)
(*                  ==> abs(product {p | prime p /\ &p <= x}                 *)
(*                                  (\p. &1 - inv(&p)) * log x - c)          *)
(*                      <= C * log x / sqrt x                                *)
(*   RH_MERTENS_FIRST                                                        *)
(*     |- ?E C. !x. &2 <= x                                                  *)
(*                  ==> abs(sum {p | prime p /\ &p <= x}                     *)
(*                              (\p. log(&p) / &p) - log x - E)              *)
(*                      <= C * log x pow 2 / sqrt x                          *)
(*                                                                           *)
(* In the usual notation, for real x >= 2 and with p running over the primes *)
(* up to x:                                                                  *)
(*   the sum of 1/p         = log log x + M + O(log(x) / sqrt(x)),           *)
(*   the product of 1 - 1/p = c / log x + O(1 / sqrt(x)),                    *)
(*   the sum of log(p)/p    = log x + E + O(log(x)^2 / sqrt(x)),             *)
(* for constants M, c > 0 and E: the second, the third and the first theorem *)
(* of Mertens, in this order. F. Mertens proved in 1874 ("Ein Beitrag zur    *)
(* analytischen Zahlentheorie", Journal fuer die reine und angewandte        *)
(* Mathematik 78) that the sum of 1/p is log log x + M + O(1 / log x), that  *)
(* the product is c / log x + O(1 / log(x)^2) with c = exp(-gamma) for       *)
(* Euler's constant gamma, and that the sum of log(p)/p is log x + O(1). The *)
(* error terms above are those of the Riemann hypothesis: they follow by     *)
(* partial summation from von Koch's bound for theta(x), the sum of log p    *)
(* over the primes p <= x, and L. Schoenfeld gave them with explicit         *)
(* constants ("Sharper bounds for the Chebyshev functions theta(x) and       *)
(* psi(x). II", Mathematics of Computation 30 (1976)). The Riemann           *)
(* hypothesis is a theorem of this repository (RH_MAIN_RIEMANN_HYPOTHESIS,   *)
(* RH/riemann_hypothesis.ml), so the statements have no hypothesis; it       *)
(* enters through VON_KOCH_THETA of Extras/von_koch.ml and nowhere else.     *)
(* HOL Light has forms that do not use it: MERTENS_RECIP of Sieve/primes.ml  *)
(* is the first statement with 50 / log x on the right, MERTENS_PRODUCT_LOG  *)
(* there is about the logarithm of the product over an interval, and         *)
(* MERTENS_LIMIT of 100/pnt.ml says that the limit E exists. In the          *)
(* statements:                                                               *)
(*                                                                           *)
(* - x is a real number and & embeds the natural numbers in the reals. The   *)
(*   sums and the product are over the primes p <= x, a finite set           *)
(*   (FINITE_PRIMES_LE_REAL of Sieve/primes.ml).                             *)
(* - log is the natural logarithm. For x >= 2 the number log x is positive,  *)
(*   so log(log x) is the logarithm of a positive number.                    *)
(* - M, c and E are bound by quantifiers: the statements say that there are  *)
(*   such numbers and do not name them. M is Mertens's constant, and         *)
(*   c = exp(-gamma), which is the third theorem of Mertens:                 *)
(*   Extras/mertens_constant.ml proves this and states the second and the    *)
(*   third theorem with their constants named (RH_MERTENS_SECOND,            *)
(*   RH_MERTENS_THIRD), and the third without the hypothesis                 *)
(*   (MERTENS_THIRD).                                                        *)
(*                                                                           *)
(* The route. Write theta(t) = t + R(t). By VON_KOCH_THETA there is a C >= 0 *)
(* with abs(R(t)) <= C sqrt(t) log(t)^2 for t >= 2.                          *)
(* - Partial summation. Let f have the derivative f' and h the derivative f  *)
(*   on [x,y], and let T(t) be the sum of log(p) f(p) over the primes        *)
(*   p <= t. Then (RMT_PARTIAL_SUMMATION)                                    *)
(*     integral over [x,y] of R(t) f'(t)                                     *)
(*       = R(y) f(y) - R(x) f(x) - ((T(y) - T(x)) - (h(y) - h(x))).          *)
(*   This is Abel summation against the main term t (VK_PARTIAL_SUMMATION    *)
(*   of Extras/von_koch.ml, where the identity for pi(x) - Li(x) is another  *)
(*   case of it) for the sequence that is log p at the primes and 0          *)
(*   elsewhere, whose sums over (x,t] are theta(t) - theta(x)                *)
(*   (SUM_PRIMES_INTERVAL of Sieve/primes.ml).                               *)
(* - The variation. Let 2 <= x <= y and let G have the derivative G' on      *)
(*   [x,y], with                                                             *)
(*     abs(f(t)) sqrt(t) log(t)^2 <= G(t),                                   *)
(*     abs(f'(t)) sqrt(t) log(t)^2 <= -G'(t)                                 *)
(*   there. Then the integrand above is at most -C G'(t) in absolute value   *)
(*   and the integral at most C (G(x) - G(y)); the terms R(y) f(y) and       *)
(*   R(x) f(x) are at most C G(y) and C G(x). Hence (RMT_VARIATION)          *)
(*     abs((T(y) - h(y)) - (T(x) - h(x))) <= 2 C G(x).                       *)
(* - The sum of 1/p: f(t) = 1 / (t log t) and h(t) = log(log t), so that     *)
(*   T(t) is the sum of 1/p. Here f'(t) = -(1 + log t) / (t log t)^2, and    *)
(*   G(t) = (2 log t + 6) / sqrt(t) has G'(t) = -(1 + log t) / (t sqrt(t)).  *)
(*   As log x >= 2/3, G(x) <= 11 log(x) / sqrt(x) (RMT_RECIP_VARIATION).     *)
(* - The sum of log(p)/p: f(t) = 1/t and h = log. Here f'(t) = -1/t^2, and   *)
(*   G(t) = (2 log(t)^2 + 8 log t + 16) / sqrt(t) has                        *)
(*   G'(t) = -log(t)^2 / (t sqrt(t)); G(x) <= 50 log(x)^2 / sqrt(x)          *)
(*   (RMT_FIRST_VARIATION).                                                  *)
(* - The limits. A function whose values beyond x differ from its value at   *)
(*   x by at most d(x), where d takes arbitrarily small values, has a limit  *)
(*   l, and it differs from l by at most d(x) at every x (CAUCHY_RATE_LIMIT  *)
(*   of Sieve/sums.ml). Here d(x) = C log(x)^k / sqrt(x), which is small at  *)
(*   x = exp(l) for large l, as l^(k + 1) <= (2 k + 2)^(k + 1) sqrt(exp(l))  *)
(*   (LOG_POW_LE_SQRT of Sieve/nt.ml; RMT_SMALL). This gives                 *)
(*   RH_MERTENS_RECIP and RH_MERTENS_FIRST.                                  *)
(* - The product. For a prime p the number -log(1 - 1/p) - 1/p lies between  *)
(*   0 and 2/p^2 (LOG_ONE_MINUS_BOUNDS of Sieve/primes.ml), and the sum of   *)
(*   1/p^2 over the primes from x on is at most 3/x                          *)
(*   (SUM_PRIME_SQUARES_TAIL). So the sums of these numbers over the primes  *)
(*   p <= x vary by at most 6/x beyond x, and they have a limit, from which  *)
(*   they differ by at most 6/x (RMT_LOG_SERIES). With RH_MERTENS_RECIP, and *)
(*   as 1/x <= 2 log(x) / sqrt(x), the sum of -log(1 - 1/p) over the primes  *)
(*   p <= x is log log x + K + r(x) with constants K and C and               *)
(*   abs(r(x)) <= C log(x) / sqrt(x) (RMT_PRODUCT_LOG). The product is the   *)
(*   exponential of minus this sum, so                                       *)
(*     product * log x = exp(-K) exp(-r(x)),                                 *)
(*   and abs(exp(-r) - 1) <= exp(abs r) abs r (REAL_EXP_TAYLOR of            *)
(*   Sieve/nt.ml), where abs(r(x)) <= 2 abs C, as log x <= 2 sqrt(x). The    *)
(*   number c is exp(-K).                                                    *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   RMT_PARTIAL_SUMMATION   partial summation for theta(t) - t and a        *)
(*                           weight f, a case of VK_PARTIAL_SUMMATION        *)
(*   RMT_VARIATION           the variation of T(x) - h(x) is at most         *)
(*                           2 C G(x)                                        *)
(*   RMT_LOG_SQRT            what is used of log t and sqrt t for t >= 2     *)
(*   RMT_SMALL               log(x)^k / sqrt(x) takes arbitrarily small      *)
(*                           values                                          *)
(*   RMT_RECIP_VARIATION     the variation of the sum of 1/p minus           *)
(*                           log log x                                       *)
(*   RMT_LOG_SERIES          the sums of -log(1 - 1/p) - 1/p have a limit,   *)
(*                           with the error 6/x                              *)
(*   RMT_PRODUCT_LOG         the sum of -log(1 - 1/p) with the error         *)
(*                           C log(x) / sqrt(x)                              *)
(*   RMT_FIRST_VARIATION     the variation of the sum of log(p)/p minus      *)
(*                           log x                                           *)
(* and a tactic, RMT_WEIGHT_TAC, which proves the conditions of              *)
(* RMT_VARIATION for a weight that is given by a formula.                    *)
(*                                                                           *)
(* Needs: Extras/von_koch.ml (VON_KOCH_THETA, VK_PARTIAL_SUMMATION). Of HOL  *)
(* Light: Sieve/sums.ml (CAUCHY_RATE_LIMIT, HAS_REAL_INTEGRAL_ABS_BOUND),    *)
(* Sieve/primes.ml (SUM_PRIMES_INTERVAL, FINITE_PRIMES_LE_REAL,              *)
(* FINITE_PRIMES_LT, LOG_ONE_MINUS_BOUNDS, SUM_PRIME_SQUARES_TAIL),          *)
(* Sieve/nt.ml (LOG_2_LOWER, LOG_POW_LE_SQRT, REAL_EXP_TAYLOR,               *)
(* FINITE_NUM_INTERVAL), Multivariate/realanalysis.ml (the integral and the  *)
(* derivative of real functions, REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS,       *)
(* REAL_DIFF_TAC), Multivariate/transcendentals.ml (log, exp,                *)
(* REAL_EXP_SUM), Library/products.ml (PRODUCT_EQ) and Library/prime.ml      *)
(* (PRIME_GE_2). The load of Extras/von_koch.ml reads them all.              *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/von_koch.ml";;
type_invention_error := false;;
needs "Library/prime.ml";;
needs "Library/products.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Sieve/nt.ml";;
needs "Sieve/sums.ml";;
needs "Sieve/primes.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Partial summation against R(t) = theta(t) - t, where theta(t) is the sum  *)
(* of log p over the primes p <= t.                                          *)
(*                                                                           *)
(* RMT_PARTIAL_SUMMATION: let f have the derivative f' and h the derivative  *)
(* f on [x,y], and let T(t) be the sum of log(p) f(p) over the primes        *)
(* p <= t. Then                                                              *)
(*   integral over [x,y] of R(t) f'(t)                                       *)
(*     = R(y) f(y) - R(x) f(x) - ((T(y) - T(x)) - (h(y) - h(x))).            *)
(* It is VK_PARTIAL_SUMMATION for the sequence that is log p at the primes   *)
(* and 0 elsewhere, with the main term t (c = 1), A = theta and              *)
(* b = theta(x): the sums of the sequence over (x,t] are                     *)
(* theta(t) - theta(x), and the sum of its terms times f over (x,y] is       *)
(* T(y) - T(x) (SUM_PRIMES_INTERVAL, twice). The derivatives are taken at    *)
(* the points here, and within the interval there.                           *)
(*                                                                           *)
(* RMT_VARIATION: let 2 <= x <= y, and let G have the derivative G' on       *)
(* [x,y], with abs(f(t)) sqrt(t) log(t)^2 <= G(t) and                        *)
(* abs(f'(t)) sqrt(t) log(t)^2 <= -G'(t) there. Then                         *)
(*   abs((T(y) - h(y)) - (T(x) - h(x))) <= C G(x),                           *)
(* where C is twice the absolute value of the constant C0 of                 *)
(* VON_KOCH_THETA. For x <= t <= y and numbers a, b with                     *)
(* abs(a) sqrt(t) log(t)^2 <= b we have abs(R(t) a) <= abs(C0) b. With       *)
(* a = f'(t) this bounds the integrand of RMT_PARTIAL_SUMMATION by           *)
(* -abs(C0) G'(t), whose integral is abs(C0) (G(x) - G(y))                   *)
(* (HAS_REAL_INTEGRAL_ABS_BOUND); with a = f(y) and a = f(x) it bounds       *)
(* R(y) f(y) and R(x) f(x) by abs(C0) G(y) and abs(C0) G(x). In the sum of   *)
(* the three bounds G(y) cancels, and 2 abs(C0) G(x) is left.                *)
(* ------------------------------------------------------------------------- *)

let RMT_PARTIAL_SUMMATION = prove
 (`!f f' h x y.
        x <= y /\
        (!t. x <= t /\ t <= y
             ==> (f has_real_derivative f' t) (atreal t) /\
                 (h has_real_derivative f t) (atreal t))
        ==> ((\t. (sum {p | prime p /\ &p <= t} (\p. log(&p)) - t) * f' t)
             has_real_integral
             ((sum {p | prime p /\ &p <= y} (\p. log(&p)) - y) * f y -
              (sum {p | prime p /\ &p <= x} (\p. log(&p)) - x) * f x) -
             ((sum {p | prime p /\ &p <= y} (\p. log(&p) * f(&p)) -
               sum {p | prime p /\ &p <= x} (\p. log(&p) * f(&p))) -
              (h y - h x)))
            (real_interval[x,y])`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\n. if prime n then log(&n) else &0`;
    `\t. sum {p | prime p /\ &p <= t} (\p. log(&p))`;
    `sum {p | prime p /\ &p <= x} (\p. log(&p))`; `&1`; `f:real->real`;
    `f':real->real`; `h:real->real`; `x:real`; `y:real`]
   VK_PARTIAL_SUMMATION) THEN
  ASM_SIMP_TAC[IN_REAL_INTERVAL; HAS_REAL_DERIVATIVE_ATREAL_WITHIN;
               SUM_PRIMES_INTERVAL; REAL_MUL_LID; MESON[REAL_MUL_LZERO]
                `(if p then a else &0) * b = if p then a * b else &0`]);;

let RMT_VARIATION = prove
 (`?C. &0 <= C /\
       !f f' h G G' x y.
        &2 <= x /\ x <= y /\
        (!t. x <= t /\ t <= y
             ==> (f has_real_derivative f' t) (atreal t) /\
                 (h has_real_derivative f t) (atreal t) /\
                 (G has_real_derivative G' t) (atreal t) /\
                 abs(f t) * sqrt t * log t pow 2 <= G t /\
                 abs(f' t) * sqrt t * log t pow 2 <= --(G' t))
        ==> abs((sum {p | prime p /\ &p <= y} (\p. log(&p) * f(&p)) - h y) -
                (sum {p | prime p /\ &p <= x} (\p. log(&p) * f(&p)) - h x))
            <= C * G x`,
  X_CHOOSE_TAC `C:real` VON_KOCH_THETA THEN EXISTS_TAC `&2 * abs C` THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; REPEAT STRIP_TAC] THEN
  SUBGOAL_THEN
   `!t a b. x <= t /\ t <= y /\ abs a * sqrt t * log t pow 2 <= b
            ==> abs((sum {p | prime p /\ &p <= t} (\p. log(&p)) - t) * a)
                <= abs C * b`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_ABS_MUL] THEN
    TRANS_TAC REAL_LE_TRANS `(abs C * sqrt t * log t pow 2) * abs a` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      TRANS_TAC REAL_LE_TRANS `C * sqrt t * log t pow 2` THEN CONJ_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_LE] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
      MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_ARITH `(c * s * l) * a = c * a * s * l`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:real->real`; `f':real->real`; `h:real->real`;
                 `x:real`; `y:real`] RMT_PARTIAL_SUMMATION) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`\t. abs C * --(G':real->real) t`;
    `abs C * --((G:real->real) y - G x)`] o
   MATCH_MP (REWRITE_RULE[IMP_CONJ] HAS_REAL_INTEGRAL_ABS_BOUND)) THEN
  REWRITE_TAC[IN_REAL_INTERVAL] THEN ANTS_TAC THENL
   [MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL THEN
    MATCH_MP_TAC HAS_REAL_INTEGRAL_NEG THEN
    MATCH_MP_TAC REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS THEN
    ASM_SIMP_TAC[IN_REAL_INTERVAL; HAS_REAL_DERIVATIVE_ATREAL_WITHIN];
    ALL_TAC] THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPECL [`x:real`; `(f:real->real) x`; `(G:real->real) x`] th) THEN
    MP_TAC(SPECL [`y:real`; `(f:real->real) y`; `(G:real->real) y`] th)) THEN
  ASM_SIMP_TAC[REAL_LE_REFL] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Two elementary lemmas.                                                    *)
(*                                                                           *)
(* RMT_LOG_SQRT: for t >= 2, log t >= log 2 >= 2/3 (LOG_2_LOWER),            *)
(* log t <= 2 sqrt(t) (LOG_POW_LE_SQRT with the exponent 1), sqrt(t) >= 1,   *)
(* and sqrt(t)^2 = t.                                                        *)
(* RMT_SMALL: for every natural number k, real number C and e > 0 there is   *)
(* an x >= 2 with C log(x)^k / sqrt(x) < e. Put K = (2 (k + 1))^(k + 1),     *)
(* l = abs(C) K / e + 1 and x = exp(l), so that log x = l >= 1 and           *)
(* x >= 1 + l >= 2. With s = sqrt(x), LOG_POW_LE_SQRT is l^k l <= K s, so    *)
(*   abs(C) l^k l <= abs(C) K s < abs(C) K s + e s = (e s) l,                *)
(* that is, abs(C) l^k / s < e.                                              *)
(* ------------------------------------------------------------------------- *)

let RMT_LOG_SQRT = prove
 (`!t. &2 <= t
       ==> &0 < t /\ &0 < log t /\ &2 / &3 <= log t /\
           log t <= &2 * sqrt t /\ &0 < sqrt t /\ &1 <= sqrt t /\
           sqrt t pow 2 = t`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`&2`; `t:real`] LOG_MONO_LE_IMP) THEN
  MP_TAC(SPECL [`1`; `t:real`] LOG_POW_LE_SQRT) THEN
  MP_TAC(SPECL [`&1`; `t:real`] REAL_LE_RSQRT) THEN
  MP_TAC(SPEC `t:real` SQRT_POW_2) THEN MP_TAC LOG_2_LOWER THEN
  REWRITE_TAC[REAL_POW_1; REAL_MUL_RID; REAL_POW_ONE] THEN
  ASM_REAL_ARITH_TAC);;

let RMT_SMALL = prove
 (`!k C e. &0 < e ==> ?x. &2 <= x /\ C * log x pow k / sqrt x < e`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `K = (&2 * &(k + 1)) pow (k + 1)` THEN
  ABBREV_TAC `l = abs C * K / e + &1` THEN EXISTS_TAC `exp l` THEN
  SUBGOAL_THEN `&0 <= K` ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN MATCH_MP_TAC REAL_POW_LE THEN
    REWRITE_TAC[REAL_OF_NUM_MUL; REAL_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= l` ASSUME_TAC THENL
   [EXPAND_TAC "l" THEN
    ASM_SIMP_TAC[REAL_LE_ADDL; REAL_LE_MUL; REAL_ABS_POS; REAL_LE_DIV;
                 REAL_LT_IMP_LE];
    ALL_TAC] THEN
  MP_TAC(SPEC `l:real` REAL_EXP_LE_X) THEN DISCH_TAC THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`k + 1`; `exp l`] LOG_POW_LE_SQRT) THEN
  ASM_REWRITE_TAC[LOG_EXP; REAL_POW_ADD; REAL_POW_1] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `&0 < sqrt(exp l)` MP_TAC THENL
   [SIMP_TAC[SQRT_POS_LT; REAL_EXP_POS_LT]; ALL_TAC] THEN
  ABBREV_TAC `s = sqrt(exp l)` THEN DISCH_TAC THEN
  SUBGOAL_THEN `abs C * l pow k * l < (e * s) * l` MP_TAC THENL
   [TRANS_TAC REAL_LET_TRANS `abs C * K * s` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS];
      SUBGOAL_THEN `(e * s) * l = abs C * K * s + e * s` SUBST1_TAC THENL
       [EXPAND_TAC "l" THEN UNDISCH_TAC `&0 < e` THEN CONV_TAC REAL_FIELD;
        MATCH_MP_TAC(REAL_ARITH `&0 < y ==> x < x + y`) THEN
        ASM_SIMP_TAC[REAL_LT_MUL]]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_MUL_ASSOC; REAL_LT_RMUL_EQ; REAL_LT_LDIV_EQ;
               REAL_ARITH `&1 <= l ==> &0 < l`;
               REAL_ARITH `C * p / s = (C * p) / s`] THEN
  MATCH_MP_TAC(REAL_ARITH `a <= b ==> b < c ==> a < c`) THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_LE] THEN
  MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* RMT_WEIGHT_TAC e: a tactic for the conditions of RMT_VARIATION on a       *)
(* weight, when f, f', h, G and G' are given by formulas in t, log t and     *)
(* sqrt(t) and G(t) is a quotient N / sqrt(t). It is applied to the goal     *)
(* that the five conditions hold for every t with x <= t <= y, where         *)
(* 2 <= x is an assumption. The three derivatives are computed by            *)
(* REAL_DIFF_TAC, the absolute values are removed (the weights here are      *)
(* quotients of products of t, log t and 1 + log t, which are positive by    *)
(* RMT_LOG_SQRT), and everything is written in s = sqrt(t) and l = log t,    *)
(* where t = s^2. Then the three derivatives and the last condition,         *)
(* abs(f'(t)) sqrt(t) log(t)^2 <= -G'(t), which holds with equality, are     *)
(* identities of rational functions in s and l (REAL_FIELD). The fourth      *)
(* condition, abs(f(t)) sqrt(t) log(t)^2 <= N / s, is multiplied by s: its   *)
(* left side is then equal to the term e, written in l and given as the      *)
(* argument (one more such identity), and e <= N is linear arithmetic from   *)
(* 0 < l and 0 <= l^2.                                                       *)
(* ------------------------------------------------------------------------- *)

let RMT_WEIGHT_TAC e =
  X_GEN_TAC `t:real` THEN STRIP_TAC THEN
  MP_TAC(SPEC `t:real` RMT_LOG_SQRT) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  REPEAT CONJ_TAC THEN TRY REAL_DIFF_TAC THEN
  ASM_SIMP_TAC[REAL_ENTIRE; REAL_LT_IMP_NZ; REAL_ABS_INV; REAL_ABS_MUL;
               REAL_ABS_POW; REAL_ABS_DIV; REAL_ABS_NEG;
               REAL_ARITH `&0 < x ==> abs x = x`;
               REAL_ARITH `&0 < x ==> abs(&1 + x) = &1 + x`] THEN
  ABBREV_TAC `s = sqrt t` THEN ABBREV_TAC `l = log t` THEN
  UNDISCH_THEN `s pow 2 = t` (SUBST_ALL_TAC o SYM) THENL
   [ALL_TAC; ALL_TAC; ALL_TAC;
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
    W(fun (_,w) -> SUBGOAL_THEN (mk_eq(lhand w,e)) SUBST1_TAC) THENL
     [ALL_TAC; MP_TAC(SPEC `l:real` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_EQ_IMP_LE] THEN
  UNDISCH_TAC `&0 < l` THEN UNDISCH_TAC `&0 < s` THEN CONV_TAC REAL_FIELD;;

(* ------------------------------------------------------------------------- *)
(* The sum of 1/p over the primes p <= x.                                    *)
(*                                                                           *)
(* RMT_RECIP_VARIATION: RMT_VARIATION for f(t) = 1 / (t log t), with         *)
(*   f'(t) = -(1 + log t) / (t log t)^2,   h(t) = log(log t),                *)
(*   G(t) = (2 log t + 6) / sqrt(t),   G'(t) = -(1 + log t) / (t sqrt(t)).   *)
(* The sum of log(p) f(p) is the sum of 1/p. The conditions of               *)
(* RMT_VARIATION are proved by RMT_WEIGHT_TAC with the term l: in            *)
(* s = sqrt(t) and l = log t, where t = s^2,                                 *)
(*   abs(f(t)) sqrt(t) log(t)^2 = l / s <= (2 l + 6) / s = G(t),             *)
(* and abs(f'(t)) sqrt(t) log(t)^2 = (1 + l) / s^3 = -G'(t). Last,           *)
(* G(x) <= 11 log(x) / sqrt(x), as 6 <= 9 log x.                             *)
(* RH_MERTENS_RECIP: CAUCHY_RATE_LIMIT for the sum of 1/p minus log log x on *)
(* [2,infinity), with d(x) = C log(x) / sqrt(x) for the constant C of        *)
(* RMT_RECIP_VARIATION; d takes arbitrarily small values by RMT_SMALL.       *)
(* ------------------------------------------------------------------------- *)

let RMT_RECIP_VARIATION = prove
 (`?C. !x y. &2 <= x /\ x <= y
             ==> abs((sum {p | prime p /\ &p <= y} (\p. inv(&p)) -
                      log(log y)) -
                     (sum {p | prime p /\ &p <= x} (\p. inv(&p)) -
                      log(log x)))
                 <= C * log x / sqrt x`,
  X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC RMT_VARIATION THEN
  EXISTS_TAC `&11 * C` THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`\t. inv(t * log t)`; `\t. --(&1 + log t) / (t * log t) pow 2`;
    `\t. log(log t)`; `\t. (&2 * log t + &6) / sqrt t`;
    `\t. --(&1 + log t) / (t * sqrt t)`; `x:real`; `y:real`]) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!z. sum {p | prime p /\ &p <= z} (\p. log(&p) * inv(&p * log(&p))) =
        sum {p | prime p /\ &p <= z} (\p. inv(&p))`
   (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    SMT_TAC[LOG_POS_LT; PRIME_GE_2; REAL_OF_NUM_LE;
            REAL_FIELD `&0 < l ==> l * inv(p * l) = inv p`];
    ALL_TAC] THEN
  ANTS_TAC THENL [RMT_WEIGHT_TAC `l:real`; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  MP_TAC(SPEC `x:real` RMT_LOG_SQRT) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[REAL_ARITH `(&11 * C) * l / s = C * (&11 * l) / s`] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN
  ASM_REAL_ARITH_TAC);;

let RH_MERTENS_RECIP = prove
 (`?M C. !x. &2 <= x
             ==> abs(sum {p | prime p /\ &p <= x} (\p. inv(&p)) -
                     log(log x) - M)
                 <= C * log x / sqrt x`,
  X_CHOOSE_TAC `C:real` RMT_RECIP_VARIATION THEN
  ONCE_REWRITE_TAC[SWAP_EXISTS_THM] THEN EXISTS_TAC `C:real` THEN
  MP_TAC(ISPECL
   [`\x. sum {p | prime p /\ &p <= x} (\p. inv(&p)) - log(log x)`;
    `\x. C * log x / sqrt x`; `&2`] CAUCHY_RATE_LIMIT) THEN
  ASM_REWRITE_TAC[REWRITE_RULE[REAL_POW_1] (SPEC `1` RMT_SMALL)]);;

(* ------------------------------------------------------------------------- *)
(* The product of 1 - 1/p over the primes p <= x.                            *)
(*                                                                           *)
(* RMT_LOG_SERIES: the sums of -log(1 - 1/p) - 1/p over the primes p <= x    *)
(* have a limit, from which they differ by at most 6/x. For a prime p the    *)
(* term lies between 0 and 2/p^2 (LOG_ONE_MINUS_BOUNDS at 1/p <= 1/2). For   *)
(* 2 <= x <= y the difference of the sums at y and at x is the sum of the    *)
(* terms over the primes in (x,y] (SUM_PRIMES_INTERVAL): it is not           *)
(* negative, and at most twice the sum of 1/p^2 over the primes in           *)
(* [x,y + 1), which is at most 3/x (SUM_PRIME_SQUARES_TAIL). 6/x is small    *)
(* at x = 6/e + 2: CAUCHY_RATE_LIMIT.                                        *)
(* RMT_PRODUCT_LOG: the sum of -log(1 - 1/p) over the primes p <= x is       *)
(* log log x + K + r(x) with abs(r(x)) <= C log(x) / sqrt(x). It is the sum  *)
(* of 1/p and of the sum of RMT_LOG_SERIES; with the constants M, A of       *)
(* RH_MERTENS_RECIP and G, B of RMT_LOG_SERIES, K = M + G and                *)
(* C = abs A + 2 abs B, as 1/x = (1 / sqrt(x))^2 <= 2 log(x) / sqrt(x).      *)
(* RH_MERTENS_PRODUCT: the product is the exponential of minus the sum of    *)
(* RMT_PRODUCT_LOG (REAL_EXP_SUM), so with r = r(x) as there                 *)
(*   product * log x - exp(-K) = exp(-K) (exp(-r) - 1),                      *)
(* and abs(exp(-r) - 1) <= exp(abs r) abs r by REAL_EXP_TAYLOR with one      *)
(* term. As log x <= 2 sqrt(x), abs r <= 2 abs C, so the constants           *)
(* c = exp(-K) and exp(-K) exp(2 abs C) abs C serve.                         *)
(* ------------------------------------------------------------------------- *)

let RMT_LOG_SERIES = prove
 (`?G C. !x. &2 <= x
             ==> abs(sum {p | prime p /\ &p <= x}
                         (\p. --log(&1 - inv(&p)) - inv(&p)) - G) <= C / x`,
  MP_TAC(ISPECL
   [`\x. sum {p | prime p /\ &p <= x} (\p. --log(&1 - inv(&p)) - inv(&p))`;
    `\x. &6 / x`; `&2`] CAUCHY_RATE_LIMIT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `!p. prime p
            ==> &0 <= --log(&1 - inv(&p)) - inv(&p) /\
                --log(&1 - inv(&p)) - inv(&p) <= &2 * inv(&p pow 2)`
      ASSUME_TAC THENL
       [X_GEN_TAC `p:num` THEN DISCH_THEN(MP_TAC o MATCH_MP PRIME_GE_2) THEN
        REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN DISCH_TAC THEN
        MP_TAC(SPEC `inv(&p)` LOG_ONE_MINUS_BOUNDS) THEN
        REWRITE_TAC[REAL_POW_INV; REAL_LE_INV_EQ; REAL_POS] THEN
        ANTS_TAC THENL
         [MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC;
          REAL_ARITH_TAC];
        ALL_TAC] THEN
      ASM_SIMP_TAC[GSYM SUM_PRIMES_INTERVAL; GSYM SUM_RESTRICT_SET] THEN
      MATCH_MP_TAC(REAL_ARITH
       `!q. &0 <= s /\ s <= &2 * q /\ q <= &3 / x ==> abs s <= &6 / x`) THEN
      EXISTS_TAC
       `sum {p | prime p /\ x <= &p /\ &p < y + &1} (\p. inv(&p pow 2))` THEN
      ASM_SIMP_TAC[SUM_PRIME_SQUARES_TAIL; GSYM SUM_LMUL] THEN CONJ_TAC THENL
       [MATCH_MP_TAC SUM_POS_LE THEN ASM_SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
      MATCH_MP_TAC SUM_LE_INCLUDED THEN EXISTS_TAC `\p:num. p` THEN
      SIMP_TAC[FINITE_RESTRICT; FINITE_NUM_INTERVAL; REAL_LE_MUL;
               REAL_LE_INV_EQ; REAL_POW_LE; REAL_POS] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `{p | prime p /\ &p < y + &1}` THEN
        REWRITE_TAC[FINITE_PRIMES_LT] THEN SET_TAC[];
        X_GEN_TAC `p:num` THEN STRIP_TAC THEN EXISTS_TAC `p:num` THEN
        ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC];
      X_GEN_TAC `e:real` THEN DISCH_TAC THEN EXISTS_TAC `&6 / e + &2` THEN
      SUBGOAL_THEN `&0 < &6 / e` ASSUME_TAC THENL
       [ASM_SIMP_TAC[REAL_LT_DIV; REAL_ARITH `&0 < &6`]; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LT_LDIV_EQ; REAL_ARITH `&0 < a ==> &0 < a + &2`] THEN
      ASM_SIMP_TAC[REAL_FIELD
       `&0 < e ==> e * (&6 / e + &2) = &6 + &2 * e`] THEN
      ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN DISCH_TAC THEN
    EXISTS_TAC `&6` THEN ASM_REWRITE_TAC[]]);;

let RMT_PRODUCT_LOG = prove
 (`?K C. !x. &2 <= x
             ==> abs(sum {p | prime p /\ &p <= x} (\p. --log(&1 - inv(&p))) -
                     log(log x) - K)
                 <= C * log x / sqrt x`,
  X_CHOOSE_THEN `M:real` (X_CHOOSE_TAC `A:real`) RH_MERTENS_RECIP THEN
  X_CHOOSE_THEN `G:real` (X_CHOOSE_TAC `B:real`) RMT_LOG_SERIES THEN
  MAP_EVERY EXISTS_TAC [`M + G:real`; `abs A + &2 * abs B`] THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `x:real`)) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `x:real` RMT_LOG_SQRT) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `sum {p | prime p /\ &p <= x} (\p. --log(&1 - inv(&p))) =
    sum {p | prime p /\ &p <= x} (\p. inv(&p)) +
    sum {p | prime p /\ &p <= x} (\p. --log(&1 - inv(&p)) - inv(&p))`
  SUBST1_TAC THENL
   [SIMP_TAC[GSYM SUM_ADD; FINITE_PRIMES_LE_REAL] THEN
    REWRITE_TAC[REAL_ARITH `a + (b - a) = b:real`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `A * log x / sqrt x <= abs A * log x / sqrt x /\
    B / x <= abs B * &2 * log x / sqrt x`
  MP_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC[REAL_ABS_LE; REAL_LE_DIV; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `abs B * inv x` THEN CONJ_TAC THENL
   [REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC[REAL_ABS_LE; REAL_LE_INV_EQ; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
  SUBGOAL_THEN `inv x = inv(sqrt x) * inv(sqrt x)` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[GSYM REAL_INV_MUL; GSYM REAL_POW_2]; ALL_TAC] THEN
  REWRITE_TAC[real_div; REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN
  MP_TAC(SPEC `sqrt x` REAL_INV_LE_1) THEN ASM_REAL_ARITH_TAC);;

let RH_MERTENS_PRODUCT = prove
 (`?c C. &0 < c /\
         !x. &2 <= x
             ==> abs(product {p | prime p /\ &p <= x} (\p. &1 - inv(&p)) *
                     log x - c)
                 <= C * log x / sqrt x`,
  X_CHOOSE_THEN `K:real` (X_CHOOSE_TAC `C:real`) RMT_PRODUCT_LOG THEN
  MAP_EVERY EXISTS_TAC
   [`exp(--K)`; `exp(--K) * exp(&2 * abs C) * abs C`] THEN
  REWRITE_TAC[REAL_EXP_POS_LT] THEN X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:real`) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `x:real` RMT_LOG_SQRT) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `product {p | prime p /\ &p <= x} (\p. &1 - inv(&p)) =
    exp(--sum {p | prime p /\ &p <= x} (\p. --log(&1 - inv(&p))))`
  SUBST1_TAC THENL
   [SIMP_TAC[GSYM SUM_NEG; REAL_NEG_NEG; REAL_EXP_SUM;
             FINITE_PRIMES_LE_REAL] THEN
    MATCH_MP_TAC PRODUCT_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC EXP_LOG THEN REWRITE_TAC[REAL_SUB_LT] THEN
    MATCH_MP_TAC REAL_INV_LT_1 THEN REWRITE_TAC[REAL_OF_NUM_LT] THEN
    ASM_SIMP_TAC[PRIME_GE_2; ARITH_RULE `2 <= p ==> 1 < p`];
    ALL_TAC] THEN
  ABBREV_TAC
   `r = sum {p | prime p /\ &p <= x} (\p. --log(&1 - inv(&p))) -
        log(log x) - K` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `exp(--sum {p | prime p /\ &p <= x} (\p. --log(&1 - inv(&p)))) * log x -
    exp(--K) =
    exp(--K) * (exp(--r) - &1)`
  SUBST1_TAC THENL
   [EXPAND_TAC "r" THEN
    REWRITE_TAC[REAL_ARITH `--(S - l - K) = --S + l + K`; REAL_EXP_ADD] THEN
    ASM_SIMP_TAC[EXP_LOG] THEN MP_TAC(SPEC `K:real` REAL_EXP_NEG_MUL2) THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_EXP; GSYM REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
  TRANS_TAC REAL_LE_TRANS `exp(abs(--r)) * abs(--r)` THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`0`; `--r:real`] REAL_EXP_TAYLOR) THEN
    REWRITE_TAC[SUM_SING_NUMSEG; real_pow; FACT; REAL_DIV_1; ADD_CLAUSES;
                REAL_POW_1];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_NEG] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
  REWRITE_TAC[REAL_EXP_POS_LE; REAL_ABS_POS; REAL_EXP_MONO_LE] THEN
  SUBGOAL_THEN
   `C * log x / sqrt x <= abs C * log x / sqrt x /\
    abs C * log x / sqrt x <= abs C * &2`
  MP_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC[REAL_ABS_LE; REAL_LE_DIV; REAL_LT_IMP_LE];
    MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_ABS_POS; REAL_LE_LDIV_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* The sum of log(p)/p over the primes p <= x.                               *)
(*                                                                           *)
(* RMT_FIRST_VARIATION: RMT_VARIATION for f(t) = 1/t, with                   *)
(*   f'(t) = -1/t^2,   h(t) = log t,                                         *)
(*   G(t) = (2 log(t)^2 + 8 log t + 16) / sqrt(t),                           *)
(*   G'(t) = -log(t)^2 / (t sqrt(t)).                                        *)
(* The conditions of RMT_VARIATION are proved by RMT_WEIGHT_TAC with the     *)
(* term l^2: in s = sqrt(t) and l = log t, where t = s^2,                    *)
(*   abs(f(t)) sqrt(t) log(t)^2 = l^2 / s <= G(t),                           *)
(* and abs(f'(t)) sqrt(t) log(t)^2 = l^2 / s^3 = -G'(t). Last,               *)
(* G(x) <= 50 log(x)^2 / sqrt(x): with l = log x >= 2/3,                     *)
(*   50 l^2 - (2 l^2 + 8 l + 16) = 8 (3 l - 2) (2 l + 1) >= 0.               *)
(* RH_MERTENS_FIRST: CAUCHY_RATE_LIMIT for the sum of log(p)/p minus log x   *)
(* on [2,infinity), with d(x) = C log(x)^2 / sqrt(x) for the constant C of   *)
(* RMT_FIRST_VARIATION; d takes arbitrarily small values by RMT_SMALL.       *)
(* ------------------------------------------------------------------------- *)

let RMT_FIRST_VARIATION = prove
 (`?C. !x y. &2 <= x /\ x <= y
             ==> abs((sum {p | prime p /\ &p <= y} (\p. log(&p) / &p) -
                      log y) -
                     (sum {p | prime p /\ &p <= x} (\p. log(&p) / &p) -
                      log x))
                 <= C * log x pow 2 / sqrt x`,
  X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC RMT_VARIATION THEN
  EXISTS_TAC `&50 * C` THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`\t:real. inv t`; `\t. --inv(t pow 2)`; `\t. log t`;
    `\t. (&2 * log t pow 2 + &8 * log t + &16) / sqrt t`;
    `\t. --(log t pow 2) / (t * sqrt t)`; `x:real`; `y:real`]) THEN
  ASM_REWRITE_TAC[GSYM real_div] THEN
  ANTS_TAC THENL [RMT_WEIGHT_TAC `l pow 2`; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  MP_TAC(SPEC `x:real` RMT_LOG_SQRT) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[REAL_ARITH `(&50 * C) * l / s = C * (&50 * l) / s`] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN
  MATCH_MP_TAC(REAL_ARITH
   `&0 <= (&3 * l - &2) * (&2 * l + &1)
    ==> &2 * l pow 2 + &8 * l + &16 <= &50 * l pow 2`) THEN
  MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC);;

let RH_MERTENS_FIRST = prove
 (`?E C. !x. &2 <= x
             ==> abs(sum {p | prime p /\ &p <= x} (\p. log(&p) / &p) -
                     log x - E)
                 <= C * log x pow 2 / sqrt x`,
  X_CHOOSE_TAC `C:real` RMT_FIRST_VARIATION THEN
  ONCE_REWRITE_TAC[SWAP_EXISTS_THM] THEN EXISTS_TAC `C:real` THEN
  MP_TAC(ISPECL
   [`\x. sum {p | prime p /\ &p <= x} (\p. log(&p) / &p) - log x`;
    `\x. C * log x pow 2 / sqrt x`; `&2`] CAUCHY_RATE_LIMIT) THEN
  ASM_REWRITE_TAC[RMT_SMALL]);;

prioritize_real();;
prioritize_num();;
