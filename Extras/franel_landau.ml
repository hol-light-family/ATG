(* ========================================================================= *)
(* The theorem of Franel and Landau on the Farey fractions: by the Riemann   *)
(* hypothesis the Farey fractions f_1 < ... < f_m of order n differ from the *)
(* equally spaced points k/m by O(n^(1/2 + e)) in the sum of the absolute    *)
(* values and by O(n^(e - 1)) in the sum of the squares, for every e > 0;    *)
(* and Franel's formula for the sum of the squares.                          *)
(*                                                                           *)
(*   FRANEL_LANDAU                                                           *)
(*     |- !e. &0 < e                                                         *)
(*            ==> ?C. !n.                                                    *)
(*                  1 <= n                                                   *)
(*                  ==> sum {&a / &q | 1 <= a /\ a <= q /\ q <= n}           *)
(*                          (\f. abs(f -                                     *)
(*                                   &(CARD {g | g IN {&a / &q | 1 <= a /\   *)
(*                                                     a <= q /\ q <= n} /\  *)
(*                                               g <= f}) /                  *)
(*                                   &(CARD {&a / &q | 1 <= a /\ a <= q /\   *)
(*                                                     q <= n})))            *)
(*                      <= C * &n rpow (&1 / &2 + e)                         *)
(*                                                                           *)
(*   FRANEL_SQUARES                                                          *)
(*     |- !e. &0 < e                                                         *)
(*            ==> ?C. !n.                                                    *)
(*                  1 <= n                                                   *)
(*                  ==> sum {&a / &q | 1 <= a /\ a <= q /\ q <= n}           *)
(*                          (\f. (f -                                        *)
(*                                &(CARD {g | g IN {&a / &q | 1 <= a /\      *)
(*                                                  a <= q /\ q <= n} /\     *)
(*                                            g <= f}) /                     *)
(*                                &(CARD {&a / &q | 1 <= a /\ a <= q /\      *)
(*                                                  q <= n})) pow 2)         *)
(*                      <= C * &n rpow (e - &1)                              *)
(*                                                                           *)
(*   FRANEL_FORMULA                                                          *)
(*     |- !n. 1 <= n                                                         *)
(*            ==> &(CARD {&a / &q | 1 <= a /\ a <= q /\ q <= n}) *           *)
(*                sum {&a / &q | 1 <= a /\ a <= q /\ q <= n}                 *)
(*                    (\f. (f -                                              *)
(*                          &(CARD {g | g IN {&a / &q | 1 <= a /\ a <= q /\  *)
(*                                                      q <= n} /\           *)
(*                                      g <= f}) /                           *)
(*                          &(CARD {&a / &q | 1 <= a /\ a <= q /\ q <= n}))  *)
(*                         pow 2) =                                          *)
(*                (sum (1..n)                                                *)
(*                     (\a. sum (1..n)                                       *)
(*                              (\b. sum (1..n DIV a) mobius *               *)
(*                                   sum (1..n DIV b) mobius *               *)
(*                                   &(gcd(a,b)) pow 2 / (&a * &b))) -       *)
(*                 &1) / &12                                                 *)
(*                                                                           *)
(* In the usual notation: the Farey fractions of order n are the rational    *)
(* numbers x with 0 < x <= 1 whose denominator is at most n (the Farey       *)
(* sequence of order n without its first term 0). Let f_1 < f_2 < ... < f_m  *)
(* be these numbers in their order, so that f_m = 1, and let                 *)
(*                                                                           *)
(*   d_k = f_k - k/m        (k = 1, ..., m),                                 *)
(*                                                                           *)
(* the difference between the k-th Farey fraction and the k-th of m equally  *)
(* spaced points of the same interval. The first statement, the form of      *)
(* Landau: for every e > 0 there is a constant C such that                   *)
(*                                                                           *)
(*   |d_1| + |d_2| + ... + |d_m| <= C n^(1/2 + e)        for all n >= 1.     *)
(*                                                                           *)
(* The second, the form of Franel: for every e > 0 there is a constant C     *)
(* such that                                                                 *)
(*                                                                           *)
(*   d_1^2 + d_2^2 + ... + d_m^2 <= C n^(e - 1)          for all n >= 1.     *)
(*                                                                           *)
(* (The number m is of the order n^2, so that the average of the |d_k| is    *)
(* O(n^(-3/2 + e)).) The third statement is Franel's formula: for n >= 1     *)
(*                                                                           *)
(*   m (d_1^2 + ... + d_m^2) = (S - 1) / 12,   where S is the sum over       *)
(*   a, b <= n of M([n/a]) M([n/b]) gcd(a,b)^2 / (a b).                      *)
(*                                                                           *)
(* Here M(y) = mu(1) + ... + mu(y) is the Mertens function, the sum of the   *)
(* Moebius function mu, and [n/a] is the integer part of n/a. For n = 5 the  *)
(* fractions are 1/5, 1/4, 1/3, 2/5, 1/2, 3/5, 2/3, 3/4, 4/5, 1 and the d_k  *)
(* are 1/10, 1/20, 1/30, 0, 0, 0, -1/30, -1/20, -1/10, 0; the sum of the     *)
(* |d_k| is 11/30, the sum of the d_k^2 is 49/1800, and S = 64/15:           *)
(* 10 * 49/1800 = (64/15 - 1) / 12.                                          *)
(*                                                                           *)
(* Franel's formula is an identity and uses no hypothesis at all. The two    *)
(* bounds follow from it with the bound M(y) = O(y^(1/2 + e)) for the        *)
(* Mertens function (MERTENS_FUNCTION_BOUND_NUM of                           *)
(* Extras/mertens_function.ml, with the sources there), a consequence of the *)
(* Riemann hypothesis, which is the theorem RH_MAIN_RIEMANN_HYPOTHESIS of    *)
(* RH/riemann_hypothesis.ml: the statements have no hypothesis. Each of the  *)
(* two bounds is in fact equivalent to the Riemann hypothesis; that          *)
(* direction is not proved here.                                             *)
(* The sources: J. Franel, "Les suites de Farey et le probleme des nombres   *)
(* premiers", and E. Landau, "Bemerkungen zu der vorstehenden Abhandlung von *)
(* Herrn Franel", Nachrichten von der Gesellschaft der Wissenschaften zu     *)
(* Goettingen, Mathematisch-Physikalische Klasse, 1924, 198-201 and 202-206; *)
(* H. M. Edwards, Riemann's zeta function, Academic Press, 1974, section     *)
(* 12.2.                                                                     *)
(*                                                                           *)
(* In the statements:                                                        *)
(*                                                                           *)
(* - {&a / &q | 1 <= a /\ a <= q /\ q <= n} is the set of the Farey          *)
(*   fractions of order n, as in Extras/farey_sums.ml: the real numbers a/q  *)
(*   with natural numbers 1 <= a <= q <= n (& embeds the natural numbers in  *)
(*   the real numbers; nothing is said of lowest terms, as a set has each of *)
(*   its numbers once). It is finite (FAREY_FINITE), it lies in the interval *)
(*   0 < x <= 1 (FAREY_RANGE), and it is empty for n = 0 only                *)
(*   (FAREY_NONEMPTY).                                                       *)
(* - sum s h is the sum of h over the finite set s, and CARD s is the number *)
(*   of the elements of s; so the CARD of the set of the Farey fractions is  *)
(*   m. No enumeration of the fractions is used: for a Farey fraction f,     *)
(*   CARD {g | g IN .. /\ g <= f} is the number of the Farey fractions       *)
(*   g <= f, that is, the k with f = f_k (the rank of f), and                *)
(*   f - &(CARD {g | ..}) / &(CARD ..) is d_k.                               *)
(* - 1..n is the set of the natural numbers from 1 to n; mobius              *)
(*   (Library/multiplicative.ml of HOL Light) is the Moebius function with   *)
(*   real values, so that sum (1..y) mobius is M(y); n DIV a is [n/a], and   *)
(*   gcd(a,b) is the greatest common divisor.                                *)
(* - x rpow y is x^y for real x > 0 and y (Multivariate/transcendentals.ml). *)
(*   The constant C depends on e only.                                       *)
(* - The hypothesis 1 <= n: for n = 0 there is no Farey fraction, and the    *)
(*   two sides of Franel's formula would be 0 and -1/12.                     *)
(*                                                                           *)
(* Franel's formula is an integral computed in two ways. The first way is a  *)
(* theorem on finite sets, and the bounds rest on an estimate of the double  *)
(* sum S with absolute values:                                               *)
(*                                                                           *)
(*   RANK_SQUARE_INTEGRAL                                                    *)
(*     |- !s. FINITE s /\ ~(s = {}) /\ (!x. x IN s ==> &0 <= x /\ x <= &1)   *)
(*            ==> ((\t. (&(CARD {x | x IN s /\ x <= t}) - &(CARD s) * t)     *)
(*                      pow 2)                                               *)
(*                 has_real_integral                                         *)
(*                 (&(CARD s) *                                              *)
(*                  sum s (\x. (x - &(CARD {y | y IN s /\ y <= x}) /         *)
(*                                  &(CARD s)) pow 2) +                      *)
(*                  sum s (\x. x) - &(CARD s) / &2 - &1 / &6))               *)
(*                (real_interval[&0,&1])                                     *)
(*                                                                           *)
(*   FRANEL_SUM_BOUND                                                        *)
(*     |- !e. &0 < e                                                         *)
(*            ==> ?C. !n.                                                    *)
(*                  1 <= n                                                   *)
(*                  ==> sum (1..n)                                           *)
(*                          (\a. sum (1..n)                                  *)
(*                                   (\b. abs(sum (1..n DIV a) mobius) *     *)
(*                                        abs(sum (1..n DIV b) mobius) *     *)
(*                                        &(gcd(a,b)) pow 2 / (&a * &b)))    *)
(*                      <= C * &n rpow (&1 + e)                              *)
(*                                                                           *)
(* In words: let s be a finite nonempty set of m real numbers in the         *)
(* interval [0,1]; for a real t let N(t) be the number of the x in s with    *)
(* x <= t, and let r(x) = N(x) be the rank of x in s. Then the integral over *)
(* [0,1] of (N(t) - m t)^2 is                                                *)
(*                                                                           *)
(*   m (the sum of the (x - r(x)/m)^2) + (the sum of the x) - m/2 - 1/6,     *)
(*                                                                           *)
(* the sums over the x in s. ((f has_real_integral i) (real_interval[&0,&1]) *)
(* says that f is integrable over [0,1] with the integral i:                 *)
(* Multivariate/realanalysis.ml of HOL Light.) And for every e > 0 the sum   *)
(* S' over a, b <= n of |M([n/a])| |M([n/b])| gcd(a,b)^2 / (a b) is at most  *)
(* C n^(1 + e), for all n >= 1.                                              *)
(*                                                                           *)
(* The route. Let c_k = M([n/k]), let N(t) be the number of the Farey        *)
(* fractions x <= t of order n, and E(t) = N(t) - m t. Franel's formula is   *)
(* the integral of E^2 over [0,1] in two ways.                               *)
(* - The first way, for any finite set s of m numbers in [0,1], with N and r *)
(*   as above. For every real c the integral over [0,1] of (N(t) - c t)^2 is *)
(*       (the sum over the x in s of c x^2 - 2 x r(x) + x)                   *)
(*       + m^2 - c m + c^2 / 3                                               *)
(*   (RANK_SQUARE_INTEGRAL_GEN). This is proved by an induction on s in      *)
(*   which a number z above all the numbers of s is adjoined                 *)
(*   (RANK_FINITE_INDUCT). Then N(t) grows by 1 for t >= z                   *)
(*   (RANK_COUNT_INSERT), where it was m: the integrand grows by             *)
(*   2 (m - c t) + 1 on [z,1], and its integral by                           *)
(*   (2 m + 1) (1 - z) - c (1 - z^2). The rank of z is m + 1 and the ranks   *)
(*   of the x in s are as before (RANK_SUM_INSERT), which changes the right  *)
(*   side by the same amount. By the same induction the sum of the r(x)^2 is *)
(*   1^2 + ... + m^2 = m (m + 1) (2 m + 1) / 6 (RANK_SQUARE_SUM). The two at *)
(*   c = m, for m >= 1, are RANK_SQUARE_INTEGRAL.                            *)
(* - For the Farey fractions the sum of the x is (m + 1) / 2                 *)
(*   (FAREY_SUM_FRACTIONS of Extras/farey_sums.ml), so that the integral of  *)
(*   E^2 is m (d_1^2 + ... + d_m^2) + 1/3.                                   *)
(* - The second way. For 0 <= t <= 1, E(t) is minus the sum over k <= n of   *)
(*   c_k {k t}, with {y} the fractional part of y (FAREY_COUNT of            *)
(*   Extras/farey_sums.ml). So E(t)^2 is the sum over a, b <= n of           *)
(*   c_a c_b {a t} {b t}. The integral over [0,1] of {a t} {b t} is          *)
(*   1/4 + gcd(a,b)^2 / (12 a b) (FRAC_PRODUCT_INTEGRAL of                   *)
(*   Extras/sawtooth_integral.ml), and the sum of the c_k is 1               *)
(*   (FAREY_MERTENS_DIV_SUM of Extras/farey_sums.ml). So the integral of E^2 *)
(*   is 1/4 + S/12 (FRANEL_SAWTOOTH_INTEGRAL). The two values are equal,     *)
(*   which is FRANEL_FORMULA.                                                *)
(* - The double sum. Let M be any function on the natural numbers with       *)
(*   |M(y)| <= C y^p for all y, where p >= 1/2, and u(a) = |M([n/a])| / a.   *)
(*   As gcd(a,b)^2 is one of the g^2 for the common divisors g of a and b,   *)
(*   the sum of u(a) u(b) gcd(a,b)^2 over a, b <= n is at most the sum over  *)
(*   g <= n of (g U(g))^2, where U(g) is the sum of u over the multiples of  *)
(*   g up to n, that is, of the u(g k) over k <= [n/g]                       *)
(*   (FRANEL_GCD_SQUARE_SUM, with SUM_MULTIPLES of Sieve/vaughan.ml). Now    *)
(*   g U(g) is the sum of |M([[n/g]/k])| / k over k <= [n/g], and for y >= 1 *)
(*   the sum of |M([y/k])| / k over k <= y is at most C y^p (1 + log y)      *)
(*   (FRANEL_HARMONIC_SUM, with HARMONIC_LE_LOG of Sieve/nt.ml). As          *)
(*   [n/g]^p <= (n/g)^p <= n^p / sqrt g, this gives                          *)
(*   (g U(g))^2 <= (C n^p (1 + log n))^2 / g (FRANEL_DIVISOR_TERM), and the  *)
(*   sum over g <= n is at most (C n^p)^2 (1 + log n)^3                      *)
(*   (FRANEL_SUM_BOUND_GEN). For the Mertens function p = 1/2 + e/4, and     *)
(*   (1 + log n)^3 <= (6/e)^3 exp(e/2) n^(e/2) (LOG_POW_RPOW_BOUND of        *)
(*   Sieve/dseries.ml): this is FRANEL_SUM_BOUND.                            *)
(* - The theorems. As S <= S', Franel's formula gives                        *)
(*   m (d_1^2 + ... + d_m^2) <= C n^(1 + e) (FRANEL_CARD_SQUARES).           *)
(*   FRANEL_SQUARES follows with m >= n^2 / 8 (FAREY_CARD_LOWER of           *)
(*   Extras/farey_sums.ml). FRANEL_LANDAU follows by Cauchy's inequality,    *)
(*   (|d_1| + ... + |d_m|)^2 <= m (d_1^2 + ... + d_m^2) (SUM_WEIGHTED_CS of  *)
(*   Sieve/nt.ml with the weights 1), from FRANEL_CARD_SQUARES at 2 e; no    *)
(*   lower bound for m is needed there.                                      *)
(* The Riemann hypothesis is used through MERTENS_FUNCTION_BOUND_NUM, in     *)
(* FRANEL_SUM_BOUND, and nowhere else.                                       *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   RANK_FINITE_INDUCT        induction over the finite sets of real        *)
(*                             numbers, adjoining a number above all others  *)
(*   RANK_COUNT_INSERT         the number of the x <= t when a number is     *)
(*                             adjoined to the set                           *)
(*   RANK_SUM_INSERT           a sum over the set of terms that depend on x  *)
(*                             and its rank, when a number above all others  *)
(*                             is adjoined                                   *)
(*   RANK_SQUARE_SUM           the sum of the squares of the ranks is        *)
(*                             m (m + 1) (2 m + 1) / 6                       *)
(*   RANK_SQUARE_INTEGRAL_GEN  the integral over [0,1] of (N(t) - c t)^2,    *)
(*                             for every real c                              *)
(*   FRANEL_SAWTOOTH_INTEGRAL  the integral over [0,1] of the square of the  *)
(*                             sum of the M([n/k]) {k t} is 1/4 + S/12       *)
(*   FRANEL_GCD_SQUARE_SUM     the sum of u(a) u(b) gcd(a,b)^2 is at most    *)
(*                             the sum over g of (g U(g))^2, for u >= 0      *)
(*   FRANEL_HARMONIC_SUM       the sum of |M([y/k])| / k over k <= y is at   *)
(*                             most C y^p (1 + log y)                        *)
(*   FRANEL_DIVISOR_TERM       (g U(g))^2 <= (C n^p (1 + log n))^2 / g       *)
(*   FRANEL_SUM_BOUND_GEN      the double sum for a function M with          *)
(*                             |M(y)| <= C y^p, p >= 1/2                     *)
(*   FRANEL_CARD_SQUARES       m (d_1^2 + ... + d_m^2) <= C n^(1 + e)        *)
(*                                                                           *)
(* Needs: Extras/mertens_function.ml (MERTENS_FUNCTION_BOUND_NUM),           *)
(* Extras/farey_sums.ml (FAREY_FINITE, FAREY_RANGE, FAREY_NONEMPTY,          *)
(* FAREY_MERTENS_DIV_SUM, FAREY_COUNT, FAREY_SUM_FRACTIONS,                  *)
(* FAREY_CARD_LOWER) and Extras/sawtooth_integral.ml                         *)
(* (FRAC_PRODUCT_INTEGRAL). Of HOL Light: Multivariate/realanalysis.ml       *)
(* (has_real_integral, REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS, REAL_DIFF_TAC,  *)
(* HAS_REAL_INTEGRAL_RESTRICT, HAS_REAL_INTEGRAL_ADD, HAS_REAL_INTEGRAL_EQ,  *)
(* HAS_REAL_INTEGRAL_SUM, HAS_REAL_INTEGRAL_LMUL, HAS_REAL_INTEGRAL_UNIQUE), *)
(* Multivariate/transcendentals.ml (rpow, RPOW_LE2, RPOW_MONO_LE, RPOW_DIV,  *)
(* RPOW_ADD, RPOW_SUB, RPOW_POW, RPOW_SQRT, RPOW_ONE, RPOW_POS_LE, LOG_POS,  *)
(* LOG_MONO_LE_IMP), Sieve/nt.ml (HARMONIC_LE_LOG, SUM_WEIGHTED_CS),         *)
(* Sieve/dseries.ml (LOG_POW_RPOW_BOUND), Sieve/vaughan.ml (SUM_MULTIPLES),  *)
(* Library/prime.ml (GCD_ZERO), Library/multiplicative.ml (mobius) and       *)
(* Library/floor.ml (frac), with the files below them, and with the sums     *)
(* over finite sets of the core (SUM_CLAUSES, SUM_EQ, SUM_LMUL, SUM_RMUL,    *)
(* SUM_ADD_NUMSEG, SUM_LE_NUMSEG, SUM_SWAP_NUMSEG, SUM_DELTA, SUM_CONST,     *)
(* SUM_POS_LE) and SUP_FINITE, FINITE_INDUCT_DELETE, CARD_CLAUSES, GCD,      *)
(* DIVIDES_LE, DIV_DIV, DIV_LE, DIV_MUL_LE, LE_RDIV_EQ, SQRT_POW_2,          *)
(* REAL_POW_LE2, REAL_POW_LE2_REV. The load of Extras/mertens_function.ml    *)
(* reads all of these files of HOL Light but Sieve/vaughan.ml.               *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/mertens_function.ml";;
type_invention_error := false;;
needs "Extras/farey_sums.ml";;
type_invention_error := false;;
needs "Extras/sawtooth_integral.ml";;
type_invention_error := false;;
needs "Library/floor.ml";;
needs "Library/prime.ml";;
needs "Library/multiplicative.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Sieve/nt.ml";;
needs "Sieve/dseries.ml";;
needs "Sieve/vaughan.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Induction over the finite sets of real numbers in which a number above    *)
(* all the numbers of the set is adjoined: if P holds for the empty set, and *)
(* for z INSERT s whenever it holds for a finite set s all of whose numbers  *)
(* are below z, then P holds for every finite set. A nonempty finite set s   *)
(* is its largest number sup s (SUP_FINITE) adjoined to the rest, so that    *)
(* this is FINITE_INDUCT_DELETE with that number.                            *)
(* ------------------------------------------------------------------------- *)

let RANK_FINITE_INDUCT = prove
 (`!P. P {} /\
       (!z s. FINITE s /\ P s /\ (!x. x IN s ==> x < z) ==> P (z INSERT s))
       ==> !s:real->bool. FINITE s ==> P s`,
  GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC FINITE_INDUCT_DELETE THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:real->bool` THEN STRIP_TAC THEN
  EXISTS_TAC `sup s` THEN
  MP_TAC(ISPEC `s:real->bool` SUP_FINITE) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `s = sup s INSERT (s DELETE sup s)` SUBST1_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[FINITE_DELETE; IN_DELETE; REAL_LT_LE] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A number z is adjoined to a finite set s of real numbers.                 *)
(* RANK_COUNT_INSERT: if z is not in s, the number of the x <= t in the new  *)
(* set is the number of those in s, plus 1 if z <= t.                        *)
(* RANK_SUM_INSERT: if z is above all the numbers of s, then z is the last   *)
(* of the new set, with the rank CARD s + 1, and the numbers of s keep their *)
(* ranks (the rank of x is the number of the y <= x of the set). So a sum    *)
(* over the new set of terms f x r, with r the rank of x, is the term of z   *)
(* plus the same sum over s.                                                 *)
(* ------------------------------------------------------------------------- *)

let RANK_COUNT_INSERT = prove
 (`!s:real->bool z t.
        FINITE s /\ ~(z IN s)
        ==> &(CARD {x | x IN z INSERT s /\ x <= t}) =
            &(CARD {x | x IN s /\ x <= t}) + (if z <= t then &1 else &0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{x | x IN z INSERT s /\ x <= t} =
    if z <= t then z INSERT {x | x IN s /\ x <= t}
    else {x | x IN s /\ x <= t}`
  SUBST1_TAC THENL
   [COND_CASES_TAC THEN ASM SET_TAC[]; ALL_TAC] THEN
  COND_CASES_TAC THEN
  ASM_SIMP_TAC[CARD_CLAUSES; FINITE_RESTRICT; IN_ELIM_THM; REAL_ADD_RID;
               GSYM REAL_OF_NUM_SUC]);;

let RANK_SUM_INSERT = prove
 (`!f:real->num->real s z.
        FINITE s /\ (!x. x IN s ==> x < z)
        ==> sum (z INSERT s) (\x. f x (CARD {y | y IN z INSERT s /\ y <= x})) =
            f z (CARD s + 1) +
            sum s (\x. f x (CARD {y | y IN s /\ y <= x}))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~((z:real) IN s)` ASSUME_TAC THENL
   [ASM_MESON_TAC[REAL_LT_REFL]; ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_CLAUSES] THEN BINOP_TAC THENL
   [AP_TERM_TAC THEN
    SUBGOAL_THEN `{y | y IN z INSERT s /\ y <= z} = z INSERT s`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT] THEN ASM_SMT_TAC[];
      ASM_SIMP_TAC[CARD_CLAUSES; ADD1]];
    MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `x:real` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT] THEN ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The sum of the squares of the ranks: the ranks of the numbers of a finite *)
(* set of m real numbers are 1, ..., m, so that the sum of their squares is  *)
(* m (m + 1) (2 m + 1) / 6. By the induction: the number that is adjoined    *)
(* brings the term (m + 1)^2.                                                *)
(* ------------------------------------------------------------------------- *)

let RANK_SQUARE_SUM = prove
 (`!s. FINITE s
      ==> sum s (\x. &(CARD {y | y IN s /\ y <= x}) pow 2) =
          &(CARD s) * (&(CARD s) + &1) * (&2 * &(CARD s) + &1) / &6`,
  MATCH_MP_TAC RANK_FINITE_INDUCT THEN
  REWRITE_TAC[SUM_CLAUSES; CARD_CLAUSES; REAL_MUL_LZERO] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~((z:real) IN s)` ASSUME_TAC THENL
   [ASM_MESON_TAC[REAL_LT_REFL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\(x:real) r. &r pow 2`; `s:real->bool`; `z:real`]
    RANK_SUM_INSERT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[CARD_CLAUSES; GSYM REAL_OF_NUM_SUC; GSYM REAL_OF_NUM_ADD] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The integral with a parameter. Let s be a finite set of m real numbers in *)
(* the interval [0,1], N(t) the number of the x in s with x <= t, and r(x)   *)
(* the rank of x. For every real c the integral over [0,1] of                *)
(* (N(t) - c t)^2 is                                                         *)
(*   (the sum over the x in s of c x^2 - 2 x r(x) + x)                       *)
(*   + m^2 - c m + c^2 / 3.                                                  *)
(* For the empty set this is the integral of c^2 t^2. When a number z above  *)
(* all the numbers of s is adjoined, the integrand becomes                   *)
(* (N(t) + 1 - c t)^2 for t >= z and stays for t < z; as N(t) = m for        *)
(* t >= z, it grows by the function that is 2 (m - c t) + 1 on [z,1] and 0   *)
(* elsewhere, whose integral over [0,1] is (2 m + 1) (1 - z) - c (1 - z^2)   *)
(* (HAS_REAL_INTEGRAL_RESTRICT and the fundamental theorem of calculus).     *)
(* The right side grows by c z^2 - 2 z (m + 1) + z from the term of z        *)
(* (RANK_SUM_INSERT) and by 2 m + 1 - c from m^2 - c m, which is the same.   *)
(* ------------------------------------------------------------------------- *)

let RANK_SQUARE_INTEGRAL_GEN = prove
 (`!s c. FINITE s /\ (!x. x IN s ==> &0 <= x /\ x <= &1)
         ==> ((\t. (&(CARD {x | x IN s /\ x <= t}) - c * t) pow 2)
              has_real_integral
              (sum s (\x. c * x pow 2 -
                          &2 * x * &(CARD {y | y IN s /\ y <= x}) + x) +
               &(CARD s) pow 2 - c * &(CARD s) + c pow 2 / &3))
             (real_interval[&0,&1])`,
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC RANK_FINITE_INDUCT THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY; SUM_CLAUSES; CARD_CLAUSES; EMPTY_GSPEC] THEN
    GEN_TAC THEN
    MP_TAC(ISPECL
     [`\t. c pow 2 * t pow 3 / &3`; `\t. (&0 - c * t) pow 2`; `&0`; `&1`]
     REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
    REWRITE_TAC[REAL_POS] THEN ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN REAL_DIFF_TAC THEN
      CONV_TAC NUM_REDUCE_CONV THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`z:real`; `s:real->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(fun ih -> DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
   (fun th -> MP_TAC(MATCH_MP ih th)))) THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `c:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `~((z:real) IN s)` ASSUME_TAC THENL
   [ASM_MESON_TAC[REAL_LT_REFL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\(x:real) r. c * x pow 2 - &2 * x * &r + x`;
                 `s:real->bool`; `z:real`] RANK_SUM_INSERT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RANK_COUNT_INSERT; CARD_CLAUSES; GSYM REAL_OF_NUM_SUC;
               GSYM REAL_OF_NUM_ADD] THEN
  MP_TAC(ISPECL
   [`\t. (&2 * &(CARD(s:real->bool)) + &1) * t - c * t pow 2`;
    `\t. &2 * (&(CARD(s:real->bool)) - c * t) + &1`; `z:real`; `&1`]
   REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN REAL_DIFF_TAC THEN
    CONV_TAC NUM_REDUCE_CONV THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `real_interval[z,&1] SUBSET real_interval[&0,&1]`
   (fun th -> REWRITE_TAC[GSYM(MATCH_MP HAS_REAL_INTEGRAL_RESTRICT th)])
  THENL
   [REWRITE_TAC[SUBSET; IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(fun th2 -> FIRST_X_ASSUM(fun th1 ->
    MP_TAC(MATCH_MP HAS_REAL_INTEGRAL_ADD (CONJ th1 th2)))) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(MESON[HAS_REAL_INTEGRAL_EQ]
   `(!x. x IN s ==> f x = g x) /\ i = j
    ==> (f has_real_integral i) s ==> (g has_real_integral j) s`) THEN
  CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  X_GEN_TAC `t:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `{x:real | x IN s /\ x <= t} = s` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
      ASM_MESON_TAC[REAL_LT_IMP_LE; REAL_LE_TRANS];
      REAL_ARITH_TAC];
    REWRITE_TAC[REAL_ADD_RID]]);;

(* ------------------------------------------------------------------------- *)
(* RANK_SQUARE_INTEGRAL: the case c = m of a nonempty set. There             *)
(*   m (the sum of the (x - r(x)/m)^2)                                       *)
(*     = (the sum of m x^2 - 2 x r(x) + x) - (the sum of the x)              *)
(*       + (the sum of the r(x)^2) / m,                                      *)
(* and the last term is (m + 1) (2 m + 1) / 6 = m^2 / 3 + m/2 + 1/6          *)
(* (RANK_SQUARE_SUM).                                                        *)
(* ------------------------------------------------------------------------- *)

let RANK_SQUARE_INTEGRAL = prove
 (`!s. FINITE s /\ ~(s = {}) /\ (!x. x IN s ==> &0 <= x /\ x <= &1)
       ==> ((\t. (&(CARD {x | x IN s /\ x <= t}) - &(CARD s) * t) pow 2)
            has_real_integral
            (&(CARD s) *
             sum s (\x. (x - &(CARD {y | y IN s /\ y <= x}) / &(CARD s))
                        pow 2) +
             sum s (\x. x) - &(CARD s) / &2 - &1 / &6))
           (real_interval[&0,&1])`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`s:real->bool`; `&(CARD(s:real->bool))`]
    RANK_SQUARE_INTEGRAL_GEN) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `~(&(CARD(s:real->bool)) = &0)` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_EQ; CARD_EQ_0]; ALL_TAC] THEN
  MP_TAC(SPEC `s:real->bool` RANK_SQUARE_SUM) THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`&(CARD(s:real->bool))`,`m:real`) THEN GEN_TAC THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `m * sum s (\x. (x - &(CARD {y | y IN s /\ y <= x}) / m) pow 2) =
    sum s (\x. m * x pow 2 - &2 * x * &(CARD {y | y IN s /\ y <= x}) + x) -
    sum s (\x. x) +
    inv m * sum s (\x. &(CARD {y | y IN s /\ y <= x}) pow 2)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM SUM_LMUL; GSYM SUM_SUB; GSYM SUM_ADD] THEN
    MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `x:real` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN UNDISCH_TAC `~(m = &0)` THEN CONV_TAC REAL_FIELD;
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~(m = &0)` THEN
    CONV_TAC REAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The second way. With c_k = M([n/k]) = sum (1..n DIV k) mobius, the square *)
(* of the sum over k <= n of c_k {k t} is the sum over a, b <= n of          *)
(* (c_a {a t}) (c_b {b t}). Each term has the integral                       *)
(* c_a c_b (1/4 + gcd(a,b)^2 / (12 a b)) over [0,1] (FRAC_PRODUCT_INTEGRAL), *)
(* and the sum of these is (the sum of the c_k)^2 / 4 + S/12, where the sum  *)
(* of the c_k is 1 for n >= 1 (FAREY_MERTENS_DIV_SUM).                       *)
(* ------------------------------------------------------------------------- *)

let FRANEL_SAWTOOTH_INTEGRAL = prove
 (`!n. 1 <= n
       ==> ((\t. sum (1..n) (\k. sum (1..n DIV k) mobius * frac(&k * t)) pow 2)
            has_real_integral
            (&1 / &4 +
             sum (1..n) (\a. sum (1..n) (\b.
                 sum (1..n DIV a) mobius * sum (1..n DIV b) mobius *
                 &(gcd(a,b)) pow 2 / (&a * &b))) / &12))
           (real_interval[&0,&1])`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `((\t. sum (1..n) (\a. sum (1..n) (\b.
            (sum (1..n DIV a) mobius * frac(&a * t)) *
            (sum (1..n DIV b) mobius * frac(&b * t)))))
     has_real_integral
     sum (1..n) (\a. sum (1..n) (\b.
        (sum (1..n DIV a) mobius * sum (1..n DIV b) mobius) *
        (&1 / &4 + &(gcd(a,b)) pow 2 / (&12 * &a * &b)))))
    (real_interval[&0,&1])`
  MP_TAC THENL
   [MATCH_MP_TAC HAS_REAL_INTEGRAL_SUM THEN
    REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN X_GEN_TAC `a:num` THEN
    STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_SUM THEN
    REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN X_GEN_TAC `b:num` THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`a:num`; `b:num`] FRAC_PRODUCT_INTEGRAL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o
      SPEC `sum (1..n DIV a) mobius * sum (1..n DIV b) mobius` o
      MATCH_MP HAS_REAL_INTEGRAL_LMUL) THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ABS_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; SUM_LMUL; SUM_RMUL; REAL_POW_2];
    ALL_TAC] THEN
  REWRITE_TAC[prove
   (`(x * y) * (&1 / &4 + g / (&12 * a * b)) =
     &1 / &4 * x * y + &1 / &12 * x * y * g / (a * b)`,
    REWRITE_TAC[real_div; REAL_INV_MUL] THEN REAL_ARITH_TAC)] THEN
  REWRITE_TAC[SUM_ADD_NUMSEG; SUM_LMUL; SUM_RMUL] THEN
  ASM_SIMP_TAC[FAREY_MERTENS_DIV_SUM] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Franel's formula. RANK_SQUARE_INTEGRAL for the set of the Farey fractions *)
(* of order n (finite, nonempty for n >= 1, in [0,1]) gives the integral of  *)
(* (N(t) - m t)^2 as m (d_1^2 + ... + d_m^2) + (the sum of the fractions)    *)
(* - m/2 - 1/6. On [0,1] the integrand is the square of the sum of the       *)
(* c_k {k t} (FAREY_COUNT), so that the integral is also 1/4 + S/12          *)
(* (FRANEL_SAWTOOTH_INTEGRAL, and the integral is unique). With the sum of   *)
(* the fractions (m + 1) / 2 (FAREY_SUM_FRACTIONS) this is the formula.      *)
(* ------------------------------------------------------------------------- *)

let FRANEL_FORMULA = prove
 (`!n. 1 <= n
       ==> &(CARD {&a / &q | 1 <= a /\ a <= q /\ q <= n}) *
           sum {&a / &q | 1 <= a /\ a <= q /\ q <= n}
               (\f. (f - &(CARD {g | g IN {&a / &q | 1 <= a /\ a <= q /\
                                                    q <= n} /\
                                     g <= f}) /
                         &(CARD {&a / &q | 1 <= a /\ a <= q /\ q <= n}))
                    pow 2) =
           (sum (1..n) (\a. sum (1..n) (\b.
                sum (1..n DIV a) mobius * sum (1..n DIV b) mobius *
                &(gcd(a,b)) pow 2 / (&a * &b))) - &1) / &12`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `n:num` FAREY_SUM_FRACTIONS) THEN
  MP_TAC(SPEC `n:num` FRANEL_SAWTOOTH_INTEGRAL) THEN
  MP_TAC(SPEC `{&a / &q | 1 <= a /\ a <= q /\ q <= n}`
    RANK_SQUARE_INTEGRAL) THEN
  ASM_SIMP_TAC[FAREY_FINITE; FAREY_NONEMPTY] THEN
  ABBREV_TAC `s = {&a / &q | 1 <= a /\ a <= q /\ q <= n}` THEN
  ANTS_TAC THENL
   [EXPAND_TAC "s" THEN MESON_TAC[FAREY_RANGE; REAL_LT_IMP_LE]; ALL_TAC] THEN
  MATCH_MP_TAC(MESON[HAS_REAL_INTEGRAL_EQ; HAS_REAL_INTEGRAL_UNIQUE]
   `(!x. x IN i ==> g x = f x) /\ (v = w ==> p)
    ==> (f has_real_integral v) i ==> (g has_real_integral w) i ==> p`) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `t:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`n:num`; `t:real`] FAREY_COUNT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[REAL_POW_2; REAL_NEG_MUL2];
    ALL_TAC] THEN
  ABBREV_TAC
   `Q = sum s (\f. (f - &(CARD {g | g IN s /\ g <= f}) / &(CARD s))
                   pow 2)` THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The double sum with a greatest common divisor. For u >= 0 on 1..n, the    *)
(* sum over a, b <= n of u(a) u(b) gcd(a,b)^2 is at most the sum over g <= n *)
(* of (g (the sum of the u(g k) over k <= [n/g]))^2. For a, b <= n the       *)
(* number gcd(a,b) is one of the g <= n that divide a and b, so that         *)
(* gcd(a,b)^2 is at most the sum of the g^2 over these g. With this the left *)
(* side is at most the sum over g of g^2 times the square of the sum of u    *)
(* over the multiples of g up to n, and that sum is the sum of the u(g k)    *)
(* over k <= [n/g] (SUM_MULTIPLES).                                          *)
(* ------------------------------------------------------------------------- *)

let FRANEL_GCD_SQUARE_SUM = prove
 (`!u n. (!a. 1 <= a /\ a <= n ==> &0 <= u a)
         ==> sum (1..n) (\a. sum (1..n) (\b. u a * u b * &(gcd(a,b)) pow 2))
             <= sum (1..n)
                    (\g. (&g * sum (1..n DIV g) (\k. u(g * k))) pow 2)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `sum (1..n) (\a. sum (1..n) (\b. sum (1..n) (\g.
        u a * u b *
        (if g divides a /\ g divides b then &g pow 2 else &0))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC `a:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC `b:num` THEN
    STRIP_TAC THEN REWRITE_TAC[SUM_LMUL] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS
     `sum (1..n) (\g. if g = gcd(a,b) then &(gcd(a,b)) pow 2 else &0)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SUM_DELTA; IN_NUMSEG] THEN
      SUBGOAL_THEN `1 <= gcd(a,b) /\ gcd(a,b) <= n`
       (fun th -> REWRITE_TAC[th; REAL_LE_REFL]) THEN
      ASM_SMT_TAC[GCD_ZERO; DIVIDES_LE; GCD];
      MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC `g:num` THEN STRIP_TAC THEN
      REWRITE_TAC[] THEN COND_CASES_TAC THENL
       [ASM_REWRITE_TAC[GCD; REAL_LE_REFL];
        COND_CASES_TAC THEN REWRITE_TAC[REAL_LE_REFL; REAL_LE_POW_2]]];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_EQ_IMP_LE THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o ABS_CONV) [SUM_SWAP_NUMSEG] THEN
  GEN_REWRITE_TAC LAND_CONV [SUM_SWAP_NUMSEG] THEN
  MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `g:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`u:num->real`; `g:num`; `n:num`] SUM_MULTIPLES) THEN
  ASM_SIMP_TAC[LE_1] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `!a b. u a * u b * (if g divides a /\ g divides b then &g pow 2 else &0) =
          (&g * (if g divides a then u a else &0)) *
          (&g * (if g divides b then u b else &0))`
   (fun th -> REWRITE_TAC[th])
  THENL
   [REPEAT GEN_TAC THEN ASM_CASES_TAC `(g:num) divides a` THEN
    ASM_CASES_TAC `(g:num) divides b` THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC;
    REWRITE_TAC[SUM_LMUL; SUM_RMUL; REAL_POW_2]]);;

(* ------------------------------------------------------------------------- *)
(* The terms of the sum over g, for a function M on the natural numbers with *)
(* |M(y)| <= C y^p for all y (so that C >= 0, from y = 1).                   *)
(* FRANEL_HARMONIC_SUM: for p >= 0 and y >= 1 the sum of |M([y/k])| / k over *)
(* k <= y is at most C y^p (1 + log y), as [y/k] <= y and the sum of the 1/k *)
(* is at most 1 + log y (HARMONIC_LE_LOG).                                   *)
(* FRANEL_DIVISOR_TERM: for p >= 1/2 and 1 <= g <= n, with                   *)
(* u(a) = |M([n/a])| / a,                                                    *)
(*   (g (the sum of the u(g k) over k <= [n/g]))^2                           *)
(*     <= (C n^p (1 + log n))^2 / g.                                         *)
(* Here g u(g k) = |M([[n/g]/k])| / k (DIV_DIV), so that the sum is that of  *)
(* FRANEL_HARMONIC_SUM at y = [n/g], at most C [n/g]^p (1 + log n); and      *)
(* [n/g]^p <= (n/g)^p = n^p / g^p <= n^p / sqrt g.                           *)
(* ------------------------------------------------------------------------- *)

let FRANEL_HARMONIC_SUM = prove
 (`!M C p y.
        &0 <= p /\ (!z. abs(M z) <= C * &z rpow p) /\ 1 <= y
        ==> sum (1..y) (\k. abs(M(y DIV k)) / &k)
            <= C * &y rpow p * (&1 + log(&y))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= C` ASSUME_TAC THENL
   [ASM_SMT_TAC[RPOW_ONE; REAL_MUL_RID; REAL_ABS_POS]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `sum (1..y) (\k. (C * &y rpow p) * inv(&k))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    REWRITE_TAC[REAL_LE_INV_EQ; REAL_POS] THEN
    TRANS_TAC REAL_LE_TRANS `C * &(y DIV k) rpow p` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RPOW_LE2 THEN
    ASM_REWRITE_TAC[REAL_POS; REAL_OF_NUM_LE; DIV_LE];
    REWRITE_TAC[SUM_LMUL; GSYM REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[RPOW_POS_LE; REAL_POS; HARMONIC_LE_LOG]]);;

let FRANEL_DIVISOR_TERM = prove
 (`!M C p n g.
        &1 / &2 <= p /\ (!y. abs(M y) <= C * &y rpow p) /\ 1 <= g /\ g <= n
        ==> (&g * sum (1..n DIV g) (\k. abs(M(n DIV (g * k))) / &(g * k)))
            pow 2
            <= (C * &n rpow p * (&1 + log(&n))) pow 2 / &g`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= C /\ &0 < &g /\ &1 <= &g /\ 1 <= n DIV g`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LE_RDIV_EQ; LE_1; MULT_CLAUSES] THEN
    ASM_SMT_TAC[RPOW_ONE; REAL_MUL_RID; REAL_ABS_POS; REAL_OF_NUM_LT;
                REAL_OF_NUM_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&g * sum (1..n DIV g) (\k. abs(M(n DIV (g * k))) / &(g * k)) =
    sum (1..n DIV g) (\k. abs(M((n DIV g) DIV k)) / &k)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM SUM_LMUL; DIV_DIV; GSYM REAL_OF_NUM_MUL; real_div;
                REAL_INV_MUL] THEN
    AP_TERM_TAC THEN ABS_TAC THEN UNDISCH_TAC `&0 < &g` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `((C * &n rpow p * (&1 + log(&n))) / sqrt(&g)) pow 2` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[REAL_POW_DIV] THEN
    SIMP_TAC[SQRT_POW_2; REAL_POS; REAL_LE_REFL]] THEN
  MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN
    SIMP_TAC[REAL_LE_DIV; REAL_ABS_POS; REAL_POS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`M:num->real`; `C:real`; `p:real`; `n DIV g`]
    FRANEL_HARMONIC_SUM) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  REWRITE_TAC[real_div; GSYM REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC RAND_CONV
   [REAL_ARITH `a * b * c:real = (a * c) * b`] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN
  SIMP_TAC[RPOW_POS_LE; REAL_POS] THEN REPEAT CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `(&n / &g) rpow p` THEN CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_LE2 THEN
      ASM_SMT_TAC[REAL_POS; REAL_LE_RDIV_EQ; REAL_OF_NUM_MUL;
                  REAL_OF_NUM_LE; DIV_MUL_LE; MULT_SYM];
      REWRITE_TAC[RPOW_DIV; real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      SIMP_TAC[RPOW_POS_LE; REAL_POS] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
      ASM_SMT_TAC[SQRT_POS_LT; RPOW_SQRT; RPOW_MONO_LE; REAL_LT_IMP_LE]];
    ASM_SMT_TAC[LOG_POS; REAL_OF_NUM_LE];
    REWRITE_TAC[REAL_LE_LADD] THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN
    REWRITE_TAC[REAL_OF_NUM_LT; REAL_OF_NUM_LE; DIV_LE] THEN
    ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The bound for the double sum. FRANEL_SUM_BOUND_GEN: for a function M with *)
(* |M(y)| <= C y^p for all y, where p >= 1/2, and n >= 1, the sum over       *)
(* a, b <= n of |M([n/a])| |M([n/b])| gcd(a,b)^2 / (a b) is at most          *)
(* (C n^p)^2 (1 + log n)^3: by FRANEL_GCD_SQUARE_SUM for                     *)
(* u(a) = |M([n/a])| / a and FRANEL_DIVISOR_TERM it is at most               *)
(* (C n^p (1 + log n))^2 times the sum of the 1/g over g <= n.               *)
(* FRANEL_SUM_BOUND: the case of the Mertens function, with the constant C   *)
(* of MERTENS_FUNCTION_BOUND_NUM for e/4, so that p = 1/2 + e/4 and          *)
(* (n^p)^2 = n^(1 + e/2); and                                                *)
(* (1 + log n)^3 <= (3 / (e/2))^3 exp(e/2) n^(e/2) (LOG_POW_RPOW_BOUND).     *)
(* This is where the Riemann hypothesis is used.                             *)
(* ------------------------------------------------------------------------- *)

let FRANEL_SUM_BOUND_GEN = prove
 (`!M C p n.
        &1 / &2 <= p /\ (!y. abs(M y) <= C * &y rpow p) /\ 1 <= n
        ==> sum (1..n) (\a. sum (1..n) (\b.
                abs(M(n DIV a)) * abs(M(n DIV b)) *
                &(gcd(a,b)) pow 2 / (&a * &b)))
            <= (C * &n rpow p) pow 2 * (&1 + log(&n)) pow 3`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\a. abs((M:num->real)(n DIV a)) / &a`; `n:num`]
    FRANEL_GCD_SQUARE_SUM) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_DIV THEN
    REWRITE_TAC[REAL_ABS_POS; REAL_POS];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `a = a' /\ b <= c ==> a' <= b ==> a <= c`) THEN
  CONJ_TAC THENL
   [AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
    REWRITE_TAC[real_div; REAL_INV_MUL] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum (1..n) (\g. (C * &n rpow p * (&1 + log(&n))) pow 2 / &g)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC `g:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC FRANEL_DIVISOR_TERM THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[real_div; SUM_LMUL] THEN
    TRANS_TAC REAL_LE_TRANS
     `(C * &n rpow p * (&1 + log(&n))) pow 2 * (&1 + log(&n))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_SIMP_TAC[HARMONIC_LE_LOG; REAL_LE_POW_2];
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN REAL_ARITH_TAC]]);;

let FRANEL_SUM_BOUND = prove
 (`!e. &0 < e
       ==> ?C. !n. 1 <= n
                   ==> sum (1..n) (\a. sum (1..n) (\b.
                           abs(sum (1..n DIV a) mobius) *
                           abs(sum (1..n DIV b) mobius) *
                           &(gcd(a,b)) pow 2 / (&a * &b)))
                       <= C * &n rpow (&1 + e)`,
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPEC `e / &4` MERTENS_FUNCTION_BOUND_NUM) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN
  EXISTS_TAC `C pow 2 * (&3 / (e / &2)) pow 3 * exp(e / &2)` THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`\y. sum (1..y) mobius`; `C:real`; `&1 / &2 + e / &4`;
                 `n:num`] FRANEL_SUM_BOUND_GEN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  MP_TAC(SPECL [`n:num`; `3`; `e / &2`] LOG_POW_RPOW_BOUND) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `&n rpow (&1 + e) = &n rpow (&1 / &2 + e / &4) pow 2 * &n rpow (e / &2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[REAL_POW_2] THEN
    ASM_SIMP_TAC[GSYM RPOW_ADD; REAL_OF_NUM_LT; LE_1] THEN AP_TERM_TAC THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[REAL_LE_LMUL]
   `&0 <= x /\ x * b = c ==> a <= b ==> x * a <= c`) THEN
  REWRITE_TAC[REAL_LE_POW_2] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The theorems. FRANEL_CARD_SQUARES: m times the sum of the squares is      *)
(* (S - 1) / 12 by Franel's formula, and S <= S' term by term, so that it is *)
(* at most (C / 12) n^(1 + e) with the constant C of FRANEL_SUM_BOUND.       *)
(* FRANEL_SQUARES: n^2 <= 8 m (FAREY_CARD_LOWER), so that n^2 times the sum  *)
(* of the squares is at most 8 C n^(1 + e).                                  *)
(* FRANEL_LANDAU: by Cauchy's inequality the square of the sum of the |d_k|  *)
(* is at most m times the sum of the d_k^2, hence at most C n^(1 + 2 e) with *)
(* the constant C of FRANEL_CARD_SQUARES for 2 e; and C <= (|C| + 1)^2.      *)
(* ------------------------------------------------------------------------- *)

let FRANEL_CARD_SQUARES = prove
 (`!e. &0 < e
       ==> ?C. !n. 1 <= n
                   ==> &(CARD {&a / &q | 1 <= a /\ a <= q /\ q <= n}) *
                       sum {&a / &q | 1 <= a /\ a <= q /\ q <= n}
                           (\f. (f - &(CARD {g | g IN {&a / &q | 1 <= a /\
                                                 a <= q /\ q <= n} /\
                                                 g <= f}) /
                                     &(CARD {&a / &q | 1 <= a /\ a <= q /\
                                                       q <= n})) pow 2)
                       <= C * &n rpow (&1 + e)`,
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `C:real` o MATCH_MP FRANEL_SUM_BOUND) THEN
  EXISTS_TAC `C / &12` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[FRANEL_FORMULA] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH
   `s <= s' ==> s' <= c * x ==> (s - &1) / &12 <= c / &12 * x`) THEN
  MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC `a:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC `b:num` THEN
  STRIP_TAC THEN REWRITE_TAC[REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN
  REWRITE_TAC[GSYM REAL_ABS_MUL; REAL_ABS_LE] THEN
  MATCH_MP_TAC REAL_LE_DIV THEN
  SIMP_TAC[REAL_LE_POW_2; REAL_LE_MUL; REAL_POS]);;

let FRANEL_SQUARES = prove
 (`!e. &0 < e
       ==> ?C. !n. 1 <= n
                   ==> sum {&a / &q | 1 <= a /\ a <= q /\ q <= n}
                           (\f. (f - &(CARD {g | g IN {&a / &q | 1 <= a /\
                                                 a <= q /\ q <= n} /\
                                                 g <= f}) /
                                     &(CARD {&a / &q | 1 <= a /\ a <= q /\
                                                       q <= n})) pow 2)
                       <= C * &n rpow (e - &1)`,
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `C:real` o MATCH_MP FRANEL_CARD_SQUARES) THEN
  EXISTS_TAC `&8 * C` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `n:num` FAREY_CARD_LOWER) THEN
  ABBREV_TAC `s = {&a / &q | 1 <= a /\ a <= q /\ q <= n}` THEN
  ABBREV_TAC
   `Q = sum s (\f. (f - &(CARD {g | g IN s /\ g <= f}) / &(CARD s))
                   pow 2)` THEN
  SUBGOAL_THEN `&0 <= Q` ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN MATCH_MP_TAC SUM_POS_LE THEN
    REWRITE_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `&n rpow (e - &1) = &n rpow (&1 + e) / &n pow 2`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM RPOW_POW] THEN
    ASM_SIMP_TAC[GSYM RPOW_SUB; REAL_OF_NUM_LT; LE_1] THEN AP_TERM_TAC THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &n pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_SIMP_TAC[REAL_OF_NUM_LT; LE_1];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ARITH `c * x / y = (c * x) / y`; REAL_LE_RDIV_EQ] THEN
  REPEAT DISCH_TAC THEN
  TRANS_TAC REAL_LE_TRANS `Q * &8 * &(CARD(s:real->bool))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
    ASM_REAL_ARITH_TAC]);;

let FRANEL_LANDAU = prove
 (`!e. &0 < e
       ==> ?C. !n. 1 <= n
                   ==> sum {&a / &q | 1 <= a /\ a <= q /\ q <= n}
                           (\f. abs(f - &(CARD {g | g IN {&a / &q | 1 <= a /\
                                                  a <= q /\ q <= n} /\
                                                  g <= f}) /
                                        &(CARD {&a / &q | 1 <= a /\ a <= q /\
                                                          q <= n})))
                       <= C * &n rpow (&1 / &2 + e)`,
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPEC `&2 * e` FRANEL_CARD_SQUARES) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN
  EXISTS_TAC `abs C + &1` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `n:num` FAREY_FINITE) THEN
  ABBREV_TAC `s = {&a / &q | 1 <= a /\ a <= q /\ q <= n}` THEN
  REPEAT DISCH_TAC THEN
  MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `2` THEN
  REWRITE_TAC[ARITH_EQ] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN SIMP_TAC[RPOW_POS_LE; REAL_POS] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\x:real. &1`;
    `\f. abs(f - &(CARD {g | g IN s /\ g <= f}) / &(CARD(s:real->bool)))`;
    `s:real->bool`] SUM_WEIGHTED_CS) THEN
  ASM_SIMP_TAC[REAL_POS; REAL_MUL_LID; REAL_POW2_ABS; SUM_CONST;
               REAL_MUL_RID] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  TRANS_TAC REAL_LE_TRANS `C * &n rpow (&1 + &2 * e)` THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[REAL_POW_MUL] THEN
  SUBGOAL_THEN `&n rpow (&1 / &2 + e) pow 2 = &n rpow (&1 + &2 * e)`
  SUBST1_TAC THENL
   [REWRITE_TAC[REAL_POW_2] THEN
    ASM_SIMP_TAC[GSYM RPOW_ADD; REAL_OF_NUM_LT; LE_1] THEN AP_TERM_TAC THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN SIMP_TAC[RPOW_POS_LE; REAL_POS] THEN
  MP_TAC(SPEC `abs C` REAL_LE_POW_2) THEN REAL_ARITH_TAC);;

prioritize_real();;
prioritize_num();;
