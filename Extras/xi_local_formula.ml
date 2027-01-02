(* ========================================================================= *)
(* The logarithmic derivative of Riemann's xi function on the discs about    *)
(* the point 1: the local formula with a holomorphic remainder, over the     *)
(* zeros up to a height, and the growth of xi.                               *)
(*                                                                           *)
(*   XI_LOCAL_REMAINDER                                                      *)
(*     |- ?B. !T. &2 <= T                                                    *)
(*                ==> ?e. e holomorphic_on ball(Cx(&1),T) /\                 *)
(*                        (!z. norm(z - Cx(&1)) <= T / &2                    *)
(*                             ==> norm(e z) <= B * log T) /\                *)
(*                        (!z. norm(z - Cx(&1)) < T /\                       *)
(*                             ~(riemann_xi z = Cx(&0))                      *)
(*                             ==> complex_derivative riemann_xi z /         *)
(*                                 riemann_xi z =                            *)
(*                                 vsum {g | abs g <= T /\                   *)
(*                                           riemann_zeta                    *)
(*                                            (Cx(&1 / &2) + ii * Cx g) =    *)
(*                                           Cx(&0)}                         *)
(*                                      (\g. Cx(&(minimal k.                 *)
(*                                            ~(higher_complex_derivative    *)
(*                                                k riemann_zeta             *)
(*                                                (Cx(&1 / &2) +             *)
(*                                                 ii * Cx g) =              *)
(*                                              Cx(&0)))) /                  *)
(*                                           (z - (Cx(&1 / &2) +             *)
(*                                                 ii * Cx g))) +            *)
(*                                 e z)                                      *)
(*   XI_GROWTH                                                               *)
(*     |- ?C. !s. norm(riemann_xi s)                                         *)
(*                <= exp(C * (norm s + &2) * log(norm s + &2))               *)
(*   XI_LOG_DERIVATIVE_REMAINDER                                             *)
(*     |- !f a d M q r R.                                                    *)
(*          f holomorphic_on (:complex) /\ &0 < d /\ ~(f a = Cx(&0)) /\      *)
(*          (!z. norm(z - a) = d ==> norm(f z) <= M * norm(f a)) /\          *)
(*          &0 < r /\ r < R /\ R < &1 /\ q < r                               *)
(*          ==> ?m e.                                                        *)
(*                FINITE {p | norm(p - a) <= r * d /\ f p = Cx(&0)} /\       *)
(*                (!p. norm(p - a) <= r * d                                  *)
(*                     ==> ((\z. (z - p) * complex_derivative f z / f z) --> *)
(*                          Cx(&(m p))) (at p)) /\                           *)
(*                e holomorphic_on ball(a,r * d) /\                          *)
(*                (!z. norm(z - a) <= q * d                                  *)
(*                     ==> norm(e z)                                         *)
(*                         <= (&8 / (R - r) pow 2 +                          *)
(*                             inv((&1 - R) * log(inv R)) +                  *)
(*                             inv((r - q) * log(inv R))) * log M / d) /\    *)
(*                (!z. norm(z - a) < r * d /\ ~(f z = Cx(&0))                *)
(*                     ==> complex_derivative f z / f z =                    *)
(*                         vsum {p | norm(p - a) <= r * d /\ f p = Cx(&0)}   *)
(*                              (\p. Cx(&(m p)) / (z - p)) +                 *)
(*                         e z)                                              *)
(*                                                                           *)
(* In the usual notation. xi is Riemann's entire function                    *)
(* xi(s) = (1/2) s (s - 1) pi^(-s/2) Gamma(s/2) zeta(s), riemann_xi of HOL   *)
(* Light (Multivariate/zeta_functional_equation.ml), with xi(1 - s) = xi(s)  *)
(* and xi(1) = 1/2. As in Extras/zero_ordinates.ml, the real numbers g with  *)
(* zeta(1/2 + i g) = 0 are called ordinates, and the order m(g) of zeta at   *)
(* 1/2 + i g is written out as the least k such that the k-th derivative of  *)
(* zeta at 1/2 + i g is not 0. The first theorem: there is a constant B      *)
(* such that for every T >= 2 there is a function e, holomorphic on the      *)
(* open disc |z - 1| < T, with |e(z)| <= B log T for |z - 1| <= T/2 and      *)
(*                                                                           *)
(*     xi'(z)/xi(z) = sum m(g) / (z - (1/2 + i g)) + e(z),                   *)
(*                                                                           *)
(* the sum over the ordinates g with |g| <= T, at every point z of the open  *)
(* disc that is no zero of xi. The sum is over the zeros up to the height T  *)
(* on both sides of the real axis; the set is finite (CM_ORDINATES_FINITE of *)
(* Extras/zero_pair_sums.ml). Extras/xi_partial_fractions.ml derives from    *)
(* this formula the partial fractions of xi'/xi over all the zeros, as T     *)
(* tends to infinity; what it uses is that the remainder is one holomorphic  *)
(* function on a disc that contains zeros, so that Cauchy's inequality       *)
(* applies to it.                                                            *)
(*                                                                           *)
(* The second theorem says that xi has order at most 1: there is a constant  *)
(* C with |xi(s)| <= exp(C (|s| + 2) log(|s| + 2)) for all s. The third is   *)
(* function theory, without the zeta function: the local formula for the     *)
(* logarithmic derivative of an entire function, LOG_DERIVATIVE_LOCAL_DISC   *)
(* of Extras/von_koch_disc.ml, with its remainder as a holomorphic function. *)
(* Let f be entire, f(a) <> 0, |f| <= M |f(a)| on the circle |z - a| = d,    *)
(* and q < r < R < 1 with 0 < r. Then the zeros of f in the closed disc      *)
(* |p - a| <= r d are finitely many, and with m(p) the order of f at p       *)
(* (said as in that file: (z - p) f'(z)/f(z) tends to m(p) at p)             *)
(*                                                                           *)
(*     f'(z)/f(z) = sum m(p) / (z - p) + e(z),                               *)
(*                                                                           *)
(* the sum over the zeros p with |p - a| <= r d, at the points z of the      *)
(* open disc |z - a| < r d that are no zeros, where e is holomorphic on the  *)
(* open disc and                                                             *)
(*                                                                           *)
(*     |e(z)| <= (8 / (R - r)^2 + 1 / ((1 - R) log(1/R))                     *)
(*                              + 1 / ((r - q) log(1/R))) log M / d          *)
(*                                                                           *)
(* for |z - a| <= q d. A zero on the circle |p - a| = r d has its term in    *)
(* the sum, and a zero of order two has the term 2 / (z - p).                *)
(*                                                                           *)
(* Where the Riemann hypothesis enters. It is a theorem of this repository   *)
(* (RH_MAIN_RIEMANN_HYPOTHESIS, RH/riemann_hypothesis.ml), so the statements *)
(* have no hypothesis. It is used in the form that a zero of xi has the      *)
(* real part 1/2 (RH_XI_ZEROS of Extras/riemann_hypothesis_forms.ml), in     *)
(* two places. A point p with Re p = 1/2 has |p - 1| <= sqrt(T^2 + 1/4) if   *)
(* and only if |Im p| <= T, so the zeros of xi in the closed disc of radius  *)
(* sqrt(T^2 + 1/4) about 1 are its zeros up to the height T: the discs       *)
(* about 1 cut the zeros at a height, the same on both sides of the real     *)
(* axis (XI_ZEROS_DISC). And these zeros are the points 1/2 + i g, so that   *)
(* a sum over them is a sum over the ordinates (CM_ZERO_SUM_ORDINATES of     *)
(* Extras/zero_pair_sums.ml). The centre of the discs is 1 because           *)
(* xi(1) = 1/2 is not 0. XI_GROWTH and XI_LOG_DERIVATIVE_REMAINDER use no    *)
(* hypothesis.                                                               *)
(*                                                                           *)
(* The classical theorems. That xi is an entire function of order 1 and a    *)
(* product over its zeros: see J. Hadamard (1893); the partial fractions of  *)
(* the logarithmic derivative over the zeros: see H. von Mangoldt, "Zu       *)
(* Riemanns Abhandlung 'Ueber die Anzahl der Primzahlen unter einer          *)
(* gegebenen Groesse'", Journal fuer die reine und angewandte Mathematik     *)
(* 114 (1895), 255-305. They hold without hypothesis, for the zeros in the   *)
(* critical strip. What is proved here is a local form for the zeros on the  *)
(* critical line, which by the hypothesis are all the zeros of xi. The       *)
(* local formula for an entire function is one of the lemmas of section 6.1  *)
(* of H. L. Montgomery and R. C. Vaughan, Multiplicative number theory I,    *)
(* as the head of Extras/von_koch_disc.ml says. The constants B and C are    *)
(* only said to exist. Not proved here: that the order of xi is exactly 1,   *)
(* and anything for the zeros of an L-function.                              *)
(*                                                                           *)
(* The proofs, in the order of the file.                                     *)
(*                                                                           *)
(* Removable singularities (XI_REMOVABLE_FINITE). Let f be holomorphic on    *)
(* an open set s without the points of a finite set k, and let               *)
(* (z - p) f(z) tend to 0 at every point p of k. Then f agrees on s without  *)
(* k with a function that is holomorphic on s. For one point this is         *)
(* Riemann's theorem in the form HOLOMORPHIC_ON_EXTEND_LIM of                *)
(* Multivariate/cauchy.ml. The induction takes a point p out of k: the       *)
(* statement for k on the open set s without p gives a function g, and       *)
(* (z - p) g(z) tends to 0 at p because g agrees with f near p.              *)
(*                                                                           *)
(* The local formula with a holomorphic remainder                            *)
(* (XI_LOG_DERIVATIVE_REMAINDER). LOG_DERIVATIVE_LOCAL_DISC gives a list     *)
(* w_1, ..., w_n of zeros of f in the disc |z - a| <= R d that contains      *)
(* every zero of that disc, with n log(1/R) <= log M, such that              *)
(* f'/f - sum 1/(z - w_i) is at most K log M / d,                            *)
(* K = 8 / (R - r)^2 + 1 / ((1 - R) log(1/R)), at the points of the disc     *)
(* |z - a| <= r d that are no zeros, and such that for |p - a| <= r d the    *)
(* number m(p) of the i with w_i = p is the limit of (z - p) f'(z)/f(z) at   *)
(* p. The sum of the 1/(z - w_i) over the i with |w_i - a| <= r d is the     *)
(* sum of the m(p)/(z - p) over the zeros p of the disc |p - a| <= r d: a    *)
(* sum over a list is the sum over its image, each point as often as it      *)
(* occurs (VSUM_IMAGE_GEN). Let h(z) be the sum of the 1/(z - w_i) over the  *)
(* other i, those with |w_i - a| > r d; the list does not say how often      *)
(* such a point occurs in it. The function e0 = f'/f - sum m(p)/(z - p) is   *)
(* holomorphic on the open disc |z - a| < r d without the zeros, and         *)
(* (z - p) e0(z) tends to m(p) - m(p) = 0 at every zero p of the closed      *)
(* disc: (z - p) (sum 1/(z - w_i) - h(z)) tends to m(p), as h is continuous  *)
(* at p (VK_SIMPLE_POLES_LIMIT of Extras/von_koch_disc.ml). So e0 agrees     *)
(* off the zeros with a function e that is holomorphic on the open disc. At  *)
(* a point z with |z - a| <= q d that is no zero,                            *)
(* e(z) = (f'/f - sum 1/(z - w_i)) + h(z), and h has at most                 *)
(* n <= log M / log(1/R) terms, each at most 1 / ((r - q) d). A zero z with  *)
(* |z - a| <= q d gets the bound by continuity: the other zeros keep a       *)
(* distance from z (FINITE_SET_AVOID), and z is a limit point of the disc    *)
(* |z - a| <= q d, which contains the point a <> z (LIMPT_OF_CONVEX,         *)
(* LIM_NORM_UBOUND).                                                         *)
(*                                                                           *)
(* The growth of xi. For x >= 1, Gamma(x) <= x^x = exp(x log x)              *)
(* (XI_GAMMA_GROWTH): Gamma is at most 1 on [1,2] (GAMMA_LE_MAX of           *)
(* Multivariate/gamma.ml), and for x > 2                                     *)
(* Gamma(x) = (x - 1) Gamma(x - 1) <= (x - 1) (x - 1)^(x - 1) <= x^x. Let    *)
(* Re s >= 1/2 and v = |s| + 1. Then xi(s) = (s/2) pi^(-s/2) Gamma(s/2) Z(s) *)
(* with Z = rh_zeta_continuation, the entire function (s - 1) zeta(s)        *)
(* (RVM_XI_FACTOR of Extras/zero_counting.ml); |s/2| <= v;                   *)
(* |pi^(-s/2)| <= 1; |Gamma(s/2)| <= Gamma(Re s / 2) (NORM_CGAMMA_LE_GAMMA   *)
(* of Multivariate/mellin.ml), which is at most Gamma(1/4) + 1 if Re s <= 2  *)
(* (GAMMA_CONVEX_BOUND) and at most exp(v log v) otherwise; and              *)
(* |Z(s)| <= 1 + 11 |s| |s - 1| <= 12 v^2 (VK_XI_GROWTH of                   *)
(* Extras/von_koch_zeta.ml). So                                              *)
(*   |xi(s)| <= 12 (Gamma(1/4) + 2) v^3 exp(v log v)                         *)
(*           <= v^(N + 3) exp(v log v) <= exp((N + 4) v log v)               *)
(* with a natural number N such that 12 (Gamma(1/4) + 2) <= (3/2)^N, as      *)
(* v >= 3/2 (XI_GROWTH_RIGHT). For Re s < 1/2, xi(s) = xi(1 - s)             *)
(* (RIEMANN_XI_REFLECT), and |1 - s| + 1 <= |s| + 2.                         *)
(*                                                                           *)
(* The zeros of xi. xi(z) = 0 if and only if Z(z) = 0 and Re z > 0           *)
(* (XI_ZERO_Z, from RH_XI_EQ_0 and ZETA_NONZERO of 100/pnt.ml, without the   *)
(* hypothesis); the disc and the height (XI_LINE_DISC) and the zeros of xi   *)
(* in the closed disc of radius sqrt(T^2 + 1/4) about 1 (XI_ZEROS_DISC) are  *)
(* as said above. For Re p > 0, (z - p) xi'(z)/xi(z) tends at p to the       *)
(* order of Z at p, rh_primes_zeta_order p (XI_ORDER_LIMIT): near p,         *)
(* xi = exp(A) Z with A = rvm_gamma_log of Extras/zero_counting.ml, so       *)
(* xi'/xi = A' + Z'/Z (VK_LOG_DERIVATIVE_MUL of Extras/von_koch_disc.ml),    *)
(* and (z - p) Z'(z)/Z(z) tends to the order (VK_ORDER and VK_XI_ORDER of    *)
(* Extras/von_koch_zeta.ml).                                                 *)
(*                                                                           *)
(* The local formula for xi (XI_LOCAL_REMAINDER). Take                       *)
(* XI_LOG_DERIVATIVE_REMAINDER with f = xi, a = 1, d = 2 sqrt(T^2 + 1/4),    *)
(* R = 3/4, r = 1/2, q = 1/4 and M = 2 exp(|C| (d + 3) log(d + 3)), C the    *)
(* constant of XI_GROWTH: xi(1) = 1/2 (RIEMANN_XI_1), and |z| + 2 <= d + 3   *)
(* on the circle |z - 1| = d. Then r d = sqrt(T^2 + 1/4) > T and             *)
(* q d >= T/2. The zeros of the closed disc of radius r d are the zeros p    *)
(* of Z with Re p > 0 and |Im p| <= T, the number m(p) is                    *)
(* rh_primes_zeta_order p because a limit is unique (LIM_UNIQUE), and the    *)
(* sum of the m(p)/(z - p) over these zeros is the sum over the ordinates    *)
(* (CM_ZERO_SUM_ORDINATES of Extras/zero_pair_sums.ml). For T >= 2,          *)
(* 2 T < d <= 2 T + 1, and log M / d <= (1 + 6 |C|) log T, as                *)
(* log 2 <= log T, d + 3 <= 2 d and d + 3 <= 4 T <= T^3. So                  *)
(* B = |K| (1 + 6 |C|) serves, K the constant of the general formula at      *)
(* these radii.                                                              *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   XI_REMOVABLE_FINITE  removable singularities at finitely many points    *)
(*   XI_GAMMA_GROWTH      Gamma(x) <= exp(x log x) for x >= 1                *)
(*   XI_GROWTH_RIGHT      the growth of xi in the half-plane Re s >= 1/2     *)
(*   XI_ZERO_Z            the zeros of xi are the zeros of Z with Re > 0     *)
(*   XI_LINE_DISC         on the critical line: |p - 1| <= sqrt(T^2 + 1/4)   *)
(*                        if and only if |Im p| <= T                         *)
(*   XI_ZEROS_DISC        the zeros of xi in that disc about 1 are the       *)
(*                        zeros of Z with Re > 0 up to the height T          *)
(*   XI_ORDER_LIMIT       (z - p) xi'(z)/xi(z) tends at p to the order of    *)
(*                        Z at p, for Re p > 0                               *)
(*                                                                           *)
(* Needs: Extras/zero_pair_sums.ml (CM_ZERO_SUM_ORDINATES),                  *)
(* Extras/zero_counting.ml (RVM_XI_FACTOR, rvm_gamma_log,                    *)
(* RVM_GAMMA_LOG_EXP, RVM_GAMMA_LOG_HOLOMORPHIC),                            *)
(* Extras/riemann_hypothesis_forms.ml (RH_XI_EQ_0, RH_XI_ZEROS),             *)
(* Extras/von_koch_zeta.ml (VK_XI_GROWTH, VK_ORDER, VK_XI_ORDER,             *)
(* VK_XI_ADMISSIBLE), Extras/von_koch_disc.ml                                *)
(* (LOG_DERIVATIVE_LOCAL_DISC, VK_SIMPLE_POLES_LIMIT,                        *)
(* VK_LOG_DERIVATIVE_MUL), RH/rh_primes_zeta.ml (rh_primes_zeta_order,       *)
(* RH_PRIMES_ZETA_XI_ZERO, RH_PRIMES_ZETA_XI_HOLOMORPHIC) and                *)
(* RH/rh_rational.ml (rh_zeta_continuation). Of HOL Light, all in that       *)
(* load: Multivariate/zeta_functional_equation.ml (riemann_xi with           *)
(* HOLOMORPHIC_ON_RIEMANN_XI, RIEMANN_XI_REFLECT, RIEMANN_XI_1),             *)
(* Multivariate/mellin.ml (NORM_CGAMMA_LE_GAMMA), Multivariate/gamma.ml      *)
(* (gamma with GAMMA_LE_MAX, GAMMA_CONVEX_BOUND, GAMMA_RECURRENCE,           *)
(* GAMMA_FACT, GAMMA_POS_LT), Multivariate/cauchy.ml                         *)
(* (HOLOMORPHIC_ON_EXTEND_LIM, HOLOMORPHIC_COMPLEX_DERIVATIVE),              *)
(* Multivariate/canal.ml (holomorphic functions; HOLOMORPHIC_ON_VSUM,        *)
(* COMPLEX_DIFF_CHAIN_AT), Multivariate/transcendentals.ml (log with         *)
(* LOG_MONO_LE_IMP, LOG_POS, LOG_POW, LOG_MUL; NORM_CPOW_REAL;               *)
(* PI_APPROX_32), Multivariate/convex.ml (LIMPT_OF_CONVEX),                  *)
(* Multivariate/topology.ml (LIM_UNIQUE, LIM_NORM_UBOUND,                    *)
(* LIM_TRANSFORM_WITHIN_OPEN, FINITE_SET_AVOID, CONTINUOUS_VSUM),            *)
(* Multivariate/vectors.ml (VSUM_IMAGE_GEN, VSUM_CASES, VSUM_NORM_BOUND),    *)
(* 100/pnt.ml (ZETA_NONZERO) and the core (REAL_ARCH_POW, REAL_LE_LSQRT,     *)
(* REAL_LT_RSQRT, FINITE_INDUCT_STRONG).                                     *)
(* Priority: complex.                                                        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/zero_pair_sums.ml";;
type_invention_error := false;;
needs "Extras/zero_counting.ml";;
type_invention_error := false;;
needs "Extras/riemann_hypothesis_forms.ml";;
type_invention_error := false;;
needs "Extras/von_koch_zeta.ml";;
type_invention_error := false;;
needs "Extras/von_koch_disc.ml";;
type_invention_error := false;;
needs "RH/rh_primes_zeta.ml";;
type_invention_error := false;;
needs "RH/rh_rational.ml";;
type_invention_error := false;;
needs "Multivariate/zeta_functional_equation.ml";;
type_invention_error := false;;
needs "Multivariate/mellin.ml";;
type_invention_error := false;;
needs "Multivariate/gamma.ml";;
type_invention_error := false;;
needs "Multivariate/cauchy.ml";;
type_invention_error := false;;
needs "Multivariate/transcendentals.ml";;
type_invention_error := false;;
needs "100/pnt.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Removable singularities at finitely many points. If f is holomorphic on   *)
(* an open set s without the points of a finite set k, and (z - p) f(z)      *)
(* tends to 0 at every point p of k, then f agrees on s without k with a     *)
(* function that is holomorphic on s. By induction on k, for all open sets   *)
(* at once: for p and k, the statement for k on the open set s without p     *)
(* gives g; if p is in s, then (z - p) g(z) tends to 0 at p, because g       *)
(* agrees with f on the open set s without k, which contains p, except at    *)
(* p; and Riemann's theorem for the point p (HOLOMORPHIC_ON_EXTEND_LIM)      *)
(* extends g to s.                                                           *)
(* ------------------------------------------------------------------------- *)

let XI_REMOVABLE_FINITE = prove
 (`!f s k. open s /\ FINITE k /\ f holomorphic_on (s DIFF k) /\
           (!p. p IN k ==> ((\z. (z - p) * f z) --> Cx(&0)) (at p))
           ==> ?g. g holomorphic_on s /\ (!z. z IN s DIFF k ==> g z = f z)`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `!k. FINITE k
        ==> !s. open s /\ f holomorphic_on (s DIFF k) /\
                (!p. p IN k ==> ((\z. (z - p) * f z) --> Cx(&0)) (at p))
                ==> ?g. g holomorphic_on s /\
                        (!z. z IN s DIFF k ==> g z = f z)`
   (fun th -> MESON_TAC[th]) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[DIFF_EMPTY] THEN MESON_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:complex`; `k:complex->bool`] THEN STRIP_TAC THEN
  X_GEN_TAC `s:complex->bool` THEN REWRITE_TAC[FORALL_IN_INSERT] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s DELETE (p:complex)`) THEN
  ASM_SIMP_TAC[OPEN_DELETE;
               SET_RULE `(s DELETE (p:A)) DIFF k = s DIFF (p INSERT k)`] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC) THEN
  ASM_CASES_TAC `(p:complex) IN s` THENL
   [ALL_TAC;
    EXISTS_TAC `g:complex->complex` THEN
    ASM_MESON_TAC[SET_RULE `~((p:A) IN s) ==> s DELETE p = s`]] THEN
  MP_TAC(ISPECL [`g:complex->complex`; `p:complex`; `s:complex->bool`]
    HOLOMORPHIC_ON_EXTEND_LIM) THEN
  ASM_SIMP_TAC[INTERIOR_OPEN] THEN
  MATCH_MP_TAC(TAUT `q /\ (p ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC LIM_TRANSFORM_WITHIN_OPEN THEN
    MAP_EVERY EXISTS_TAC
     [`\z. (z - p) * (f:complex->complex) z`; `s DIFF (k:complex->bool)`] THEN
    ASM_SIMP_TAC[OPEN_DIFF; FINITE_IMP_CLOSED; IN_DIFF] THEN
    X_GEN_TAC `z:complex` THEN STRIP_TAC THEN AP_TERM_TAC THEN
    CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `h:complex->complex` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:complex` THEN
    STRIP_TAC THEN TRANS_TAC EQ_TRANS `(g:complex->complex) z` THEN
    CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The local formula for the logarithmic derivative of an entire function    *)
(* with a holomorphic remainder, from LOG_DERIVATIVE_LOCAL_DISC of           *)
(* Extras/von_koch_disc.ml at the same f, a, d, M, r, R. Let w_1, ..., w_n   *)
(* be its list, k the set of the zeros p of f with |p - a| <= r d, and t     *)
(* the set of the i with |w_i - a| > r d. The sum of the 1/(z - w_i) over    *)
(* all i is the sum over k of the m(p)/(z - p), m(p) the number of the i     *)
(* with w_i = p, plus the sum over t (VSUM_CASES, VSUM_IMAGE_GEN). The sum   *)
(* over t is continuous at the points of the disc |p - a| <= r d. So         *)
(* f'/f minus the sum over k is holomorphic on the open disc without k,      *)
(* and multiplied by z - p it tends to m(p) - m(p) = 0 at every p of k       *)
(* (VK_SIMPLE_POLES_LIMIT): XI_REMOVABLE_FINITE gives the function e. For    *)
(* |z - a| <= q d, f z <> 0, e(z) is the remainder of                        *)
(* LOG_DERIVATIVE_LOCAL_DISC plus the sum over t, which has at most          *)
(* n <= log M / log(1/R) terms of size at most 1 / ((r - q) d). At a zero z  *)
(* with |z - a| <= q d the bound is the limit of the bounds at the points    *)
(* of that disc near z, which are no zeros (FINITE_SET_AVOID,                *)
(* LIM_NORM_UBOUND).                                                         *)
(* ------------------------------------------------------------------------- *)

let XI_LOG_DERIVATIVE_REMAINDER = prove
 (`!f a d M q r R.
      f holomorphic_on (:complex) /\ &0 < d /\ ~(f a = Cx(&0)) /\
      (!z. norm(z - a) = d ==> norm(f z) <= M * norm(f a)) /\
      &0 < r /\ r < R /\ R < &1 /\ q < r
      ==> ?m e. FINITE {p | norm(p - a) <= r * d /\ f p = Cx(&0)} /\
                (!p. norm(p - a) <= r * d
                     ==> ((\z. (z - p) * complex_derivative f z / f z) -->
                          Cx(&(m p))) (at p)) /\
                e holomorphic_on ball(a,r * d) /\
                (!z. norm(z - a) <= q * d
                     ==> norm(e z)
                         <= (&8 / (R - r) pow 2 +
                             inv((&1 - R) * log(inv R)) +
                             inv((r - q) * log(inv R))) * log M / d) /\
                (!z. norm(z - a) < r * d /\ ~(f z = Cx(&0))
                     ==> complex_derivative f z / f z =
                         vsum {p | norm(p - a) <= r * d /\ f p = Cx(&0)}
                              (\p. Cx(&(m p)) / (z - p)) +
                         e z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`f:complex->complex`; `a:complex`; `d:real`; `M:real`;
                `r:real`; `R:real`] LOG_DERIVATIVE_LOCAL_DISC) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "@n w. w1 w2 w3 w4 w5" THEN
  SUBGOAL_THEN
   `&0 < log(inv R) /\ q * d < r * d /\ r * d <= R * d /\ &0 < (r - q) * d`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_RMUL; REAL_LE_RMUL; REAL_LT_IMP_LE; REAL_LT_MUL;
                 REAL_SUB_LT] THEN
    MATCH_MP_TAC LOG_POS_LT THEN MATCH_MP_TAC REAL_INV_1_LT THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `k = {p | norm(p - a) <= r * d /\ (f:complex->complex) p = Cx(&0)}` THEN
  ABBREV_TAC
   `t = {i | i IN 1..n /\ ~(norm((w:num->complex) i - a) <= r * d)}` THEN
  SUBGOAL_THEN
   `(!p. p IN k <=> norm(p - a) <= r * d /\ (f:complex->complex) p = Cx(&0)) /\
    (!z. z IN ball(a:complex,r * d) <=> norm(z - a) < r * d) /\
    (!z. z IN cball(a:complex,q * d) <=> norm(z - a) <= q * d) /\
    (!i. i IN t <=> (1 <= i /\ i <= n) /\
                    ~(norm((w:num->complex) i - a) <= r * d))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["k"; "t"] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_BALL; IN_CBALL; IN_NUMSEG;
                ONCE_REWRITE_RULE[DIST_SYM] dist];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(k:complex->bool) /\ FINITE(t:num->bool)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `IMAGE (w:num->complex) (1..n)` THEN
      SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG] THEN
      ASM_REWRITE_TAC[SUBSET; IN_IMAGE; IN_NUMSEG] THEN
      ASM_MESON_TAC[REAL_LE_TRANS];
      EXPAND_TAC "t" THEN SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. vsum(1..n) (\i. inv(z - (w:num->complex) i)) =
        vsum k (\p. Cx(&(CARD {i | 1 <= i /\ i <= n /\ w i = p})) /
                    (z - p)) +
        vsum t (\i. inv(z - w i))`
  (LABEL_TAC "split") THENL
   [X_GEN_TAC `z:complex` THEN
    MP_TAC(ISPECL
     [`1..n`; `\i. norm((w:num->complex) i - a) <= r * d`;
      `\i. inv(z - (w:num->complex) i)`; `\i. inv(z - (w:num->complex) i)`]
     VSUM_CASES) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG; COND_ID] THEN DISCH_THEN SUBST1_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand)
       (ISPEC `w:num->complex` VSUM_IMAGE_GEN) o lhand o snd) THEN
    SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `IMAGE (w:num->complex) {i | i IN 1..n /\ norm(w i - a) <= r * d} = k`
    SUBST1_TAC THENL
     [EXPAND_TAC "k" THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; IN_NUMSEG] THEN
      MAP_EVERY (fun l -> USE_THEN l MP_TAC) ["w1"; "w3"] THEN
      UNDISCH_TAC `r * d <= R * d` THEN MESON_TAC[REAL_LE_TRANS];
      ALL_TAC] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `p:complex` THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `{x | x IN {i | i IN 1..n /\ norm((w:num->complex) i - a) <= r * d} /\
           w x = p} =
      {i | i IN 1..n /\ w i = p}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `vsum {i | i IN 1..n /\ (w:num->complex) i = p} (\i. inv(z - p))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN SIMP_TAC[IN_ELIM_THM];
      SIMP_TAC[VSUM_CONST; FINITE_RESTRICT; FINITE_NUMSEG] THEN
      REWRITE_TAC[COMPLEX_CMUL; complex_div; IN_NUMSEG; CONJ_ASSOC]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. norm(p - a) <= r * d
        ==> (\z. --vsum t (\i. inv(z - (w:num->complex) i))) continuous at p`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:complex` THEN DISCH_TAC THEN MATCH_MP_TAC CONTINUOUS_NEG THEN
    MATCH_MP_TAC CONTINUOUS_VSUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC CONTINUOUS_COMPLEX_INV_AT THEN
    SIMP_TAC[CONTINUOUS_SUB; CONTINUOUS_AT_ID; CONTINUOUS_CONST] THEN
    REWRITE_TAC[COMPLEX_SUB_0] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\z. complex_derivative f z / f z -
         vsum k (\p. Cx(&(CARD {i | 1 <= i /\ i <= n /\
                                    (w:num->complex) i = p})) / (z - p))`;
    `ball(a:complex,r * d)`; `k:complex->bool`] XI_REMOVABLE_FINITE) THEN
  ASM_REWRITE_TAC[OPEN_BALL] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN CONJ_TAC THENL
       [MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN
        ASM_REWRITE_TAC[ETA_AX; IN_DIFF] THEN
        CONJ_TAC THENL [ALL_TAC; CONJ_TAC] THENL
         [MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN EXISTS_TAC `(:complex)` THEN
          ASM_SIMP_TAC[HOLOMORPHIC_COMPLEX_DERIVATIVE; OPEN_UNIV;
                       SUBSET_UNIV];
          ASM_MESON_TAC[HOLOMORPHIC_ON_SUBSET; SUBSET_UNIV];
          MESON_TAC[REAL_LT_IMP_LE]];
        MATCH_MP_TAC HOLOMORPHIC_ON_VSUM THEN ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `p:complex` THEN STRIP_TAC THEN
        MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN
        SIMP_TAC[HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_ID;
                 HOLOMORPHIC_ON_CONST] THEN
        ASM_REWRITE_TAC[COMPLEX_SUB_0; IN_DIFF] THEN ASM_MESON_TAC[]];
      X_GEN_TAC `p:complex` THEN STRIP_TAC THEN
      MP_TAC(ISPECL
       [`w:num->complex`; `n:num`; `p:complex`;
        `\z. --vsum t (\i. inv(z - (w:num->complex) i))`]
       VK_SIMPLE_POLES_LIMIT) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      USE_THEN "w5" (MP_TAC o SPEC `p:complex`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[IMP_IMP] THEN DISCH_THEN(MP_TAC o MATCH_MP LIM_SUB) THEN
      REWRITE_TAC[COMPLEX_SUB_REFL] THEN MATCH_MP_TAC EQ_IMP THEN
      AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
      USE_THEN "split" (fun th -> REWRITE_TAC[th]) THEN
      CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:complex->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e"))) THEN
  EXISTS_TAC `\p. CARD {i | 1 <= i /\ i <= n /\ (w:num->complex) i = p}` THEN
  EXISTS_TAC `e:complex->complex` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `b /\ (b ==> a) ==> a /\ b`) THEN CONJ_TAC THENL
   [X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
    REMOVE_THEN "e" (MP_TAC o SPEC `z:complex`) THEN
    ASM_REWRITE_TAC[IN_DIFF] THEN DISCH_THEN SUBST1_TAC THEN
    CONV_TAC COMPLEX_RING;
    DISCH_THEN(LABEL_TAC "f")] THEN
  SUBGOAL_THEN
   `!z. norm(z - a) <= q * d /\ ~((f:complex->complex) z = Cx(&0))
        ==> norm((e:complex->complex) z)
            <= (&8 / (R - r) pow 2 + inv((&1 - R) * log(inv R)) +
                inv((r - q) * log(inv R))) * log M / d`
  (LABEL_TAC "nz") THENL
   [X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
    SUBGOAL_THEN `norm(z - a) < r * d` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `(e:complex->complex) z =
      (complex_derivative f z / f z -
       vsum(1..n) (\i. inv(z - (w:num->complex) i))) +
      vsum t (\i. inv(z - w i))`
    SUBST1_TAC THENL
     [USE_THEN "f" (MP_TAC o SPEC `z:complex`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "split" (fun th -> REWRITE_TAC[th]) THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS
     `(&8 / (R - r) pow 2 + inv((&1 - R) * log(inv R))) * log M / d +
      &n * inv((r - q) * d)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(NORM_ARITH
       `norm(x:complex) <= a /\ norm y <= b ==> norm(x + y) <= a + b`) THEN
      CONJ_TAC THENL
       [USE_THEN "w4" MATCH_MP_TAC THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
        ALL_TAC] THEN
      TRANS_TAC REAL_LE_TRANS `&(CARD(t:num->bool)) * inv((r - q) * d)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC VSUM_NORM_BOUND THEN ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `i:num` THEN STRIP_TAC THEN
        REWRITE_TAC[COMPLEX_NORM_INV] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
        ASM_REWRITE_TAC[REAL_SUB_RDISTRIB] THEN
        MATCH_MP_TAC(NORM_ARITH
         `~(norm(w - a:complex) <= x) /\ norm(z - a) <= y
          ==> x - y <= norm(z - w)`) THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC REAL_LE_RMUL THEN
        ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE; REAL_OF_NUM_LE] THEN
        TRANS_TAC LE_TRANS `CARD(1..n)` THEN CONJ_TAC THENL
         [MATCH_MP_TAC CARD_SUBSET THEN EXPAND_TAC "t" THEN
          REWRITE_TAC[FINITE_NUMSEG] THEN SET_TAC[];
          REWRITE_TAC[CARD_NUMSEG_1; LE_REFL]]];
      MATCH_MP_TAC(REAL_ARITH
       `x <= c * l ==> (a + b) * l + x <= (a + b + c) * l`) THEN
      SUBGOAL_THEN
       `&n * inv((r - q) * d) =
        inv((r - q) * log(inv R)) * (&n * log(inv R)) / d`
      SUBST1_TAC THENL
       [MAP_EVERY UNDISCH_TAC [`&0 < log(inv R)`; `q:real < r`; `&0 < d`] THEN
        CONV_TAC REAL_FIELD;
        MATCH_MP_TAC REAL_LE_LMUL THEN
        ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LE_MUL; REAL_LT_IMP_LE;
                     REAL_SUB_LE; REAL_LE_DIV2_EQ]]];
    ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  ASM_CASES_TAC `(f:complex->complex) z = Cx(&0)` THENL
   [ALL_TAC; ASM_MESON_TAC[]] THEN
  MATCH_MP_TAC(ISPEC `at (z:complex) within cball(a:complex,q * d)`
    LIM_NORM_UBOUND) THEN
  EXISTS_TAC `e:complex->complex` THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[TRIVIAL_LIMIT_WITHIN] THEN
    MP_TAC(ISPECL [`cball(a:complex,q * d)`; `z:complex`]
      LIMPT_OF_CONVEX) THEN
    ASM_REWRITE_TAC[CONVEX_CBALL] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC(SET_RULE `(a:complex) IN s /\ ~(a = z) ==> ~(s = {z})`) THEN
    ASM_REWRITE_TAC[COMPLEX_SUB_REFL; COMPLEX_NORM_0] THEN
    CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
    MP_TAC(ISPEC `z - a:complex` NORM_POS_LE) THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[GSYM CONTINUOUS_WITHIN] THEN
    MATCH_MP_TAC CONTINUOUS_AT_WITHIN THEN
    MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
    EXISTS_TAC `ball(a:complex,r * d)` THEN ASM_REWRITE_TAC[OPEN_BALL] THEN
    ASM_REAL_ARITH_TAC;
    REWRITE_TAC[EVENTUALLY_WITHIN] THEN
    MP_TAC(ISPECL [`z:complex`; `k:complex->bool`] FINITE_SET_AVOID) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `dl:real` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:complex` THEN REWRITE_TAC[GSYM DIST_NZ] THEN STRIP_TAC THEN
    USE_THEN "nz" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:complex`) THEN
    ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[DIST_SYM] THEN
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The gamma function on the real axis: Gamma(x) <= x^x = exp(x log x) for   *)
(* x >= 1. By induction on n for 1 <= x <= n + 2. On [1,2] Gamma is at       *)
(* most max(Gamma(1), Gamma(2)) = 1 (GAMMA_LE_MAX), and exp(x log x) >= 1.   *)
(* For n + 2 < x <= n + 3, Gamma(x) = (x - 1) Gamma(x - 1)                   *)
(* (GAMMA_RECURRENCE) is at most                                             *)
(* (x - 1) exp((x - 1) log(x - 1)) = exp(x log(x - 1)) <= exp(x log x).      *)
(* ------------------------------------------------------------------------- *)

let XI_GAMMA_GROWTH = prove
 (`!x. &1 <= x ==> gamma x <= exp(x * log x)`,
  SUBGOAL_THEN
   `!n x. &1 <= x /\ x <= &n + &2 ==> gamma x <= exp(x * log x)`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [X_GEN_TAC `x:real` THEN REWRITE_TAC[REAL_ADD_LID] THEN STRIP_TAC THEN
      TRANS_TAC REAL_LE_TRANS `&1` THEN CONJ_TAC THENL
       [MP_TAC(SPECL [`&1`; `&2`; `x:real`] GAMMA_LE_MAX) THEN
        ASM_REWRITE_TAC[REAL_LT_01; GAMMA_1] THEN
        MP_TAC(SPEC `1` GAMMA_FACT) THEN CONV_TAC NUM_REDUCE_CONV THEN
        DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC;
        MP_TAC(SPEC `x * log x` REAL_EXP_LE_X) THEN
        MP_TAC(SPECL [`x:real`; `log x`] REAL_LE_MUL) THEN
        MP_TAC(SPEC `x:real` LOG_POS) THEN ASM_REAL_ARITH_TAC];
      X_GEN_TAC `x:real` THEN REWRITE_TAC[GSYM REAL_OF_NUM_SUC] THEN
      STRIP_TAC THEN MP_TAC(SPEC `n:num` REAL_POS) THEN DISCH_TAC THEN
      ASM_CASES_TAC `x <= &n + &2` THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x - &1`) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(SPEC `x - &1` GAMMA_RECURRENCE) THEN
      REWRITE_TAC[REAL_ARITH `x - &1 + &1 = x`] THEN
      COND_CASES_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
      TRANS_TAC REAL_LE_TRANS `(x - &1) * exp((x - &1) * log(x - &1))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
        ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(x - &1) * exp((x - &1) * log(x - &1)) = exp(x * log(x - &1))`
      SUBST1_TAC THENL
       [SUBGOAL_THEN
         `x * log(x - &1) = log(x - &1) + (x - &1) * log(x - &1)`
        SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
        REWRITE_TAC[REAL_EXP_ADD] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC EXP_LOG THEN ASM_REAL_ARITH_TAC;
        REWRITE_TAC[REAL_EXP_MONO_LE] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
        CONJ_TAC THENL
         [ASM_REAL_ARITH_TAC;
          MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC]]];
    GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(SPEC `x:real` REAL_ARCH_SIMPLE) THEN
    DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `n:num` THEN
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The growth of xi in the half-plane Re s >= 1/2. Let v = |s| + 1 >= 3/2    *)
(* and E = exp(v log v) >= 1. In xi(s) = (s/2) pi^(-s/2) Gamma(s/2) Z(s)     *)
(* (RVM_XI_FACTOR) the four factors are at most v, 1, Gamma(1/4) + 1 + E     *)
(* and 12 v^2: |pi^(-s/2)| = exp(-(Re s / 2) log pi) (NORM_CPOW_REAL);       *)
(* |Gamma(s/2)| <= Gamma(Re s / 2) (NORM_CGAMMA_LE_GAMMA), which is at most  *)
(* Gamma(1/4) + Gamma(1) for Re s / 2 <= 1 (GAMMA_CONVEX_BOUND) and at most  *)
(* exp(x log x) <= E with x = Re s / 2 <= v otherwise (XI_GAMMA_GROWTH);     *)
(* |Z(s)| <= 1 + 11 |s| |s - 1| <= 12 v^2 (VK_XI_GROWTH). As                 *)
(* Gamma(1/4) + 1 + E <= (Gamma(1/4) + 2) E, the product is at most          *)
(* 12 (Gamma(1/4) + 2) v^3 E <= (3/2)^N v^3 E <= v^(N + 3) E                 *)
(* = exp((N + 3) log v + v log v) <= exp((N + 4) v log v), for a natural     *)
(* number N with 12 (Gamma(1/4) + 2) < (3/2)^N (REAL_ARCH_POW).              *)
(* ------------------------------------------------------------------------- *)

let XI_GROWTH_RIGHT = prove
 (`?C. &0 <= C /\
       !s. &1 / &2 <= Re s
           ==> norm(riemann_xi s)
               <= exp(C * (norm s + &1) * log(norm s + &1))`,
  MP_TAC(SPECL [`&3 / &2`; `&12 * (gamma(&1 / &4) + &2)`] REAL_ARCH_POW) THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  EXISTS_TAC `&N + &4` THEN CONJ_TAC THENL
   [MP_TAC(SPEC `N:num` REAL_POS) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
  MP_TAC(SPEC `s:complex` COMPLEX_NORM_GE_RE_IM) THEN
  ABBREV_TAC `v = norm(s:complex) + &1` THEN STRIP_TAC THEN
  ABBREV_TAC `E = exp(v * log v)` THEN
  SUBGOAL_THEN `&3 / &2 <= v /\ &0 <= log v /\ &1 <= E /\
                &0 < gamma(&1 / &4)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ (a ==> b) /\ (a ==> b ==> c) /\ d
                       ==> a /\ b /\ c /\ d`) THEN
    REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      DISCH_TAC THEN MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC;
      REPEAT DISCH_TAC THEN EXPAND_TAC "E" THEN
      MP_TAC(SPEC `v * log v` REAL_EXP_LE_X) THEN
      MP_TAC(SPECL [`v:real`; `log v`] REAL_LE_MUL) THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC GAMMA_POS_LT THEN CONV_TAC REAL_RAT_REDUCE_CONV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `norm(s / Cx(&2)) <= v /\
    norm(Cx pi cpow --(s / Cx(&2))) <= &1 /\
    norm(cgamma(s / Cx(&2))) <= gamma(&1 / &4) + &1 + E /\
    norm(rh_zeta_continuation s) <= &12 * v pow 2`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_CX] THEN
      MP_TAC(ISPEC `s:complex` NORM_POS_LE) THEN ASM_REAL_ARITH_TAC;
      SIMP_TAC[NORM_CPOW_REAL; REAL_CX; RE_CX; PI_POS] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_EXP_0] THEN
      REWRITE_TAC[REAL_EXP_MONO_LE; RE_NEG; RE_DIV_CX] THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= x * y ==> --x * y <= &0`) THEN
      MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC LOG_POS THEN MP_TAC PI_APPROX_32 THEN REAL_ARITH_TAC];
      TRANS_TAC REAL_LE_TRANS `gamma(Re(s / Cx(&2)))` THEN CONJ_TAC THENL
       [MATCH_MP_TAC NORM_CGAMMA_LE_GAMMA THEN REWRITE_TAC[RE_DIV_CX] THEN
        ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[RE_DIV_CX] THEN ASM_CASES_TAC `Re s / &2 <= &1` THENL
       [MP_TAC(SPECL [`&1 / &4`; `&1`; `Re s / &2`] GAMMA_CONVEX_BOUND) THEN
        REWRITE_TAC[GAMMA_1] THEN ASM_REAL_ARITH_TAC;
        MP_TAC(SPEC `Re s / &2` XI_GAMMA_GROWTH) THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC(REAL_ARITH
         `&0 < g /\ e' <= e ==> x <= e' ==> x <= g + &1 + e`) THEN
        ASM_REWRITE_TAC[] THEN EXPAND_TAC "E" THEN
        REWRITE_TAC[REAL_EXP_MONO_LE] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
        REPEAT CONJ_TAC THENL
         [ASM_REAL_ARITH_TAC;
          ASM_REAL_ARITH_TAC;
          MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC;
          MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC]];
      TRANS_TAC REAL_LE_TRANS
       `&1 + &11 * norm(s:complex) * norm(s - Cx(&1))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC VK_XI_GROWTH THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN
       `norm(s:complex) * norm(s - Cx(&1)) <= v * v /\ &1 * &1 <= v * v`
      MP_TAC THENL
       [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
        REWRITE_TAC[NORM_POS_LE] THEN
        MP_TAC(NORM_ARITH `norm(s - Cx(&1)) <= norm s + norm(Cx(&1))`) THEN
        REWRITE_TAC[COMPLEX_NORM_CX] THEN ASM_REAL_ARITH_TAC;
        REWRITE_TAC[REAL_POW_2] THEN REAL_ARITH_TAC]];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `v * &1 * (gamma(&1 / &4) + &1 + E) * (&12 * v pow 2)` THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `&0 < Re s` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[RVM_XI_FACTOR; COMPLEX_NORM_MUL] THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL2 THEN
           ASM_SIMP_TAC[NORM_POS_LE; REAL_LE_MUL]);
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `(v:real) pow N * v pow 3 * E` THEN CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS
     `(&12 * (gamma(&1 / &4) + &2)) * v pow 3 * E` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[REAL_ARITH
       `v * &1 * a * &12 * v pow 2 <= (&12 * g) * v pow 3 * E <=>
        (&12 * v pow 3) * a <= (&12 * v pow 3) * g * E`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
         [REAL_ARITH_TAC; MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC];
        MP_TAC(SPECL [`gamma(&1 / &4) + &1`; `E - &1`] REAL_LE_MUL) THEN
        ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
       [TRANS_TAC REAL_LE_TRANS `(&3 / &2) pow N` THEN
        ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
        ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_POW_LE; ALL_TAC] THEN
        ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. v pow n = exp(&n * log v)` (fun th -> REWRITE_TAC[th])
  THENL
   [GEN_TAC THEN REWRITE_TAC[REAL_EXP_N] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC EXP_LOG THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXPAND_TAC "E" THEN REWRITE_TAC[GSYM REAL_EXP_ADD; REAL_EXP_MONO_LE] THEN
  SUBGOAL_THEN `&0 <= ((&N + &3) * log v) * (v - &1)` MP_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    MP_TAC(SPEC `N:num` REAL_POS) THEN ASM_REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The growth of xi: it has order at most 1. For Re s >= 1/2 this is         *)
(* XI_GROWTH_RIGHT; for Re s < 1/2, xi(s) = xi(1 - s) (RIEMANN_XI_REFLECT)   *)
(* with Re(1 - s) > 1/2. In both cases the point z that is used has          *)
(* |z| + 1 <= |s| + 2, and x log x increases for x >= 1.                     *)
(* ------------------------------------------------------------------------- *)

let XI_GROWTH = prove
 (`?C. !s. norm(riemann_xi s) <= exp(C * (norm s + &2) * log(norm s + &2))`,
  X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC XI_GROWTH_RIGHT THEN
  EXISTS_TAC `C:real` THEN X_GEN_TAC `s:complex` THEN
  SUBGOAL_THEN
   `?z. riemann_xi z = riemann_xi s /\ &1 / &2 <= Re z /\
        norm z + &1 <= norm s + &2`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `&1 / &2 <= Re s` THENL
     [EXISTS_TAC `s:complex` THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      EXISTS_TAC `Cx(&1) - s` THEN
      REWRITE_TAC[RIEMANN_XI_REFLECT; RE_SUB; RE_CX] THEN
      MP_TAC(NORM_ARITH `norm(Cx(&1) - s) <= norm(Cx(&1)) + norm s`) THEN
      REWRITE_TAC[COMPLEX_NORM_CX] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `a <= b ==> x <= a ==> x <= b`) THEN
  REWRITE_TAC[REAL_EXP_MONO_LE] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_REWRITE_TAC[] THEN MP_TAC(ISPEC `z:complex` NORM_POS_LE) THEN
  DISCH_TAC THEN MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The zeros of xi are the zeros of Z = rh_zeta_continuation, the entire     *)
(* function (s - 1) zeta(s), in the half-plane Re z > 0. By RH_XI_EQ_0 of    *)
(* Extras/riemann_hypothesis_forms.ml the zeros of xi are the zeros of zeta  *)
(* with 0 < Re z < 1. The point 1 is on neither side, as Z(1) = 1. At the    *)
(* other points Z(z) = 0 if and only if zeta(z) = 0 (RH_PRIMES_ZETA_XI_ZERO  *)
(* of RH/rh_primes_zeta.ml), and zeta has no zero with Re z >= 1             *)
(* (ZETA_NONZERO of 100/pnt.ml). The Riemann hypothesis is not used.         *)
(* ------------------------------------------------------------------------- *)

let XI_ZERO_Z = prove
 (`!z. riemann_xi z = Cx(&0) <=>
       rh_zeta_continuation z = Cx(&0) /\ &0 < Re z`,
  GEN_TAC THEN REWRITE_TAC[RH_XI_EQ_0] THEN
  ASM_CASES_TAC `z = Cx(&1)` THENL
   [ASM_REWRITE_TAC[RE_CX; REAL_LT_REFL; rh_zeta_continuation;
                    COMPLEX_SUB_REFL; COMPLEX_MUL_LZERO; COMPLEX_ADD_LID;
                    CX_INJ] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ASM_SIMP_TAC[RH_PRIMES_ZETA_XI_ZERO] THEN
    MP_TAC(SPEC `z:complex` ZETA_NONZERO) THEN
    ASM_CASES_TAC `riemann_zeta z = Cx(&0)` THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The disc about 1 and the height. For a point p of the critical line,      *)
(* |p - 1|^2 = (Im p)^2 + 1/4, so p lies in the closed disc of radius        *)
(* sqrt(T^2 + 1/4) about 1 if and only if |Im p| <= T.                       *)
(* ------------------------------------------------------------------------- *)

let XI_LINE_DISC = prove
 (`!p T. Re p = &1 / &2 /\ &0 <= T
         ==> (norm(p - Cx(&1)) <= sqrt(T pow 2 + &1 / &4) <=>
              abs(Im p) <= T)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `norm(p - Cx(&1)) = sqrt(Im p pow 2 + &1 / &4)` SUBST1_TAC THENL
   [REWRITE_TAC[complex_norm; RE_SUB; IM_SUB; RE_CX; IM_CX] THEN
    AP_TERM_TAC THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[SQRT_MONO_LE_EQ; REAL_LE_RADD] THEN
  REWRITE_TAC[GSYM REAL_LE_SQUARE_ABS] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The zeros of xi in the closed disc of radius sqrt(T^2 + 1/4) about 1 are  *)
(* the zeros of Z with Re > 0 and |Im| <= T. Here the Riemann hypothesis     *)
(* enters: a zero of xi has the real part 1/2 (RH_XI_ZEROS of                *)
(* Extras/riemann_hypothesis_forms.ml), and XI_LINE_DISC applies to it.      *)
(* ------------------------------------------------------------------------- *)

let XI_ZEROS_DISC = prove
 (`!T p. &0 <= T
         ==> (norm(p - Cx(&1)) <= sqrt(T pow 2 + &1 / &4) /\
              riemann_xi p = Cx(&0) <=>
              rh_zeta_continuation p = Cx(&0) /\ &0 < Re p /\
              abs(Im p) <= T)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CONJ_ASSOC; GSYM XI_ZERO_Z] THEN
  ASM_CASES_TAC `riemann_xi p = Cx(&0)` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_XI_ZEROS) THEN
  ASM_SIMP_TAC[XI_LINE_DISC]);;

(* ------------------------------------------------------------------------- *)
(* The order of xi at a point p with Re p > 0, as a residue:                 *)
(* (z - p) xi'(z)/xi(z) tends at p to rh_primes_zeta_order p, the order of   *)
(* Z at p. In the half-plane Re s > 0, xi = exp(A) Z with A = rvm_gamma_log  *)
(* (RVM_XI_FACTOR, RVM_GAMMA_LOG_EXP of Extras/zero_counting.ml), so         *)
(* xi'/xi = A' + Z'/Z where Z is not 0 (VK_LOG_DERIVATIVE_MUL of             *)
(* Extras/von_koch_disc.ml): on a punctured disc about p, by VK_ORDER of     *)
(* Extras/von_koch_zeta.ml for Z (VK_XI_ADMISSIBLE, VK_XI_ORDER), which      *)
(* also gives the limit of (z - p) Z'(z)/Z(z); and (z - p) A'(z) tends to    *)
(* 0, as A' is continuous at p.                                              *)
(* ------------------------------------------------------------------------- *)

let XI_ORDER_LIMIT = prove
 (`!p. &0 < Re p
       ==> ((\z. (z - p) * complex_derivative riemann_xi z / riemann_xi z) -->
            Cx(&(rh_primes_zeta_order p))) (at p)`,
  X_GEN_TAC `p:complex` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`2`; `&12`; `rh_zeta_continuation`] VK_ORDER) THEN
  REWRITE_TAC[VK_XI_ADMISSIBLE] THEN DISCH_THEN(MP_TAC o SPEC `p:complex`) THEN
  REWRITE_TAC[GSYM VK_XI_ORDER] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC LIM_TRANSFORM_WITHIN_OPEN THEN
  EXISTS_TAC
   `\z. (z - p) * complex_derivative rvm_gamma_log z +
        (z - p) * complex_derivative rh_zeta_continuation z /
                  rh_zeta_continuation z` THEN
  EXISTS_TAC `ball(p:complex,d) INTER {s | Re s > &0}` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [SIMP_TAC[OPEN_INTER; OPEN_BALL; OPEN_HALFSPACE_RE_GT];
    ASM_REWRITE_TAC[IN_INTER; CENTRE_IN_BALL; IN_ELIM_THM; real_gt];
    X_GEN_TAC `z:complex` THEN
    REWRITE_TAC[IN_INTER; IN_ELIM_THM; real_gt] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`riemann_xi`; `\s. cexp(rvm_gamma_log s)`; `rh_zeta_continuation`;
      `{s | Re s > &0}`; `complex_derivative rvm_gamma_log z`; `z:complex`]
     VK_LOG_DERIVATIVE_MUL) THEN
    REWRITE_TAC[OPEN_HALFSPACE_RE_GT; IN_ELIM_THM; real_gt; CEXP_NZ] THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [SIMP_TAC[RVM_XI_FACTOR; RVM_GAMMA_LOG_EXP; COMPLEX_MUL_ASSOC];
        MP_TAC(ISPECL
         [`rvm_gamma_log`; `cexp`; `complex_derivative rvm_gamma_log z`;
          `cexp(rvm_gamma_log z)`; `z:complex`] COMPLEX_DIFF_CHAIN_AT) THEN
        REWRITE_TAC[o_DEF; HAS_COMPLEX_DERIVATIVE_CEXP;
                    HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
        DISCH_THEN MATCH_MP_TAC THEN
        MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
        EXISTS_TAC `{s | Re s > &0}` THEN
        ASM_REWRITE_TAC[RVM_GAMMA_LOG_HOLOMORPHIC; OPEN_HALFSPACE_RE_GT;
                        IN_ELIM_THM; real_gt];
        MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
        EXISTS_TAC `(:complex)` THEN
        REWRITE_TAC[RH_PRIMES_ZETA_XI_HOLOMORPHIC; OPEN_UNIV; IN_UNIV];
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN CONV_TAC COMPLEX_RING];
    SUBGOAL_THEN
     `Cx(&(rh_primes_zeta_order p)) =
      (p - p) * complex_derivative rvm_gamma_log p +
      Cx(&(rh_primes_zeta_order p))`
    SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    MATCH_MP_TAC LIM_ADD THEN CONJ_TAC THENL
     [MATCH_MP_TAC LIM_COMPLEX_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC LIM_SUB THEN REWRITE_TAC[LIM_AT_ID; LIM_CONST];
        REWRITE_TAC[ETA_AX; GSYM CONTINUOUS_AT] THEN
        MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN
        MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
        EXISTS_TAC `{s | Re s > &0}` THEN
        ASM_SIMP_TAC[HOLOMORPHIC_COMPLEX_DERIVATIVE; RVM_GAMMA_LOG_HOLOMORPHIC;
                     OPEN_HALFSPACE_RE_GT; IN_ELIM_THM; real_gt]];
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The local formula for xi on the disc of radius T about 1, over the        *)
(* zeros up to the height T, with a holomorphic remainder that is            *)
(* O(log T) on the disc of radius T/2. XI_LOG_DERIVATIVE_REMAINDER with      *)
(* f = xi, a = 1, d = 2 sqrt(T^2 + 1/4), R = 3/4, r = 1/2, q = 1/4 and       *)
(* M = 2 exp(|C| (d + 3) log(d + 3)), C the constant of XI_GROWTH. On the    *)
(* circle |z - 1| = d, |z| + 2 <= d + 3, so |xi(z)| <= M xi(1) with          *)
(* xi(1) = 1/2. As r d = sqrt(T^2 + 1/4) > T, the set of the zeros of the    *)
(* general formula is that of XI_ZEROS_DISC, its number m(p) is              *)
(* rh_primes_zeta_order p (XI_ORDER_LIMIT, LIM_UNIQUE), and the sum is the   *)
(* sum over the ordinates (CM_ZERO_SUM_ORDINATES of                          *)
(* Extras/zero_pair_sums.ml). For the bound: 2 T < d <= 2 T + 1 and          *)
(* log M = log 2 + |C| (d + 3) log(d + 3), where log 2 <= log T <= d log T   *)
(* and (d + 3) log(d + 3) <= 2 d * 3 log T, as d + 3 <= 4 T <= T^3. So       *)
(* log M / d <= (1 + 6 |C|) log T, and B = |K| (1 + 6 |C|) serves, K the     *)
(* constant of the general formula at these radii.                           *)
(* ------------------------------------------------------------------------- *)

let XI_LOCAL_REMAINDER = prove
 (`?B. !T. &2 <= T
           ==> ?e. e holomorphic_on ball(Cx(&1),T) /\
                   (!z. norm(z - Cx(&1)) <= T / &2
                        ==> norm(e z) <= B * log T) /\
                   (!z. norm(z - Cx(&1)) < T /\ ~(riemann_xi z = Cx(&0))
                        ==> complex_derivative riemann_xi z / riemann_xi z =
                            vsum {g | abs g <= T /\
                                      riemann_zeta(Cx(&1 / &2) + ii * Cx g) =
                                      Cx(&0)}
                                 (\g. Cx(&(minimal k.
                                             ~(higher_complex_derivative k
                                                 riemann_zeta
                                                 (Cx(&1 / &2) + ii * Cx g) =
                                               Cx(&0)))) /
                                      (z - (Cx(&1 / &2) + ii * Cx g))) +
                            e z)`,
  X_CHOOSE_TAC `C:real` XI_GROWTH THEN
  ABBREV_TAC
   `K = &8 / (&3 / &4 - &1 / &2) pow 2 +
        inv((&1 - &3 / &4) * log(inv(&3 / &4))) +
        inv((&1 / &2 - &1 / &4) * log(inv(&3 / &4)))` THEN
  EXISTS_TAC `abs K * (&1 + &6 * abs C)` THEN
  X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  ABBREV_TAC `d = &2 * sqrt(t pow 2 + &1 / &4)` THEN
  SUBGOAL_THEN
   `&1 / &2 * d = sqrt(t pow 2 + &1 / &4) /\ &2 * t < d /\
    d <= &2 * t + &1 /\ &0 < d /\ &0 <= t`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT
     `a /\ (b /\ c) /\ (b ==> d) ==> a /\ b /\ c /\ d`) THEN
    CONJ_TAC THENL [EXPAND_TAC "d" THEN REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN EXPAND_TAC "d" THEN
    REWRITE_TAC[REAL_ARITH
     `(&2 * t < &2 * x <=> t < x) /\
      (&2 * x <= &2 * t + &1 <=> x <= t + &1 / &2)`] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_RSQRT THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LSQRT THEN
      MP_TAC(SPEC `t:real` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `M = &2 * exp(abs C * (d + &3) * log(d + &3))` THEN
  MP_TAC(ISPECL
   [`riemann_xi`; `Cx(&1)`; `d:real`; `M:real`; `&1 / &4`; `&1 / &2`;
    `&3 / &4`] XI_LOG_DERIVATIVE_REMAINDER) THEN
  ASM_REWRITE_TAC[HOLOMORPHIC_ON_RIEMANN_XI; RIEMANN_XI_1; CX_INJ;
                  COMPLEX_NORM_CX] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_SIMP_TAC[XI_ZEROS_DISC] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN EXPAND_TAC "M" THEN
    REWRITE_TAC[REAL_ARITH `(&2 * e) * &1 / &2 = e`] THEN
    TRANS_TAC REAL_LE_TRANS
     `exp(C * (norm(z:complex) + &2) * log(norm z + &2))` THEN
    ASM_REWRITE_TAC[REAL_EXP_MONO_LE] THEN
    SUBGOAL_THEN `&2 <= norm(z:complex) + &2 /\ norm z + &2 <= d + &3`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(NORM_ARITH
       `norm(z:complex) <= norm(z - Cx(&1)) + norm(Cx(&1))`) THEN
      ASM_REWRITE_TAC[COMPLEX_NORM_CX] THEN
      MP_TAC(ISPEC `z:complex` NORM_POS_LE) THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `&0 <= log(norm(z:complex) + &2) /\
      log(norm z + &2) <= log(d + &3)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC LOG_POS; MATCH_MP_TAC LOG_MONO_LE_IMP] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS
     `abs C * (norm(z:complex) + &2) * log(norm z + &2)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
       [REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  INTRO_TAC "@m e. fin lim hol bd fm" THEN
  EXISTS_TAC `e:complex->complex` THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
    EXISTS_TAC `ball(Cx(&1),sqrt(t pow 2 + &1 / &4))` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_BALL THEN ASM_REAL_ARITH_TAC;
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    TRANS_TAC REAL_LE_TRANS `K * log M / d` THEN CONJ_TAC THENL
     [USE_THEN "bd" MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `&0 <= log M / d /\ log M / d <= (&1 + &6 * abs C) * log t`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `log M = log(&2) + abs C * (d + &3) * log(d + &3)`
      SUBST1_TAC THENL
       [EXPAND_TAC "M" THEN
        SIMP_TAC[LOG_MUL; REAL_EXP_POS_LT; REAL_ARITH `&0 < &2`; LOG_EXP];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `&0 <= log(&2) /\ log(&2) <= log t /\
        &0 <= log(d + &3) /\ log(d + &3) <= &3 * log t`
      STRIP_ASSUME_TAC THENL
       [REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC LOG_POS THEN REAL_ARITH_TAC;
          MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC;
          MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC;
          SUBGOAL_THEN `&3 * log t = log(t pow 3)` SUBST1_TAC THENL
           [CONV_TAC SYM_CONV THEN MATCH_MP_TAC LOG_POW THEN
            ASM_REAL_ARITH_TAC;
            ALL_TAC] THEN
          MATCH_MP_TAC LOG_MONO_LE_IMP THEN
          CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
          MATCH_MP_TAC(REAL_ARITH
           `d <= &2 * t + &1 /\ &2 <= t /\ &4 * t <= t pow 3
            ==> d + &3 <= t pow 3`) THEN
          ASM_REWRITE_TAC[REAL_ARITH `(t:real) pow 3 = (t * t) * t`] THEN
          MATCH_MP_TAC REAL_LE_RMUL THEN
          CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
          MATCH_MP_TAC(REAL_ARITH `&2 * &2 <= t * t ==> &4 <= t * t`) THEN
          MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC];
        ALL_TAC] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
        MATCH_MP_TAC REAL_LE_ADD THEN ASM_REWRITE_TAC[] THEN
        REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
        ASM_REAL_ARITH_TAC;
        ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
        SUBGOAL_THEN
         `log(&2) <= log t * d /\
          abs C * (d + &3) * log(d + &3)
          <= abs C * (&2 * d) * (&3 * log t)`
        MP_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
        CONJ_TAC THENL
         [TRANS_TAC REAL_LE_TRANS `log t * &1` THEN CONJ_TAC THENL
           [ASM_REAL_ARITH_TAC;
            MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
          MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
           [REAL_ARITH_TAC;
            MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC]]];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
    TRANS_TAC REAL_LE_TRANS `abs K * log M / d` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]];
    X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
    REMOVE_THEN "fm" (MP_TAC o SPEC `z:complex`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`\y:real. abs y <= t`; `\p:complex. inv(z - p)`]
      CM_ZERO_SUM_ORDINATES) THEN
    REWRITE_TAC[complex_div] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `p:complex` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC(ISPEC `at (p:complex)` LIM_UNIQUE) THEN
    EXISTS_TAC
     `\z. (z - p) * complex_derivative riemann_xi z / riemann_xi z` THEN
    ASM_SIMP_TAC[TRIVIAL_LIMIT_AT; XI_ORDER_LIMIT] THEN
    USE_THEN "lim" MATCH_MP_TAC THEN
    MP_TAC(SPECL [`t:real`; `p:complex`] XI_ZEROS_DISC) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]]);;

prioritize_real();;
prioritize_num();;
