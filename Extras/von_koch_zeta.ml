(* ========================================================================= *)
(* The logarithmic derivative of an entire function of polynomial growth     *)
(* near the critical line: the local formula with the zeros, a bound on the  *)
(* line Re s = 9/20, a good height in every interval of length one, and the  *)
(* zeros in a window of height one. For the theorem of von Koch and for the  *)
(* same estimates with a Dirichlet L-function in the place of zeta.          *)
(*                                                                           *)
(* The functions. An entire function f is called admissible with the         *)
(* exponent m and the constant K if it is at most K (|s| + 1)^m in absolute  *)
(* value in the half-plane Re s >= 1/10, with K >= 1, and at least 1/4 on    *)
(* the line Re s = 2:                                                        *)
(*                                                                           *)
(*   vk_admissible m K f <=>                                                 *)
(*     f holomorphic_on (:complex) /\ &1 <= K /\                             *)
(*     (!s. &1 / &10 <= Re s ==> norm(f s) <= K * (norm s + &1) pow m) /\    *)
(*     (!t. &1 / &4 <= norm(f(Cx(&2) + ii * Cx t)))                          *)
(*                                                                           *)
(* The order of f at a point p, vk_order f p, is the limit of                *)
(* (z - p) f'(z)/f(z) at p; for an admissible f it is the order of the zero  *)
(* at p, and 0 if f(p) <> 0 (VK_ORDER). The first example is                 *)
(* Z(s) = (s - 1) zeta(s), the entire function rh_zeta_continuation of       *)
(* RH/rh_rational.ml: it is admissible with m = 2 and K = 12                 *)
(* (VK_XI_ADMISSIBLE), Z'/Z is rh_primes_zeta_xi_ld and the order of Z at p  *)
(* is rh_primes_zeta_order p of RH/rh_primes_zeta.ml (VK_XI_ORDER). The      *)
(* L-function of a non-principal Dirichlet character modulo q is admissible  *)
(* with m = 2 and K = 11 q (Extras/grh_character_sums.ml), and for a number  *)
(* field k of degree n and discriminant d so is exp(n) times the entire      *)
(* function (s - 1) zeta_k(s), with m = n + 1 and K = |d| C^n                *)
(* (Extras/dedekind_zeta_growth.ml). This file uses of f nothing but the     *)
(* definition: no functional equation, no symmetry, no Dirichlet series. In  *)
(* every theorem the constant C is chosen before m, K and f, so that the     *)
(* estimates are uniform in the function; for the L-functions that is the    *)
(* uniformity in the modulus q, for the zeta functions of number fields the  *)
(* uniformity in the field.                                                  *)
(*                                                                           *)
(* This file is the second of the four that prove the theorem of H. von Koch *)
(* (1901), psi(x) = x + O(sqrt(x) log(x)^2), from the Riemann hypothesis     *)
(* (RH_MAIN_RIEMANN_HYPOTHESIS of RH/riemann_hypothesis.ml):                 *)
(* Extras/von_koch_disc.ml, this file, Extras/von_koch_contour.ml, which     *)
(* proves the theorem (VON_KOCH_PSI), and Extras/von_koch.ml with its        *)
(* corollaries. This file applies the local formula for a logarithmic        *)
(* derivative, LOG_DERIVATIVE_LOCAL_DISC of Extras/von_koch_disc.ml, to an   *)
(* admissible f, and proves the three facts that the contour integrations of *)
(* Extras/von_koch_contour.ml and Extras/von_koch_cesaro.ml take from it:    *)
(*                                                                           *)
(*   VK_LD_LEFT                                                              *)
(*     |- ?C. !m K f.                                                        *)
(*          vk_admissible m K f /\                                           *)
(*          (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2)               *)
(*          ==> !t. norm(complex_derivative f (Cx(&9 / &20) + ii * Cx t) /   *)
(*                       f(Cx(&9 / &20) + ii * Cx t))                        *)
(*                  <= C * (log K + (&m + &1) * log(abs t + &2))             *)
(*   VK_LD_GOOD_HEIGHT                                                       *)
(*     |- ?C. !m K f.                                                        *)
(*          vk_admissible m K f                                              *)
(*          ==> !T0. &0 <= T0                                                *)
(*                   ==> ?T. T0 <= T /\ T <= T0 + &1 /\                      *)
(*                           !u. &9 / &20 <= u /\ u <= &2                    *)
(*                               ==> ~(f(Cx u + ii * Cx T) = Cx(&0)) /\      *)
(*                                   ~(f(Cx u - ii * Cx T) = Cx(&0)) /\      *)
(*                                   norm(complex_derivative f               *)
(*                                         (Cx u + ii * Cx T) /              *)
(*                                        f(Cx u + ii * Cx T))               *)
(*                                   <= C * (log K + (&m + &1) *             *)
(*                                           log(T0 + &2)) pow 2 /\          *)
(*                                   norm(complex_derivative f               *)
(*                                         (Cx u - ii * Cx T) /              *)
(*                                        f(Cx u - ii * Cx T))               *)
(*                                   <= C * (log K + (&m + &1) *             *)
(*                                           log(T0 + &2)) pow 2             *)
(*   VK_ZEROS_WINDOW                                                         *)
(*     |- ?C. !m K f.                                                        *)
(*          vk_admissible m K f                                              *)
(*          ==> !t0. FINITE {z | f z = Cx(&0) /\ &9 / &20 <= Re z /\         *)
(*                               Re z <= &2 /\ abs(Im z - t0) <= &1 / &2} /\ *)
(*                   sum {z | f z = Cx(&0) /\ &9 / &20 <= Re z /\            *)
(*                            Re z <= &2 /\ abs(Im z - t0) <= &1 / &2}       *)
(*                       (\z. &(vk_order f z))                               *)
(*                   <= C * (log K + (&m + &1) * log(abs t0 + &2))           *)
(*                                                                           *)
(* If the zeros of f in the half-plane Re s > 0 lie on the line Re s = 1/2,  *)
(* then on the line Re s = 9/20, to the left of it, f'/f is at most          *)
(* C (log K + (m + 1) log(|t| + 2)). Every interval [T0,T0 + 1] with         *)
(* T0 >= 0 has a height T such that f has no zero on the segment from        *)
(* 9/20 + i T to 2 + i T nor on the segment from 9/20 - i T to 2 - i T, and  *)
(* f'/f is at most C (log K + (m + 1) log(T0 + 2))^2 on both. The zeros of   *)
(* f with real part between 9/20 and 2 and imaginary part within 1/2 of t0   *)
(* are finitely many, and their orders add up to at most                     *)
(* C (log K + (m + 1) log(|t0| + 2)). Only the first statement has the       *)
(* hypothesis on the zeros. The bounds are linear in log K and in m (in the  *)
(* good height, the square of such a bound); as K >= 1, they are at most     *)
(* the same multiples of (m + 1) log(K (|t| + 2)).                           *)
(*                                                                           *)
(* All three follow from the local formula for f about the point 2 + i t0:   *)
(*                                                                           *)
(*   VK_LOCAL                                                                *)
(*     |- ?C. !m K f.                                                        *)
(*          vk_admissible m K f                                              *)
(*          ==> !t0. ?n rho.                                                 *)
(*                (!i. 1 <= i /\ i <= n                                      *)
(*                     ==> f(rho i) = Cx(&0) /\                              *)
(*                         norm(rho i - (Cx(&2) + ii * Cx t0))               *)
(*                         <= &7 / &4) /\                                    *)
(*                &n <= C * (log K + (&m + &1) * log(abs t0 + &2)) /\        *)
(*                (!s. norm(s - (Cx(&2) + ii * Cx t0)) <= &7 / &4 /\         *)
(*                     f s = Cx(&0)                                          *)
(*                     ==> ?i. 1 <= i /\ i <= n /\ rho i = s) /\             *)
(*                (!s. norm(s - (Cx(&2) + ii * Cx t0)) <= &33 / &20 /\       *)
(*                     ~(f s = Cx(&0))                                       *)
(*                     ==> norm(complex_derivative f s / f s -               *)
(*                              vsum(1..n) (\i. inv(s - rho i)))             *)
(*                         <= C * (log K + (&m + &1) * log(abs t0 + &2))) /\ *)
(*                (!p. norm(p - (Cx(&2) + ii * Cx t0)) <= &33 / &20          *)
(*                     ==> vk_order f p =                                    *)
(*                         CARD {i | 1 <= i /\ i <= n /\ rho i = p})         *)
(*                                                                           *)
(* The zeros of f in the disc of radius 7/4 about 2 + i t0 form a list       *)
(* rho 1, ..., rho n with n <= C (log K + (m + 1) log(|t0| + 2)); in the     *)
(* disc of radius 33/20 the function f'/f differs from the sum of the        *)
(* 1/(s - rho i) by at most C (log K + (m + 1) log(|t0| + 2)); and a point p *)
(* of that disc is in the list as often as the order of f at p says.         *)
(*                                                                           *)
(* The case of Z, with m = 2, K = 12 and log(12 a) <= 5 log a for a >= 2     *)
(* (VK_LOG_12), is stated on its own where other files use it:               *)
(*                                                                           *)
(*   VK_XI_LOCAL                                                             *)
(*     |- ?C. !t0. ?n rho.                                                   *)
(*           (!i. 1 <= i /\ i <= n                                           *)
(*                ==> rh_zeta_continuation(rho i) = Cx(&0) /\                *)
(*                    norm(rho i - (Cx(&2) + ii * Cx t0)) <= &7 / &4) /\     *)
(*           &n <= C * log(abs t0 + &2) /\                                   *)
(*           (!s. norm(s - (Cx(&2) + ii * Cx t0)) <= &7 / &4 /\              *)
(*                rh_zeta_continuation s = Cx(&0)                            *)
(*                ==> ?i. 1 <= i /\ i <= n /\ rho i = s) /\                  *)
(*           (!s. norm(s - (Cx(&2) + ii * Cx t0)) <= &33 / &20 /\            *)
(*                ~(rh_zeta_continuation s = Cx(&0))                         *)
(*                ==> norm(rh_primes_zeta_xi_ld s -                          *)
(*                         vsum(1..n) (\i. inv(s - rho i)))                  *)
(*                    <= C * log(abs t0 + &2)) /\                            *)
(*           (!p. norm(p - (Cx(&2) + ii * Cx t0)) <= &33 / &20               *)
(*                ==> rh_primes_zeta_order p =                               *)
(*                    CARD {i | 1 <= i /\ i <= n /\ rho i = p})              *)
(*   VK_XI_LD_GOOD_HEIGHT                                                    *)
(*     |- ?C. !T0. &0 <= T0                                                  *)
(*                 ==> ?T. T0 <= T /\ T <= T0 + &1 /\                        *)
(*                         !u. &9 / &20 <= u /\ u <= &2                      *)
(*                             ==> ~(rh_zeta_continuation                    *)
(*                                    (Cx u + ii * Cx T) = Cx(&0)) /\        *)
(*                                 norm(rh_primes_zeta_xi_ld                 *)
(*                                       (Cx u + ii * Cx T))                 *)
(*                                 <= C * log(T0 + &2) pow 2                 *)
(*                                                                           *)
(* The hypothesis on the zeros holds for Z by the Riemann hypothesis: a zero *)
(* of Z in the half-plane Re s > 0 has real part 1/2 (VK_XI_ZERO_HALF).      *)
(*                                                                           *)
(* The argument. Let s0 = 2 + i t0 and A = |t0| + 2. The disc of radius      *)
(* 19/10 about s0 lies in the half-plane Re s >= 1/10, and |s| + 1 is at     *)
(* most (5/2) A on it; so on its boundary |f(s)| <= K ((5/2) A)^m, which is  *)
(* at most M |f(s0)| with M = 4 K ((5/2) A)^m, as |f(s0)| >= 1/4. Here       *)
(* log M <= (7/3) (log K + (m + 1) log A), since log 4 <= 2 log A and        *)
(* log(5/2) <= (4/3) log 2. The local formula on this disc                   *)
(* (LOG_DERIVATIVE_LOCAL_DISC of Extras/von_koch_disc.ml, which is           *)
(* LOG_DERIVATIVE_LOCAL after the change of variable z |-> s0 + (19/10) z;   *)
(* here with R = 35/38 and r = 33/38) gives the list of the zeros in the     *)
(* disc |s - s0| <= 7/4, with n log(38/35) <= log M, and for                 *)
(* |s - s0| <= 33/20 and f(s) <> 0                                           *)
(*   |f'/f(s) - sum of the 1/(s - rho i)|                                    *)
(*     <= (10/19) (2888 + 1/((3/38) log(38/35))) log M.                      *)
(* As log(38/35) >= 3/38, both bounds hold with C = 3744. The formula also   *)
(* gives the limit of (z - p) f'(z)/f(z) at p: the number of the i with      *)
(* rho i = p. This limit is the order of f at p (VK_ORDER).                  *)
(*                                                                           *)
(* The line Re s = 9/20. The point s = 9/20 + i t is at distance 31/20 from  *)
(* 2 + i t. A zero of the list about 2 + i t has real part at least 1/4,     *)
(* hence 1/2 by the hypothesis on the zeros; so s is no zero of f, every     *)
(* rho i is at distance at least 1/20 from s, and with                       *)
(* L = log K + (m + 1) log(|t| + 2)                                          *)
(*   |f'/f(s)| <= 20 n + C L <= 21 C L.                                      *)
(*                                                                           *)
(* A good height. Take the lists for t0 = T0 + 1/2 and for                   *)
(* t0 = -(T0 + 1/2), with n1 and n2 entries, and put n = n1 + n2. One of the *)
(* n + 1 heights T0 + (2 k + 1)/(2 (n + 1)), k <= n, is at distance at least *)
(* 1/(2 (n + 1)) from the n numbers Im(rho1 i) and -Im(rho2 i)               *)
(* (VK_PIGEONHOLE_GAP); let T be that one. The points s = u + i T with       *)
(* 9/20 <= u <= 2 are within 33/20 of 2 + i (T0 + 1/2), as                   *)
(* (31/20)^2 + (1/2)^2 < (33/20)^2 (VK_XI_WINDOW_DISC), and the points       *)
(* u - i T are within 33/20 of 2 - i (T0 + 1/2). None of them is a zero of   *)
(* f, since the zeros there are in the lists, and at each of them, with      *)
(* L1 = log K + (m + 1) log(T0 + 5/2) <= 2 l and                             *)
(* l = log K + (m + 1) log(T0 + 2),                                          *)
(*   |f'/f(s)| <= 2 n (n + 1) + C L1 <= (32 C^2 + 24 C) l^2.                 *)
(* One height serves both segments, so that no symmetry of f is needed (for  *)
(* Z the lower segment is the mirror image of the upper one, for an          *)
(* L-function it is not).                                                    *)
(*                                                                           *)
(* A window. A zero z of f with 9/20 <= Re z <= 2 and |Im z - t0| <= 1/2 is  *)
(* within 33/20 of s0: it is in the list, and its order is the number of the *)
(* i with rho i = z. For different z these sets of indices are disjoint      *)
(* parts of 1..n, so the orders add up to at most                            *)
(* n <= C (log K + (m + 1) log(|t0| + 2)).                                   *)
(*                                                                           *)
(* The file needs LOG_DERIVATIVE_LOCAL_DISC of Extras/von_koch_disc.ml. Of   *)
(* the repository it uses LOG_DERIVATIVE_SIMPLE_POLE (Sieve/zeta_window.ml)  *)
(* for the order, and for the case of Z rh_zeta_continuation and             *)
(* rh_riemann_hypothesis (RH/rh_rational.ml), rh_primes_zeta_xi_ld and       *)
(* rh_primes_zeta_order with RH_PRIMES_ZETA_XI_HOLOMORPHIC,                  *)
(* RH_PRIMES_ZETA_XI_EQ, RH_PRIMES_ZETA_XI_ZERO and                          *)
(* RH_PRIMES_ZETA_XI_NONZERO (RH/rh_primes_zeta.ml), and                     *)
(* RH_MAIN_RIEMANN_HYPOTHESIS (RH/riemann_hypothesis.ml), the last in        *)
(* VK_XI_ZERO_HALF only. Of HOL Light it uses NEARZETA_BOUND_SHARP_1         *)
(* (Sieve/lfun.ml), GENZETA_BOUND (100/pnt.ml), LOG_2_BOUNDS                 *)
(* (Examples/mangoldt.ml) and the complex analysis of Multivariate/: the     *)
(* uniqueness of limits LIM_UNIQUE, the complex norm. All of these are read  *)
(* by the load of RH/riemann_hypothesis.ml.                                  *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/riemann_hypothesis.ml";;
type_invention_error := false;;
needs "Examples/mangoldt.ml";;
type_invention_error := false;;
needs "Multivariate/cauchy.ml";;
type_invention_error := false;;
needs "100/pnt.ml";;
type_invention_error := false;;
needs "Sieve/lfun.ml";;
type_invention_error := false;;
needs "Sieve/zeta_window.ml";;
needs "RH/rh_rational.ml";;
needs "RH/rh_primes_zeta.ml";;
needs "Extras/von_koch_disc.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Growth of Z in the half-plane Re s >= 1/10: there                         *)
(* |Z(s) - 1| <= |s| |s - 1| (1 + 1/Re s) <= 11 |s| |s - 1|.                 *)
(* ------------------------------------------------------------------------- *)

let VK_XI_GROWTH = prove
 (`!s. &1 / &10 <= Re s
       ==> norm(rh_zeta_continuation s)
           <= &1 + &11 * norm s * norm(s - Cx(&1))`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[rh_zeta_continuation] THEN
  MATCH_MP_TAC(NORM_ARITH
   `norm(a:complex) <= c /\ norm(b:complex) = &1
    ==> norm(a + b) <= &1 + c`) THEN
  REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
  TRANS_TAC REAL_LE_TRANS `norm(s * (s - Cx(&1))) * (&1 + &1 / Re s)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NEARZETA_BOUND_SHARP_1 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; REAL_ARITH `&11 * a * b = (a * b) * &11`] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN SIMP_TAC[REAL_LE_MUL; NORM_POS_LE] THEN
  MATCH_MP_TAC(REAL_ARITH `x <= &10 ==> &1 + x <= &11`) THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&1 / &10 <= x ==> &0 < x`] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A lower bound for Z on the line Re s = 2: there Z(s) = (s - 1) zeta(s)    *)
(* with |s - 1| >= 1, and |zeta(s) - 1| <= 3/4 (GENZETA_BOUND for n = 2).    *)
(* ------------------------------------------------------------------------- *)

let VK_XI_LOWER = prove
 (`!t. &1 / &4 <= norm(rh_zeta_continuation(Cx(&2) + ii * Cx t))`,
  GEN_TAC THEN ABBREV_TAC `s = Cx(&2) + ii * Cx t` THEN
  SUBGOAL_THEN `Re s = &2` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN
    REWRITE_TAC[RE_ADD; RE_CX; RE_MUL_II; IM_CX] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(s = Cx(&1))` ASSUME_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN ASM_REWRITE_TAC[RE_CX] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_PRIMES_ZETA_XI_EQ; COMPLEX_NORM_MUL] THEN
  MP_TAC(SPECL [`2`; `s:complex`] GENZETA_BOUND) THEN
  ASM_REWRITE_TAC[ARITH] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[VSUM_SING_NUMSEG; CPOW_1; COMPLEX_DIV_1] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  REWRITE_TAC[REAL_ARITH `-- &1 * x = --x`; REAL_EXP_NEG] THEN
  SIMP_TAC[EXP_LOG; REAL_ARITH `&0 < &2`] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN DISCH_TAC THEN
  MATCH_MP_TAC(REAL_ARITH
   `&1 * &1 / &4 <= a * b ==> &1 / &4 <= a * b`) THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN
  MP_TAC(SPEC `s - Cx(&1)` COMPLEX_NORM_GE_RE_IM) THEN
  ASM_REWRITE_TAC[RE_SUB; RE_CX] THEN
  MP_TAC(ISPECL [`riemann_zeta s`; `Cx(&1)`]
   (NORM_ARITH `!z w:complex. norm w - norm(z - w) <= norm z`)) THEN
  REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The admissible functions: entire, at most K (|s| + 1)^m in absolute value *)
(* in the half-plane Re s >= 1/10, with K >= 1, and at least 1/4 on the line *)
(* Re s = 2. The function Z is admissible with m = 2 and K = 12, as          *)
(* 1 + 11 |s| |s - 1| <= 12 (|s| + 1)^2.                                     *)
(* ------------------------------------------------------------------------- *)

let vk_admissible = new_definition
 `vk_admissible m K (f:complex->complex) <=>
        f holomorphic_on (:complex) /\ &1 <= K /\
        (!s. &1 / &10 <= Re s ==> norm(f s) <= K * (norm s + &1) pow m) /\
        (!t. &1 / &4 <= norm(f(Cx(&2) + ii * Cx t)))`;;

let VK_XI_ADMISSIBLE = prove
 (`vk_admissible 2 (&12) rh_zeta_continuation`,
  REWRITE_TAC[vk_admissible; RH_PRIMES_ZETA_XI_HOLOMORPHIC; VK_XI_LOWER] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
  MP_TAC(SPEC `s:complex` VK_XI_GROWTH) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  SUBGOAL_THEN `norm(s - Cx(&1)) <= norm(s:complex) + &1` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`s:complex`; `Cx(&1)`]
     (NORM_ARITH `!a b:complex. norm(a - b) <= norm a + norm b`)) THEN
    REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `norm(s:complex) * norm(s - Cx(&1)) <= norm s * (norm s + &1)`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[NORM_POS_LE]; ALL_TAC] THEN
  MP_TAC(ISPEC `s:complex` NORM_POS_LE) THEN
  SPEC_TAC(`norm(s:complex)`,`n:real`) THEN GEN_TAC THEN
  MP_TAC(SPEC `n:real` REAL_LE_SQUARE) THEN
  REWRITE_TAC[REAL_POW_2] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The order of f at p: the limit of (z - p) f'(z)/f(z) at p. For an         *)
(* admissible f, which is not identically zero, the limit exists and is a    *)
(* natural number, 0 exactly if f(p) <> 0, and p is no limit of zeros        *)
(* (LOG_DERIVATIVE_SIMPLE_POLE of Sieve/zeta_window.ml). For Z it is         *)
(* rh_primes_zeta_order of RH/rh_primes_zeta.ml.                             *)
(* ------------------------------------------------------------------------- *)

let vk_order = new_definition
 `vk_order (f:complex->complex) p =
        @n. ((\z. (z - p) * complex_derivative f z / f z) --> Cx(&n)) (at p)`;;

let VK_ORDER = prove
 (`!m K f. vk_admissible m K f
           ==> !p. ?d. &0 < d /\
                       (!z. z IN ball(p,d) /\ ~(z = p) ==> ~(f z = Cx(&0))) /\
                       ((\z. (z - p) * complex_derivative f z / f z) -->
                        Cx(&(vk_order f p))) (at p) /\
                       (vk_order f p = 0 <=> ~(f p = Cx(&0)))`,
  REWRITE_TAC[vk_admissible] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:complex->complex`; `(:complex)`; `p:complex`]
    LOG_DERIVATIVE_SIMPLE_POLE) THEN
  ASM_REWRITE_TAC[OPEN_UNIV; CONNECTED_UNIV; IN_UNIV; SUBSET_UNIV] THEN
  ANTS_TAC THENL
   [EXISTS_TAC `Cx(&2) + ii * Cx(&0)` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `&0`) THEN
    DISCH_THEN(fun th -> DISCH_THEN(fun th' -> MP_TAC th THEN
      REWRITE_TAC[th'; COMPLEX_NORM_0])) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `d:real`
    STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `d:real` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `vk_order f p = n` (fun th -> ASM_REWRITE_TAC[th]) THEN
  REWRITE_TAC[vk_order] THEN MATCH_MP_TAC SELECT_UNIQUE THEN
  X_GEN_TAC `k:num` THEN REWRITE_TAC[] THEN EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL
     [`at (p:complex)`;
      `\z. (z - p) * complex_derivative f z / (f:complex->complex) z`;
      `Cx(&k)`; `Cx(&n)`] LIM_UNIQUE) THEN
    ASM_REWRITE_TAC[TRIVIAL_LIMIT_AT; CX_INJ; REAL_OF_NUM_EQ];
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]);;

let VK_XI_ORDER = prove
 (`rh_primes_zeta_order = vk_order rh_zeta_continuation`,
  REWRITE_TAC[FUN_EQ_THM; rh_primes_zeta_order; vk_order]);;

(* ------------------------------------------------------------------------- *)
(* The local formula for f'/f in the disc of radius 33/20 about 2 + i t0,    *)
(* with the zeros of f in the disc of radius 7/4: LOG_DERIVATIVE_LOCAL_DISC  *)
(* of Extras/von_koch_disc.ml for d = 19/10, r = 33/38, R = 35/38 and        *)
(* M = 4 K ((5/2) A)^m, A = |t0| + 2, for which log M is at most             *)
(* (7/3) (log K + (m + 1) log A), since log 4 <= 2 log A and                 *)
(* log(5/2) <= (4/3) log 2 <= (4/3) log A. As log(38/35) >= 3/38, the        *)
(* constant 3744 is at least (38/3) (7/3) and at least                       *)
(* (10/19) (2888 + (38/3)^2) (7/3). The last clause: that theorem and        *)
(* VK_ORDER give the limit of (z - p) f'(z)/f(z) at p.                       *)
(* ------------------------------------------------------------------------- *)

let VK_LOCAL = prove
 (`?C. !m K f.
        vk_admissible m K f
        ==> !t0. ?n rho.
              (!i. 1 <= i /\ i <= n
                   ==> f(rho i) = Cx(&0) /\
                       norm(rho i - (Cx(&2) + ii * Cx t0)) <= &7 / &4) /\
              &n <= C * (log K + (&m + &1) * log(abs t0 + &2)) /\
              (!s. norm(s - (Cx(&2) + ii * Cx t0)) <= &7 / &4 /\
                   f s = Cx(&0)
                   ==> ?i. 1 <= i /\ i <= n /\ rho i = s) /\
              (!s. norm(s - (Cx(&2) + ii * Cx t0)) <= &33 / &20 /\
                   ~(f s = Cx(&0))
                   ==> norm(complex_derivative f s / f s -
                            vsum(1..n) (\i. inv(s - rho i)))
                       <= C * (log K + (&m + &1) * log(abs t0 + &2))) /\
              (!p. norm(p - (Cx(&2) + ii * Cx t0)) <= &33 / &20
                   ==> vk_order f p =
                       CARD {i | 1 <= i /\ i <= n /\ rho i = p})`,
  EXISTS_TAC `&3744` THEN
  MAP_EVERY X_GEN_TAC [`m:num`; `K:real`; `f:complex->complex`] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [vk_admissible]) THEN
  X_GEN_TAC `t0:real` THEN
  ABBREV_TAC `s0 = Cx(&2) + ii * Cx t0` THEN
  ABBREV_TAC `A = abs t0 + &2` THEN
  SUBGOAL_THEN `&2 <= A /\ Re s0 = &2 /\ norm(s0:complex) <= A`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `s0:complex` COMPLEX_NORM_LE_RE_IM) THEN
    MAP_EVERY EXPAND_TAC ["s0"; "A"] THEN
    REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II; IM_MUL_II] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < K /\ &0 < A /\ &0 < &5 / &2 * A` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `log(&4 * K * (&5 / &2 * A) pow m)
    <= &7 / &3 * (log K + (&m + &1) * log A) /\
    &0 <= log K + (&m + &1) * log A`
  MP_TAC THENL
   [ASM_SIMP_TAC[LOG_MUL; LOG_POW; REAL_POW_LT; REAL_LT_MUL;
                 REAL_ARITH `&0 < &4`; REAL_ARITH `&0 < &5 / &2`] THEN
    SUBGOAL_THEN
     `log(&4) = &2 * log(&2) /\ log(&5 / &2) <= &4 / &3 * log(&2) /\
      log(&2) <= log A /\ &0 <= log K /\ &0 <= log(&2)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [SIMP_TAC[GSYM LOG_POW; REAL_ARITH `&0 < &2`] THEN
        CONV_TAC REAL_RAT_REDUCE_CONV;
        MP_TAC(SPECL [`(&5 / &2) pow 3`; `&2 pow 4`] LOG_MONO_LE_IMP) THEN
        SIMP_TAC[LOG_POW; REAL_ARITH `&0 < &2 /\ &0 < &5 / &2`] THEN
        CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC;
        MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC LOG_POS THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC LOG_POS THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `&m * (log(&5 / &2) + log A) <= &m * &7 / &3 * log A /\
      &0 <= &m * log K /\ &0 <= &m * log A`
    MP_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
        ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_POS];
        MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
        ASM_REAL_ARITH_TAC];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `l = log K + (&m + &1) * log A` THEN
  ABBREV_TAC `M = &4 * K * (&5 / &2 * A) pow m` THEN STRIP_TAC THEN
  SUBGOAL_THEN `&1 / &4 <= norm((f:complex->complex) s0)` ASSUME_TAC THENL
   [EXPAND_TAC "s0" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f:complex->complex`; `s0:complex`; `&19 / &10`; `M:real`;
    `&33 / &38`; `&35 / &38`] LOG_DERIVATIVE_LOCAL_DISC) THEN
  ASM_REWRITE_TAC[] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [DISCH_THEN(fun th -> POP_ASSUM MP_TAC THEN REWRITE_TAC[th]) THEN
      REWRITE_TAC[COMPLEX_NORM_0] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&1 / &10 <= Re z /\ norm(z:complex) <= &2 * A`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(SPEC `z - s0:complex` COMPLEX_NORM_GE_RE_IM) THEN
      MP_TAC(ISPECL [`z - s0:complex`; `s0:complex`] NORM_TRIANGLE) THEN
      ASM_REWRITE_TAC[RE_SUB; COMPLEX_RING `(z - s0) + s0 = z:complex`] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC
     `!s. &1 / &10 <= Re s
          ==> norm((f:complex->complex) s) <= K * (norm s + &1) pow m` THEN
    DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `K * (norm(z:complex) + &1) pow m <= K * (&5 / &2 * A) pow m /\
      M * &1 / &4 <= M * norm((f:complex->complex) s0)`
    MP_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN
        CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_POW_LE2 THEN
        MP_TAC(ISPEC `z:complex` NORM_POS_LE) THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
        EXPAND_TAC "M" THEN
        REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
        TRY(MATCH_MP_TAC REAL_POW_LE) THEN ASM_REAL_ARITH_TAC];
      EXPAND_TAC "M" THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  INTRO_TAC "@n rho. r1 r2 r3 r4 r5" THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `rho:num->complex`] THEN
  SUBGOAL_THEN `&3 / &38 <= log(&38 / &35)` MP_TAC THENL
   [MP_TAC(SPEC `-- &3 / &38` LOG_LE_STRONG) THEN
    MP_TAC(SPEC `&35 / &38` LOG_INV) THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `lg = log(&38 / &35)` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= &n /\ &n * &3 / &38 <= &n * lg` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_POS] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REWRITE_TAC[REAL_POS];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[];
    ASM_REAL_ARITH_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `s:complex` THEN STRIP_TAC THEN
    REMOVE_THEN "r4" (MP_TAC o SPEC `s:complex`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
    SUBGOAL_THEN
     `(&2888 + inv(&3 / &38 * lg)) * log M <= &27436 / &9 * &7 / &3 * l`
    MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_ADD THEN
        REWRITE_TAC[REAL_POS; REAL_LE_INV_EQ] THEN
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC(REAL_ARITH
         `x <= &1444 / &9 ==> &2888 + x <= &27436 / &9`) THEN
        GEN_REWRITE_TAC RAND_CONV
         [GSYM(REAL_RAT_REDUCE_CONV `inv(&3 / &38 * &3 / &38)`)] THEN
        MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC;
        ASM_REWRITE_TAC[]];
      ASM_REAL_ARITH_TAC];
    X_GEN_TAC `p:complex` THEN DISCH_TAC THEN
    REMOVE_THEN "r5" (MP_TAC o SPEC `p:complex`) THEN ASM_REWRITE_TAC[] THEN
    X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC
     (SPEC `p:complex`
       (MATCH_MP VK_ORDER
         (ASSUME `vk_admissible m K (f:complex->complex)`))) THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`at (p:complex)`;
      `\z. (z - p) * complex_derivative f z / (f:complex->complex) z`;
      `Cx(&(vk_order f p))`;
      `Cx(&(CARD {i | 1 <= i /\ i <= n /\ (rho:num->complex) i = p}))`]
     LIM_UNIQUE) THEN
    ASM_REWRITE_TAC[TRIVIAL_LIMIT_AT; CX_INJ; REAL_OF_NUM_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* The local formula for Z: the case m = 2, K = 12. For a >= 2 we have       *)
(* 12 a <= a^5, so that log 12 + 3 log(|t0| + 2) <= 15 log(|t0| + 2).        *)
(* ------------------------------------------------------------------------- *)

let VK_LOG_12 = prove
 (`!a. &2 <= a ==> &0 <= log(&12 * a) /\ log(&12 * a) <= &5 * log a`,
  GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[GSYM LOG_POW; REAL_ARITH `&2 <= a ==> &0 < a`] THEN
    MATCH_MP_TAC LOG_MONO_LE_IMP THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ARITH_RULE `5 = SUC 4`; real_pow] THEN
    GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    MP_TAC(SPECL [`4`; `&2`; `a:real`] REAL_POW_LE2) THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_REAL_ARITH_TAC]);;

let VK_XI_LOCAL = prove
 (`?C. !t0. ?n rho.
        (!i. 1 <= i /\ i <= n
             ==> rh_zeta_continuation(rho i) = Cx(&0) /\
                 norm(rho i - (Cx(&2) + ii * Cx t0)) <= &7 / &4) /\
        &n <= C * log(abs t0 + &2) /\
        (!s. norm(s - (Cx(&2) + ii * Cx t0)) <= &7 / &4 /\
             rh_zeta_continuation s = Cx(&0)
             ==> ?i. 1 <= i /\ i <= n /\ rho i = s) /\
        (!s. norm(s - (Cx(&2) + ii * Cx t0)) <= &33 / &20 /\
             ~(rh_zeta_continuation s = Cx(&0))
             ==> norm(rh_primes_zeta_xi_ld s -
                      vsum(1..n) (\i. inv(s - rho i)))
                 <= C * log(abs t0 + &2)) /\
        (!p. norm(p - (Cx(&2) + ii * Cx t0)) <= &33 / &20
             ==> rh_primes_zeta_order p =
                 CARD {i | 1 <= i /\ i <= n /\ rho i = p})`,
  X_CHOOSE_TAC `C:real` VK_LOCAL THEN EXISTS_TAC `&15 * abs C` THEN
  X_GEN_TAC `t0:real` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t0:real` o C MATCH_MP VK_XI_ADMISSIBLE o
    SPECL [`2`; `&12`; `rh_zeta_continuation`]) THEN
  SUBGOAL_THEN
   `C * (log(&12) + (&2 + &1) * log(abs t0 + &2))
    <= (&15 * abs C) * log(abs t0 + &2)`
  ASSUME_TAC THENL
   [MP_TAC(SPEC `abs t0 + &2` VK_LOG_12) THEN
    SIMP_TAC[LOG_MUL; REAL_ARITH `&0 < &12 /\ &0 < abs t0 + &2`] THEN
    ANTS_TAC THENL [REAL_ARITH_TAC; STRIP_TAC] THEN
    ASSUME_TAC(MATCH_MP LOG_POS (REAL_ARITH `&1 <= &12`)) THEN
    TRANS_TAC REAL_LE_TRANS
     `abs C * (log(&12) + (&2 + &1) * log(abs t0 + &2))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_ARITH `(&15 * c) * l = c * &15 * l`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM rh_primes_zeta_xi_ld; GSYM VK_XI_ORDER] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `rho:num->complex` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ASM_MESON_TAC[REAL_LE_TRANS]]);;

(* ------------------------------------------------------------------------- *)
(* The Riemann hypothesis in the form in which it is used here: a zero of Z  *)
(* in the half-plane Re s > 0 has real part 1/2.                             *)
(* ------------------------------------------------------------------------- *)

let VK_XI_ZERO_HALF = prove
 (`!s. rh_zeta_continuation s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2`,
  MP_TAC RH_MAIN_RIEMANN_HYPOTHESIS THEN
  REWRITE_TAC[rh_riemann_hypothesis] THEN DISCH_TAC THEN
  X_GEN_TAC `s:complex` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SMT_TAC[RH_PRIMES_ZETA_XI_NONZERO; RH_PRIMES_ZETA_XI_ZERO; RE_CX]);;

(* ------------------------------------------------------------------------- *)
(* f'/f on the line Re s = 9/20, for an admissible f whose zeros in the      *)
(* half-plane Re s > 0 have real part 1/2. The point s = 9/20 + i t is no    *)
(* zero of f and is at distance 31/20 from 2 + i t; the zeros of the list    *)
(* have real part 1/2, so each term of the sum over them is at most 20 at s. *)
(* ------------------------------------------------------------------------- *)

let VK_LD_LEFT = prove
 (`?C. !m K f.
        vk_admissible m K f /\
        (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2)
        ==> !t. norm(complex_derivative f (Cx(&9 / &20) + ii * Cx t) /
                     f(Cx(&9 / &20) + ii * Cx t))
                <= C * (log K + (&m + &1) * log(abs t + &2))`,
  X_CHOOSE_TAC `C:real` VK_LOCAL THEN EXISTS_TAC `&21 * C` THEN
  MAP_EVERY X_GEN_TAC [`m:num`; `K:real`; `f:complex->complex`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "zh")) THEN
  X_GEN_TAC `t:real` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:real` o C MATCH_MP
   (ASSUME `vk_admissible m K (f:complex->complex)`)) THEN
  INTRO_TAC "@n rho. r1 r2 r3 r4 r5" THEN
  ABBREV_TAC `s = Cx(&9 / &20) + ii * Cx t` THEN
  SUBGOAL_THEN `Re s = &9 / &20` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[RE_ADD; RE_CX; RE_MUL_II; IM_CX] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `norm(s - (Cx(&2) + ii * Cx t)) <= &33 / &20` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN
    REWRITE_TAC[COMPLEX_RING `(a + b) - (c + b):complex = a - c`;
                GSYM CX_SUB; COMPLEX_NORM_CX] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~((f:complex->complex) s = Cx(&0))` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "r4" (MP_TAC o SPEC `s:complex`) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `norm(vsum(1..n) (\i. inv(s - (rho:num->complex) i))) <= &n * &20`
  MP_TAC THENL
   [MP_TAC(ISPECL [`1..n`; `\i. inv(s - (rho:num->complex) i)`; `&20`]
      VSUM_NORM_BOUND) THEN
    REWRITE_TAC[FINITE_NUMSEG; CARD_NUMSEG_1; IN_NUMSEG] THEN
    DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `i:num` THEN
    DISCH_THEN(fun th ->
      USE_THEN "r1" (STRIP_ASSUME_TAC o C MATCH_MP th)) THEN
    SUBGOAL_THEN `Re((rho:num->complex) i) = &1 / &2` ASSUME_TAC THENL
     [USE_THEN "zh" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPEC `(rho:num->complex) i - (Cx(&2) + ii * Cx t)`
        COMPLEX_NORM_GE_RE_IM) THEN
      REWRITE_TAC[RE_SUB; RE_ADD; RE_CX; RE_MUL_II; IM_CX] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_NORM_INV] THEN
    GEN_REWRITE_TAC RAND_CONV
     [GSYM(REAL_RAT_REDUCE_CONV `inv(&1 / &20)`)] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    MP_TAC(SPEC `s - (rho:num->complex) i` COMPLEX_NORM_GE_RE_IM) THEN
    ASM_REWRITE_TAC[RE_SUB] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "r2" MP_TAC THEN
  MP_TAC(ISPECL
   [`complex_derivative f s / (f:complex->complex) s`;
    `vsum(1..n) (\i. inv(s - (rho:num->complex) i))`] NORM_TRIANGLE_SUB) THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The points with 9/20 <= Re z <= 2 and |Im z - t0| <= 1/2 lie in the disc  *)
(* of radius 33/20 about 2 + i t0: (31/20)^2 + (1/2)^2 < (33/20)^2.          *)
(* ------------------------------------------------------------------------- *)

let VK_XI_WINDOW_DISC = prove
 (`!z t0. &9 / &20 <= Re z /\ Re z <= &2 /\ abs(Im z - t0) <= &1 / &2
          ==> norm(z - (Cx(&2) + ii * Cx t0)) <= &33 / &20`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_POW_LE2_REV THEN
  EXISTS_TAC `2` THEN REWRITE_TAC[COMPLEX_SQNORM; ARITH] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  REWRITE_TAC[RE_SUB; IM_SUB; RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II;
              IM_MUL_II] THEN
  MATCH_MP_TAC(REAL_ARITH
   `x <= &961 / &400 /\ y <= &1 / &4 ==> x + y <= &1089 / &400`) THEN
  CONJ_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV
     [GSYM(REAL_RAT_REDUCE_CONV `(&31 / &20) pow 2`)];
    GEN_REWRITE_TAC RAND_CONV
     [GSYM(REAL_RAT_REDUCE_CONV `(&1 / &2) pow 2`)]] THEN
  REWRITE_TAC[GSYM REAL_LE_SQUARE_ABS] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The pigeonhole principle for a good height: given real numbers y 1, ...,  *)
(* y n, some point of [a,a + 1] is at distance at least 1/(2 (n + 1)) from   *)
(* all of them. The n + 1 points a + (2 k + 1)/(2 (n + 1)), k <= n, are at   *)
(* distances at least 1/(n + 1) from one another, so no y i is at distance   *)
(* less than 1/(2 (n + 1)) from two of them.                                 *)
(* ------------------------------------------------------------------------- *)

let VK_PIGEONHOLE_GAP = prove
 (`!n (y:num->real) a.
         ?T. a <= T /\ T <= a + &1 /\
             !i. 1 <= i /\ i <= n ==> inv(&2 * (&n + &1)) <= abs(y i - T)`,
  REPEAT GEN_TAC THEN ABBREV_TAC `e = inv(&2 * (&n + &1))` THEN
  SUBGOAL_THEN `&0 < e` ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN REWRITE_TAC[REAL_LT_INV_EQ] THEN
    MP_TAC(SPEC `n:num` REAL_POS) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?k. k <= n /\
        !i. 1 <= i /\ i <= n
            ==> e <= abs(y i - (a + (&2 * &k + &1) * e))`
  STRIP_ASSUME_TAC THENL
   [REFUTE_THEN(X_CHOOSE_TAC `i:num->num` o REWRITE_RULE
     [NOT_EXISTS_THM; TAUT `~(a /\ b) <=> a ==> ~b`; NOT_FORALL_THM;
      NOT_IMP; REAL_NOT_LE; RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
    SUBGOAL_THEN
     `?k k'. k <= n /\ k' <= n /\ (i:num->num) k = i k' /\ ~(k = k')`
    STRIP_ASSUME_TAC THENL
     [REFUTE_THEN(ASSUME_TAC o REWRITE_RULE
       [NOT_EXISTS_THM;
        TAUT `~(a /\ b /\ c /\ ~d) <=> a /\ b /\ c ==> d`]) THEN
      MP_TAC(ISPECL [`IMAGE (i:num->num) (0..n)`; `1..n`] CARD_SUBSET) THEN
      MP_TAC(ISPECL [`i:num->num`; `0..n`] CARD_IMAGE_INJ) THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; LE_0] THEN
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[CARD_NUMSEG; SUBSET; FORALL_IN_IMAGE; IN_NUMSEG; LE_0] THEN
      ASM_SIMP_TAC[] THEN ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(fun th ->
      MP_TAC(SPEC `k:num` th) THEN MP_TAC(SPEC `k':num` th)) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `(b ==> ~d) ==> (a /\ b) ==> ~(c /\ d)`) THEN
    SUBGOAL_THEN `e <= abs((&k - &k') * e)` MP_TAC THENL
     [REWRITE_TAC[REAL_ABS_MUL] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 < e ==> abs e = e`] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      REWRITE_TAC[REAL_ARITH
       `&1 <= abs(x - y) <=> x + &1 <= y \/ y + &1 <= x`] THEN
      REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_LE] THEN ASM_ARITH_TAC;
      REAL_ARITH_TAC];
    EXISTS_TAC `a + (&2 * &k + &1) * e` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_LE_ADDR; REAL_LE_LADD] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      MP_TAC(SPEC `k:num` REAL_POS) THEN REAL_ARITH_TAC;
      EXPAND_TAC "e" THEN REWRITE_TAC[GSYM real_div] THEN
      SUBGOAL_THEN `&0 < &2 * (&n + &1)`
       (fun th -> SIMP_TAC[REAL_LE_LDIV_EQ; th])
      THENL [MP_TAC(SPEC `n:num` REAL_POS) THEN REAL_ARITH_TAC; ALL_TAC] THEN
      UNDISCH_TAC `(k:num) <= n` THEN REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN
      REAL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* A good height in every interval [T0,T0 + 1], for both sides at once: a    *)
(* height T such that f has no zero on the segments from 9/20 + i T to       *)
(* 2 + i T and from 9/20 - i T to 2 - i T, and f'/f is small on both. Take   *)
(* the lists rho1 and rho2 of the local formula about 2 + i (T0 + 1/2) and   *)
(* about 2 - i (T0 + 1/2), with n1 and n2 entries, and let T be at distance  *)
(* at least 1/(2 (n1 + n2 + 1)) from the n1 + n2 numbers Im(rho1 i) and      *)
(* -Im(rho2 i) (VK_PIGEONHOLE_GAP). Each of the two segments lies in the     *)
(* disc of radius 33/20 of its formula; there is no zero of f on it, each    *)
(* term of the sum over the zeros is at most 2 (n1 + n2 + 1) there, and      *)
(* n1, n2 <= C (log K + (m + 1) log(T0 + 5/2)). The first lemma is the       *)
(* arithmetic of the last step, with m for n1 + n2, L1 for                   *)
(* log K + (m + 1) log(T0 + 5/2) and l for log K + (m + 1) log(T0 + 2); the  *)
(* second is one segment, with e for                                         *)
(* 2 (n1 + n2 + 1).                                                          *)
(* ------------------------------------------------------------------------- *)

let VK_LD_GOOD_HEIGHT =
  let lemma = prove
   (`!C m L1 l x v d.
          &0 < L1 /\ L1 <= &2 * l /\ &1 / &2 <= l /\ &0 <= m /\
          m <= C * L1 /\ x <= v + d /\ v <= m * &2 * (m + &1) /\ d <= C * L1
          ==> x <= (&8 * C pow 2 + &12 * C) * l pow 2`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= C` ASSUME_TAC THENL
     [ASM_MESON_TAC[REAL_LE_MUL_EQ; REAL_LE_TRANS]; ALL_TAC] THEN
    SUBGOAL_THEN `C * L1 <= C * &2 * l` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `m * &2 * (m + &1) <= (C * &2 * l) * &2 * (C * &2 * l + &1)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= (C * l) * (&2 * l - &1)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC];
      ASM_REAL_ARITH_TAC])
  and segment = prove
   (`!f:complex->complex n rho t0 T1 e B u.
          (!s. norm(s - (Cx(&2) + ii * Cx t0)) <= &7 / &4 /\ f s = Cx(&0)
               ==> ?i. 1 <= i /\ i <= n /\ rho i = s) /\
          (!s. norm(s - (Cx(&2) + ii * Cx t0)) <= &33 / &20 /\
               ~(f s = Cx(&0))
               ==> norm(complex_derivative f s / f s -
                        vsum(1..n) (\i. inv(s - rho i))) <= B) /\
          &0 < e /\ (!i. 1 <= i /\ i <= n ==> inv e <= abs(Im(rho i) - T1)) /\
          abs(T1 - t0) <= &1 / &2 /\ &9 / &20 <= u /\ u <= &2
          ==> ~(f(Cx u + ii * Cx T1) = Cx(&0)) /\
              norm(complex_derivative f (Cx u + ii * Cx T1) /
                   f(Cx u + ii * Cx T1)) <= &n * e + B`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC `s = Cx u + ii * Cx T1` THEN
    SUBGOAL_THEN `Re s = u /\ Im s = T1` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "s" THEN
      REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II; IM_MUL_II] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `norm(s - (Cx(&2) + ii * Cx t0)) <= &33 / &20`
    ASSUME_TAC THENL
     [MATCH_MP_TAC VK_XI_WINDOW_DISC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < inv e` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[REAL_LT_INV_EQ]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. 1 <= i /\ i <= n ==> inv e <= norm(s - (rho:num->complex) i)`
    ASSUME_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MP_TAC(SPEC `s - (rho:num->complex) i` COMPLEX_NORM_GE_RE_IM) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
      ASM_REWRITE_TAC[IM_SUB] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [ASM_SMT_TAC[COMPLEX_SUB_REFL; COMPLEX_NORM_0]; DISCH_TAC] THEN
    TRANS_TAC REAL_LE_TRANS
     `norm(vsum(1..n) (\i. inv(s - (rho:num->complex) i))) +
      norm(complex_derivative f s / f s -
           vsum(1..n) (\i. inv(s - (rho:num->complex) i)))` THEN
    REWRITE_TAC[NORM_TRIANGLE_SUB] THEN MATCH_MP_TAC REAL_LE_ADD2 THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`1..n`; `\i. inv(s - (rho:num->complex) i)`; `e:real`]
      VSUM_NORM_BOUND) THEN
    REWRITE_TAC[FINITE_NUMSEG; CARD_NUMSEG_1; IN_NUMSEG] THEN
    DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_INV] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_INV_INV] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN ASM_SIMP_TAC[]) in
  prove
   (`?C. !m K f.
          vk_admissible m K f
          ==> !T0. &0 <= T0
                   ==> ?T. T0 <= T /\ T <= T0 + &1 /\
                           !u. &9 / &20 <= u /\ u <= &2
                               ==> ~(f(Cx u + ii * Cx T) = Cx(&0)) /\
                                   ~(f(Cx u - ii * Cx T) = Cx(&0)) /\
                                   norm(complex_derivative f
                                         (Cx u + ii * Cx T) /
                                        f(Cx u + ii * Cx T))
                                   <= C * (log K + (&m + &1) *
                                                   log(T0 + &2)) pow 2 /\
                                   norm(complex_derivative f
                                         (Cx u - ii * Cx T) /
                                        f(Cx u - ii * Cx T))
                                   <= C * (log K + (&m + &1) *
                                                   log(T0 + &2)) pow 2`,
    X_CHOOSE_TAC `C:real` VK_LOCAL THEN
    EXISTS_TAC `&8 * (&2 * C) pow 2 + &12 * (&2 * C)` THEN
    MAP_EVERY X_GEN_TAC [`m:num`; `K:real`; `f:complex->complex`] THEN
    DISCH_TAC THEN X_GEN_TAC `T0:real` THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [vk_admissible]) THEN
    FIRST_X_ASSUM(MP_TAC o C MATCH_MP
     (ASSUME `vk_admissible m K (f:complex->complex)`)) THEN
    DISCH_THEN(fun th ->
      MP_TAC(SPEC `--(T0 + &1 / &2)` th) THEN
      MP_TAC(SPEC `T0 + &1 / &2` th)) THEN
    ASM_SIMP_TAC[REAL_ARITH
     `&0 <= T0
      ==> abs(T0 + &1 / &2) + &2 = T0 + &5 / &2 /\
          abs(--(T0 + &1 / &2)) + &2 = T0 + &5 / &2`] THEN
    SUBGOAL_THEN
     `&0 < log K + (&m + &1) * log(T0 + &5 / &2) /\
      log K + (&m + &1) * log(T0 + &5 / &2)
      <= &2 * (log K + (&m + &1) * log(T0 + &2)) /\
      &1 / &2 <= log K + (&m + &1) * log(T0 + &2)`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN
       `&0 <= log K /\ &0 < log(T0 + &5 / &2) /\
        log(T0 + &5 / &2) <= &2 * log(T0 + &2) /\ &1 / &2 <= log(T0 + &2)`
      STRIP_ASSUME_TAC THENL
       [REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC LOG_POS THEN ASM_REWRITE_TAC[];
          MATCH_MP_TAC LOG_POS_LT THEN ASM_REAL_ARITH_TAC;
          ASM_SIMP_TAC[GSYM LOG_POW;
                       REAL_ARITH `&0 <= T0 ==> &0 < T0 + &2`] THEN
          MATCH_MP_TAC LOG_MONO_LE_IMP THEN
          MP_TAC(SPEC `T0:real` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC;
          MP_TAC(SPECL [`&2`; `T0 + &2`] LOG_MONO_LE_IMP) THEN
          MP_TAC LOG_2_BOUNDS THEN ASM_REAL_ARITH_TAC];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `&0 <= &m * log(T0 + &5 / &2) /\ &0 <= &m * log(T0 + &2) /\
        &m * log(T0 + &5 / &2) <= &m * &2 * log(T0 + &2)`
      MP_TAC THENL
       [REPEAT CONJ_TAC THEN
        (MATCH_MP_TAC REAL_LE_MUL ORELSE MATCH_MP_TAC REAL_LE_LMUL) THEN
        REWRITE_TAC[REAL_POS] THEN ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    ABBREV_TAC `L1 = log K + (&m + &1) * log(T0 + &5 / &2)` THEN
    ABBREV_TAC `l = log K + (&m + &1) * log(T0 + &2)` THEN
    INTRO_TAC "@n1 rho1. a1 a2 a3 a4 a5" THEN
    INTRO_TAC "@n2 rho2. b1 b2 b3 b4 b5" THEN
    X_CHOOSE_THEN `T1:real`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "gap")))
     (REWRITE_RULE[] (ISPECL
       [`n1 + n2:num`;
        `\i. if i <= n1 then Im((rho1:num->complex) i)
             else --Im((rho2:num->complex) (i - n1))`;
        `T0:real`] VK_PIGEONHOLE_GAP)) THEN
    EXISTS_TAC `T1:real` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `u:real` THEN STRIP_TAC THEN
    SUBGOAL_THEN `Cx u - ii * Cx T1 = Cx u + ii * Cx(--T1)` SUBST1_TAC THENL
     [REWRITE_TAC[CX_NEG] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    ABBREV_TAC `e = &2 * (&(n1 + n2) + &1)` THEN
    SUBGOAL_THEN
     `&0 < e /\ &n1 * e <= &(n1 + n2) * e /\ &n2 * e <= &(n1 + n2) * e`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
       [EXPAND_TAC "e" THEN MP_TAC(SPEC `n1 + n2:num` REAL_POS) THEN
        REAL_ARITH_TAC;
        DISCH_TAC THEN CONJ_TAC THEN MATCH_MP_TAC REAL_LE_RMUL THEN
        ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_OF_NUM_LE] THEN ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(!i. 1 <= i /\ i <= n1
           ==> inv e <= abs(Im((rho1:num->complex) i) - T1)) /\
      (!i. 1 <= i /\ i <= n2
           ==> inv e <= abs(Im((rho2:num->complex) i) - --T1))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN X_GEN_TAC `i:num` THEN STRIP_TAC THENL
       [REMOVE_THEN "gap" (MP_TAC o SPEC `i:num`) THEN
        ASM_SIMP_TAC[ARITH_RULE `i:num <= n1 ==> i <= n1 + n2`];
        REMOVE_THEN "gap" (MP_TAC o SPEC `n1 + i:num`) THEN
        ASM_SIMP_TAC[ARITH_RULE
         `1 <= i ==> 1 <= n1 + i /\ ~(n1 + i <= n1)`;
         LE_ADD_LCANCEL; ADD_SUB2] THEN
        REAL_ARITH_TAC];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`f:complex->complex`; `n2:num`; `rho2:num->complex`;
      `--(T0 + &1 / &2)`; `--T1`; `e:real`; `C * L1`; `u:real`] segment) THEN
    MP_TAC(ISPECL
     [`f:complex->complex`; `n1:num`; `rho1:num->complex`;
      `T0 + &1 / &2`; `T1:real`; `e:real`; `C * L1`; `u:real`] segment) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC lemma THEN
    EXISTS_TAC `&(n1 + n2)` THEN EXISTS_TAC `L1:real` THENL
     [EXISTS_TAC `&n1 * e`; EXISTS_TAC `&n2 * e`] THEN
    EXISTS_TAC `C * L1` THEN
    ASM_REWRITE_TAC[REAL_POS; GSYM REAL_OF_NUM_ADD] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM REAL_OF_NUM_ADD]) THEN
    MAP_EVERY (MP_TAC o C SPEC REAL_POS) [`n1:num`; `n2:num`] THEN
    ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A good height for Z: the upper segment of the case m = 2, K = 12, where   *)
(* (log 12 + 3 log(T0 + 2))^2 <= 225 log(T0 + 2)^2.                          *)
(* ------------------------------------------------------------------------- *)

let VK_XI_LD_GOOD_HEIGHT = prove
 (`?C. !T0. &0 <= T0
            ==> ?T. T0 <= T /\ T <= T0 + &1 /\
                    !u. &9 / &20 <= u /\ u <= &2
                        ==> ~(rh_zeta_continuation(Cx u + ii * Cx T) =
                              Cx(&0)) /\
                            norm(rh_primes_zeta_xi_ld(Cx u + ii * Cx T))
                            <= C * log(T0 + &2) pow 2`,
  X_CHOOSE_TAC `C:real` VK_LD_GOOD_HEIGHT THEN
  EXISTS_TAC `&225 * abs C` THEN X_GEN_TAC `T0:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `T0:real` o C MATCH_MP VK_XI_ADMISSIBLE o
    SPECL [`2`; `&12`; `rh_zeta_continuation`]) THEN
  ASM_REWRITE_TAC[GSYM rh_primes_zeta_xi_ld] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `T1:real` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `u:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `u:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o CONJUNCT1 o CONJUNCT2)) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `a <= b ==> x <= a ==> x <= b`) THEN
  MP_TAC(SPEC `T0 + &2` VK_LOG_12) THEN
  ASM_SIMP_TAC[LOG_MUL; REAL_ARITH `&0 < &12`;
               REAL_ARITH `&0 <= T0 ==> &0 < T0 + &2`] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  ASSUME_TAC(MATCH_MP LOG_POS (REAL_ARITH `&1 <= &12`)) THEN
  TRANS_TAC REAL_LE_TRANS
   `abs C * (log(&12) + (&2 + &1) * log(T0 + &2)) pow 2` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    REAL_ARITH_TAC;
    REWRITE_TAC[REAL_ARITH `(&225 * c) * l pow 2 = c * (&15 * l) pow 2`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The zeros of f in a window of height one, with their orders: they are in  *)
(* the list of the local formula about 2 + i t0, each as often as its order, *)
(* so the orders add up to at most the length of the list. The window ends   *)
(* at Re z = 2, so that it lies in the disc of radius 33/20.                 *)
(* ------------------------------------------------------------------------- *)

let VK_ZEROS_WINDOW = prove
 (`?C. !m K f.
        vk_admissible m K f
        ==> !t0. FINITE {z | f z = Cx(&0) /\ &9 / &20 <= Re z /\
                             Re z <= &2 /\ abs(Im z - t0) <= &1 / &2} /\
                 sum {z | f z = Cx(&0) /\ &9 / &20 <= Re z /\
                          Re z <= &2 /\ abs(Im z - t0) <= &1 / &2}
                     (\z. &(vk_order f z))
                 <= C * (log K + (&m + &1) * log(abs t0 + &2))`,
  X_CHOOSE_TAC `C:real` VK_LOCAL THEN EXISTS_TAC `C:real` THEN
  MAP_EVERY X_GEN_TAC [`m:num`; `K:real`; `f:complex->complex`] THEN
  DISCH_TAC THEN X_GEN_TAC `t0:real` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t0:real` o C MATCH_MP
   (ASSUME `vk_admissible m K (f:complex->complex)`)) THEN
  INTRO_TAC "@n rho. r1 r2 r3 r4 r5" THEN
  ABBREV_TAC
   `W = {z | (f:complex->complex) z = Cx(&0) /\ &9 / &20 <= Re z /\
             Re z <= &2 /\ abs(Im z - t0) <= &1 / &2}` THEN
  SUBGOAL_THEN
   `!z. z IN W
        ==> norm(z - (Cx(&2) + ii * Cx t0)) <= &33 / &20 /\
            (f:complex->complex) z = Cx(&0)`
  ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `z:complex` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC VK_XI_WINDOW_DISC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `W SUBSET IMAGE (rho:num->complex) (1..n)` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_IMAGE; IN_NUMSEG] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(IMAGE (rho:num->complex) (1..n))` ASSUME_TAC THENL
   [SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `&n` THEN ASM_REWRITE_TAC[] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum (IMAGE (rho:num->complex) (1..n))
        (\z. &(CARD {i | 1 <= i /\ i <= n /\ rho i = z}))` THEN
  CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS
     `sum W (\z. &(CARD {i | 1 <= i /\ i <= n /\
                             (rho:num->complex) i = z}))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_EQ_IMP_LE THEN MATCH_MP_TAC SUM_EQ THEN
      REWRITE_TAC[] THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN ASM_REWRITE_TAC[REAL_POS]];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    MP_TAC(ISPECL [`rho:num->complex`; `\i:num. &1`; `1..n`]
      SUM_IMAGE_GEN) THEN
    REWRITE_TAC[FINITE_NUMSEG; SUM_CONST_NUMSEG; ADD_SUB; REAL_MUL_RID] THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC SUM_EQ THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SIMP_TAC[SUM_CONST; FINITE_RESTRICT; FINITE_NUMSEG; REAL_MUL_RID] THEN
    REWRITE_TAC[IN_NUMSEG; CONJ_ASSOC]]);;

prioritize_real();;
prioritize_num();;
