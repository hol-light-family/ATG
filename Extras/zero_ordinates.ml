(* ========================================================================= *)
(* After the Riemann-von Mangoldt formula: the zeros of the Riemann zeta     *)
(* function in short intervals, and the n-th zero.                           *)
(*                                                                           *)
(*   ZETA_ZEROS_UNIT_INTERVAL                                                *)
(*     |- ?C. !T. &2 <= T                                                    *)
(*                ==> sum {t | T < t /\ t <= T + &1 /\                       *)
(*                             riemann_zeta(Cx(&1 / &2) + ii * Cx t) =       *)
(*                             Cx(&0)}                                       *)
(*                        (\t. &(minimal k.                                  *)
(*                                 ~(higher_complex_derivative k             *)
(*                                     riemann_zeta                          *)
(*                                     (Cx(&1 / &2) + ii * Cx t) =           *)
(*                                   Cx(&0))))                               *)
(*                    <= C * log T                                           *)
(*   ZETA_ZERO_GAP_BOUNDED                                                   *)
(*     |- ?C. !T. C <= T                                                     *)
(*                ==> ?t. T < t /\ t <= T + C /\                             *)
(*                        riemann_zeta(Cx(&1 / &2) + ii * Cx t) = Cx(&0)     *)
(*   ZETA_ZERO_ORDINATE_EXISTS                                               *)
(*     |- !n. 1 <= n                                                         *)
(*            ==> ?!g. &n <=                                                 *)
(*                     sum {t | &0 < t /\ t <= g /\                          *)
(*                              riemann_zeta(Cx(&1 / &2) + ii * Cx t) =      *)
(*                              Cx(&0)}                                      *)
(*                         (\t. &(minimal k.                                 *)
(*                                  ~(higher_complex_derivative k            *)
(*                                      riemann_zeta                         *)
(*                                      (Cx(&1 / &2) + ii * Cx t) =          *)
(*                                    Cx(&0)))) /\                           *)
(*                     (!u. u < g                                            *)
(*                          ==> sum {t | &0 < t /\ t <= u /\                 *)
(*                                       riemann_zeta                        *)
(*                                        (Cx(&1 / &2) + ii * Cx t) =        *)
(*                                       Cx(&0)}                             *)
(*                                  (\t. &(minimal k.                        *)
(*                                           ~(higher_complex_derivative k   *)
(*                                               riemann_zeta                *)
(*                                               (Cx(&1 / &2) + ii * Cx t) = *)
(*                                             Cx(&0))))                     *)
(*                              < &n)                                        *)
(*   ZETA_ZERO_ORDINATE_ASYMPTOTIC                                           *)
(*     |- !e. &0 < e                                                         *)
(*            ==> ?N. !n g.                                                  *)
(*                  N <= n /\                                                *)
(*                  &n <=                                                    *)
(*                  sum {t | &0 < t /\ t <= g /\                             *)
(*                           riemann_zeta(Cx(&1 / &2) + ii * Cx t) = Cx(&0)} *)
(*                      (\t. &(minimal k.                                    *)
(*                               ~(higher_complex_derivative k riemann_zeta  *)
(*                                   (Cx(&1 / &2) + ii * Cx t) =             *)
(*                                 Cx(&0)))) /\                              *)
(*                  (!u. u < g                                               *)
(*                       ==> sum {t | &0 < t /\ t <= u /\                    *)
(*                                    riemann_zeta                           *)
(*                                     (Cx(&1 / &2) + ii * Cx t) =           *)
(*                                    Cx(&0)}                                *)
(*                               (\t. &(minimal k.                           *)
(*                                        ~(higher_complex_derivative k      *)
(*                                            riemann_zeta                   *)
(*                                            (Cx(&1 / &2) + ii * Cx t) =    *)
(*                                          Cx(&0))))                        *)
(*                           < &n)                                           *)
(*                  ==> abs(g * log(&n) / (&2 * pi * &n) - &1) <= e          *)
(*   ZETA_ZERO_COUNT_LIMIT                                                   *)
(*     |- ((\T. sum {t | &0 < t /\ t <= T /\                                 *)
(*                       riemann_zeta(Cx(&1 / &2) + ii * Cx t) = Cx(&0)}     *)
(*                  (\t. &(minimal k.                                        *)
(*                           ~(higher_complex_derivative k riemann_zeta      *)
(*                               (Cx(&1 / &2) + ii * Cx t) =                 *)
(*                             Cx(&0)))) /                                   *)
(*              (T * log T)) ---> inv(&2 * pi)) at_posinfinity               *)
(*                                                                           *)
(* In the usual notation. Let N(T) be the number of the zeros 1/2 + i t of   *)
(* zeta on the critical line with 0 < t <= T, a zero of order m counted m    *)
(* times: the sum of RIEMANN_VON_MANGOLDT_LINE (Extras/zero_counting.ml),    *)
(* which is written out in the statements, with the order of the zero as     *)
(* the least k such that the k-th derivative of zeta at 1/2 + i t is not 0.  *)
(* The real numbers t with zeta(1/2 + i t) = 0 are called ordinates here.    *)
(* Then                                                                      *)
(*   N(T + 1) - N(T) <= C log T for T >= 2;                                  *)
(*   every interval (T, T + C] with T >= C contains an ordinate (one         *)
(*     constant C serves as the threshold and as the length);                *)
(*   for every n >= 1 there is exactly one real number g with N(g) >= n and  *)
(*     N(u) < n for all u < g;                                               *)
(*   g log n / (2 pi n) tends to 1 as n tends to infinity, for these g;      *)
(*   N(T) / (T log T) tends to 1 / (2 pi) as T tends to infinity.            *)
(* The number g of the third statement is the n-th positive ordinate         *)
(* gamma_n, when the positive ordinates are listed in increasing order, each *)
(* as often as the order of its zero says: N is a step function that does    *)
(* not decrease, is continuous from the right, and jumps at each ordinate by *)
(* the order of the zero. No enumeration of the zeros and no constant is     *)
(* defined: the fourth statement speaks of all n and g with N(g) >= n and    *)
(* N(u) < n for all u < g, and the third says that for every n >= 1 there is *)
(* exactly one such g. So the fourth is the classical                        *)
(*   gamma_n = (2 pi n / log n) (1 + o(1)).                                  *)
(* The ratio tends to 1 slowly: it is still 1.56 at n = 1000, where          *)
(* gamma_n = 1419.42.                                                        *)
(*                                                                           *)
(* These are standard companions of the formula of Riemann and von Mangoldt: *)
(* see E. C. Titchmarsh, The theory of the Riemann zeta-function, chapter    *)
(* IX, and H. Davenport, Multiplicative number theory, chapter 15, where the *)
(* first is a step of the proof of the formula. That the gaps between        *)
(* consecutive ordinates tend to 0 (J. E. Littlewood, 1924) needs more than  *)
(* a remainder O(log T) in the formula: it is ZETA_ZERO_GAP_LITTLEWOOD of    *)
(* Extras/zero_gaps.ml, which stands on the remainder O(log T / log log T)   *)
(* of Extras/zero_counting_littlewood.ml.                                    *)
(*                                                                           *)
(* The statements have no hypothesis. They are about the zeros on the        *)
(* critical line, as RIEMANN_VON_MANGOLDT_LINE is, and they are derived from *)
(* that theorem, whose proof in this repository uses the Riemann hypothesis  *)
(* (RH_MAIN_RIEMANN_HYPOTHESIS, RH/riemann_hypothesis.ml): by it the zeros   *)
(* of zeta in the critical strip are the points 1/2 + i t. The classical     *)
(* theorems, which need no hypothesis, are the same statements for the       *)
(* ordinates of all the zeros in the critical strip. For the zeros on the    *)
(* line alone, the first statement is a consequence of the classical one,    *)
(* and the third follows from Hardy's theorem of 1914 that infinitely many   *)
(* zeros lie on the line; the second, the fourth and the fifth are           *)
(* consequences of the Riemann hypothesis. In the statements:                *)
(*                                                                           *)
(* - riemann_zeta is the zeta function of HOL Light (Multivariate/zeta.ml),  *)
(*   Cx embeds the real numbers in the complex numbers and ii is the         *)
(*   imaginary unit; minimal k. P k is the least natural number k with P k,  *)
(*   and higher_complex_derivative k f z is the k-th derivative of f at z.   *)
(* - The sets are finite (ZETA_ZERO_ORDINATES_FINITE), so that the sums are  *)
(*   sums over the ordinates.                                                *)
(* - log is the natural logarithm, and (f ---> l) at_posinfinity says that   *)
(*   f(T) tends to l as the real number T tends to infinity                  *)
(*   (Multivariate/realanalysis.ml of HOL Light).                            *)
(*                                                                           *)
(* The proofs, in the order of the file. All of them are real analysis on    *)
(* RIEMANN_VON_MANGOLDT_LINE: with a constant B and                          *)
(*   F(T) = (T / 2 pi) log(T / 2 pi) - T / 2 pi,                             *)
(* |N(T) - F(T)| <= B log T for T >= 2.                                      *)
(*                                                                           *)
(* The counting function. The ordinates in (0,b] are finitely many           *)
(* (ZETA_ZERO_ORDINATES_FINITE): the points 1/2 + i t are zeros of           *)
(* Z(s) = (s - 1) zeta(s) in the half-plane Re s > 0, and these are finitely *)
(* many up to a height (RVM_ZEROS_FINITE of Extras/zero_counting.ml). So a   *)
(* sum over the ordinates in (a,b] is the difference of the sums over (0,b]  *)
(* and (0,a], for 0 <= a <= b (ZETA_ZERO_COUNT_WINDOW), and the sum over the *)
(* ordinates in (0,b] of a function without negative values does not         *)
(* decrease with b (ZETA_ZERO_COUNT_MONO). These two lemmas and              *)
(* ZETA_ZERO_COUNT_ATTAINED below are stated for an arbitrary summand; the   *)
(* theorems use them with the order of the zero.                             *)
(*                                                                           *)
(* The unit interval. N(T + 1) - N(T) is at most                             *)
(* F(T + 1) - F(T) + B (log(T + 1) + log T). The main term moves by at most  *)
(* 3 log T (RVM_MAIN_TERM_STEP of Extras/zero_counting.ml with Q = 1, whose  *)
(* main term is 2 F), and each of the two remainders is at most 3 |B| log T  *)
(* (RVM_ABSORB of the same file). So C = 6 |B| + 3 serves.                   *)
(*                                                                           *)
(* The gap. The function x log x - x has the derivative log x and lies above *)
(* its tangents: (y - x) log x <= (y log y - y) - (x log x - x) for          *)
(* x, y > 0 (ZETA_ZERO_MAIN_TERM_STEP, from log u <= u - 1 at u = x / y).    *)
(* At x = T / 2 pi and y = (T + C) / 2 pi this is                            *)
(*   F(T + C) - F(T) >= (C / 2 pi) log(T / 2 pi).                            *)
(* Let C = 48 |B| + 64 and T >= C. Then (2 pi)^2 <= 64 <= T, so that         *)
(* log(T / 2 pi) >= (log T) / 2, and C / 2 pi >= C / 8; and                  *)
(* log(T + C) <= 2 log T (the logarithms: ZETA_ZERO_GAP_LOG_BOUNDS). Hence   *)
(*   N(T + C) - N(T) >= (C / 16 - 3 |B|) log T = 4 log T > 0,                *)
(* while a sum over an empty set of ordinates is 0.                          *)
(*                                                                           *)
(* The linear form. For the last three theorems a weaker form of the formula *)
(* is enough: |2 pi N(T) - T log T| <= A T for T >= 2                        *)
(* (ZETA_ZERO_COUNT_LINEAR), as 2 pi F(T) = T log T - (log(2 pi) + 1) T and  *)
(* log T <= T.                                                               *)
(*                                                                           *)
(* The n-th ordinate exists. If N(b) is not 0, there is an ordinate in       *)
(* (0,b]; the largest one, g, has N(g) = N(b), because the ordinates in      *)
(* (0,g] are those in (0,b] (ZETA_ZERO_COUNT_ATTAINED). Let n >= 1. By the   *)
(* linear form N(b) >= n at b = exp(|A| + 2 pi) + n + 2: there               *)
(* 2 pi N(b) >= b (log b - |A|) >= 2 pi b. So N(g0) = N(b) >= n at an        *)
(* ordinate g0 <= b, and the set of the ordinates t <= b with N(t) >= n is   *)
(* finite and not empty. Let g be its least element. Then N(g) >= n; and if  *)
(* N(u) >= n for a number u < g, then N(g1) = N(u) >= n at an ordinate       *)
(* g1 <= u < g, against the choice of g. If g1 < g2 both had the property,   *)
(* N(g1) < n by the property of g2, which is not so: hence the uniqueness.   *)
(*                                                                           *)
(* The n-th ordinate, asymptotically. ZETA_ZERO_ORDINATE_INVERSION is the    *)
(* real analysis: let b > 0 and e > 0, and let C be a real number; for all   *)
(* large g, every x with |b x - g log g| <= C g satisfies                    *)
(* |g log x / (b x) - 1| <= e. For put l = log g and w = b x / g, so that    *)
(* |w - l| <= |C|, x = g w / b and                                           *)
(*   g log x / (b x) - 1 = (l - w + log w - log b) / w.                      *)
(* Let K = |log(2 / e)| + |log b| + |C| and l >= 1 + |C| + 2 K / e. Then     *)
(* w >= 1 and K <= (e / 2) w, and 0 <= log w <= (e / 2) w + |log(2 / e)| - 1 *)
(* (from log u <= u - 1 at u = (e / 2) w). So                                *)
(*   -K <= l - w + log w - log b <= (e / 2) w + K - 1,                       *)
(* and both bounds are at most e w in absolute value. So                     *)
(* g >= exp(1 + |C| + 2 K / e) is large enough.                              *)
(* ZETA_ZERO_ORDINATE_GENERAL is the statement for a counting function: let  *)
(* N be a real function that does not decrease, with                         *)
(* |b N(t) - t log t| <= A t for t >= 2, where b > 0. Then for every e > 0   *)
(* and all large n, every g with N(g) >= n and N(u) < n for all u < g        *)
(* satisfies |g log n / (b n) - 1| <= e. For let G be a bound of the         *)
(* inversion for C = |A| + 1, and M a natural number above N(max(G,3)). If   *)
(* n >= M and N(g) >= n, then g > max(G,3), because N does not decrease.     *)
(* Then b n <= b N(g) <= g log g + |A| g and                                 *)
(*   b n >= b N(g - 1) >= (g - 1) log(g - 1) - |A| g >= g log g - g - |A| g, *)
(* the last by ZETA_ZERO_MAIN_TERM_STEP at the points g and g - 1 and by     *)
(* log g <= g - 1. So |b n - g log g| <= (|A| + 1) g, and the inversion      *)
(* applies to x = n. The theorem is the case of N(T) and b = 2 pi, by        *)
(* ZETA_ZERO_COUNT_LINEAR and ZETA_ZERO_COUNT_MONO.                          *)
(*                                                                           *)
(* The limit. |N(T) / (T log T) - 1 / (2 pi)| is                             *)
(* |2 pi N(T) - T log T| / (2 pi T log T) <= |A| / (2 pi log T), which is    *)
(* less than e for T >= exp(|A| / e) + 2.                                    *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   ZETA_ZERO_ORDINATES_FINITE    the ordinates in (0,b] are finitely many  *)
(*   ZETA_ZERO_COUNT_WINDOW        a sum over the ordinates in (a,b] is the  *)
(*                                 difference of the sums over (0,b] and     *)
(*                                 (0,a]                                     *)
(*   ZETA_ZERO_COUNT_MONO          the sum over the ordinates in (0,b] of a  *)
(*                                 function without negative values does not *)
(*                                 decrease with b                           *)
(*   ZETA_ZERO_MAIN_TERM_STEP      x log x - x lies above its tangents       *)
(*   ZETA_ZERO_GAP_LOG_BOUNDS      for b >= 64 and 0 <= c <= b: log b > 0,   *)
(*                                 2 log(2 pi) <= log b and                  *)
(*                                 0 <= log(b + c) <= 2 log b                *)
(*   ZETA_ZERO_COUNT_LINEAR        2 pi N(T) = T log T + O(T)                *)
(*   ZETA_ZERO_COUNT_ATTAINED      a sum over the ordinates in (0,b] that is *)
(*                                 not 0 is the sum over those in (0,g], for *)
(*                                 an ordinate g <= b                        *)
(*   ZETA_ZERO_ORDINATE_INVERSION  if b x = g log g + O(g), then             *)
(*                                 g log x / (b x) tends to 1                *)
(*   ZETA_ZERO_ORDINATE_GENERAL    the n-th jump of a function N that does   *)
(*                                 not decrease, with                        *)
(*                                 b N(t) = t log t + O(t)                   *)
(*                                                                           *)
(* Needs: Extras/zero_counting.ml (RIEMANN_VON_MANGOLDT_LINE, RVM_ABSORB,    *)
(* RVM_ZEROS_FINITE, RVM_ZERO_STRIP, RVM_MAIN_TERM_STEP) and, in its load,   *)
(* RH/rh_rational.ml (rh_zeta_continuation), Extras/von_koch_zeta.ml         *)
(* (VK_XI_ADMISSIBLE, VK_XI_ZERO_HALF) and Extras/von_koch_contour.ml        *)
(* (VK_LOG_LE). Of HOL Light, all in that load: ANT/algmisc.ml               *)
(* (REAL_LE_LMUL_ABS), Multivariate/transcendentals.ml (log with LOG_LE,     *)
(* LOG_LE_STRONG, LOG_LT_X, LOG_POS, LOG_POS_LT, LOG_MONO_LE_IMP, LOG_MUL,   *)
(* LOG_DIV, LOG_POW, LOG_EXP and LOG_1; PI_APPROX_32),                       *)
(* Multivariate/realanalysis.ml (REALLIM_AT_POSINFINITY) and the core        *)
(* (SUM_DIFF, SUM_SUBSET_SIMPLE, SUP_FINITE, INF_FINITE, REAL_ARCH_LT).      *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/zero_counting.ml";;
type_invention_error := false;;
needs "RH/rh_rational.ml";;
type_invention_error := false;;
needs "Extras/von_koch_zeta.ml";;
type_invention_error := false;;
needs "Extras/von_koch_contour.ml";;
type_invention_error := false;;
needs "ANT/algmisc.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Multivariate/realanalysis.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The ordinates up to a height are finitely many. If zeta(1/2 + i t) = 0    *)
(* and 0 < t <= b, then z = 1/2 + i t is a zero of Z(s) = (s - 1) zeta(s),   *)
(* the entire function rh_zeta_continuation of RH/rh_rational.ml             *)
(* (RVM_ZERO_STRIP), with Re z > 0 and |Im z| <= b. These zeros are finitely *)
(* many (RVM_ZEROS_FINITE, for the admissible function Z, whose zeros in     *)
(* the half-plane lie on the line Re s = 1/2: VK_XI_ADMISSIBLE and           *)
(* VK_XI_ZERO_HALF), and t is the imaginary part of z.                       *)
(* ------------------------------------------------------------------------- *)

let ZETA_ZERO_ORDINATES_FINITE = prove
 (`!b. FINITE {t | &0 < t /\ t <= b /\
                   riemann_zeta(Cx(&1 / &2) + ii * Cx t) = Cx(&0)}`,
  GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `IMAGE Im {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
                  abs(Im z) <= b}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_IMAGE THEN MATCH_MP_TAC RVM_ZEROS_FINITE THEN
    MAP_EVERY EXISTS_TAC [`2`; `&12`] THEN
    REWRITE_TAC[VK_XI_ADMISSIBLE; VK_XI_ZERO_HALF];
    REWRITE_TAC[SUBSET; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `t:real` THEN
    STRIP_TAC THEN EXISTS_TAC `Cx(&1 / &2) + ii * Cx t` THEN
    MP_TAC(SPECL [`Cx(&1 / &2) + ii * Cx t`; `b:real`] RVM_ZERO_STRIP) THEN
    ASM_REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II; IM_MUL_II;
                    REAL_ADD_LID; REAL_NEG_0; REAL_ADD_RID] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN SIMP_TAC[] THEN
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Sums over the ordinates, for an arbitrary summand f. For 0 <= a <= b the  *)
(* ordinates in (0,b] that are not in (0,a] are those in (a,b], so that the  *)
(* sum over (a,b] is the difference of the sums over (0,b] and (0,a]         *)
(* (SUM_DIFF). If f has no negative value, the sum over (0,a] is at most the *)
(* sum over (0,b] for a <= b (SUM_SUBSET_SIMPLE).                            *)
(* ------------------------------------------------------------------------- *)

let ZETA_ZERO_COUNT_WINDOW = prove
 (`!f a b. &0 <= a /\ a <= b
           ==> sum {t | a < t /\ t <= b /\
                        riemann_zeta(Cx(&1 / &2) + ii * Cx t) = Cx(&0)} f =
               sum {t | &0 < t /\ t <= b /\
                        riemann_zeta(Cx(&1 / &2) + ii * Cx t) = Cx(&0)} f -
               sum {t | &0 < t /\ t <= a /\
                        riemann_zeta(Cx(&1 / &2) + ii * Cx t) = Cx(&0)} f`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (rand o rand) SUM_DIFF o rand o snd) THEN
  REWRITE_TAC[ZETA_ZERO_ORDINATES_FINITE] THEN ANTS_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_DIFF; IN_ELIM_THM] THEN X_GEN_TAC `t:real` THEN
  ASM_CASES_TAC `riemann_zeta(Cx(&1 / &2) + ii * Cx t) = Cx(&0)` THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let ZETA_ZERO_COUNT_MONO = prove
 (`!f a b. (!t. &0 <= f t) /\ a <= b
           ==> sum {t | &0 < t /\ t <= a /\
                        riemann_zeta(Cx(&1 / &2) + ii * Cx t) = Cx(&0)} f <=
               sum {t | &0 < t /\ t <= b /\
                        riemann_zeta(Cx(&1 / &2) + ii * Cx t) = Cx(&0)} f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
  ASM_REWRITE_TAC[ZETA_ZERO_ORDINATES_FINITE; SUBSET; IN_ELIM_THM] THEN
  GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The zeros with ordinate in (T, T + 1], counted with their orders, are     *)
(* O(log T). Let B be a constant of RIEMANN_VON_MANGOLDT_LINE and            *)
(* F(T) = (T / 2 pi) log(T / 2 pi) - T / 2 pi. The sum is N(T + 1) - N(T),   *)
(* which is at most F(T + 1) - F(T) + B (log(T + 1) + log T). The main term  *)
(* of RVM_MAIN_TERM_STEP is 2 F for Q = 1, so that F(T + 1) - F(T) is at     *)
(* most 3 log T; and B log u <= 3 |B| log T for 1 <= u <= T + 3 (RVM_ABSORB  *)
(* of Extras/zero_counting.ml with m = 0 and K = 1), here for u = T + 1 and  *)
(* for u = T. So C = 6 |B| + 3 serves.                                       *)
(* ------------------------------------------------------------------------- *)

let ZETA_ZEROS_UNIT_INTERVAL = prove
 (`?C. !T. &2 <= T
           ==> sum {t | T < t /\ t <= T + &1 /\
                        riemann_zeta(Cx(&1 / &2) + ii * Cx t) = Cx(&0)}
                   (\t. &(minimal k. ~(higher_complex_derivative k
                                         riemann_zeta
                                         (Cx(&1 / &2) + ii * Cx t) =
                                       Cx(&0))))
               <= C * log T`,
  X_CHOOSE_TAC `B:real` RIEMANN_VON_MANGOLDT_LINE THEN
  EXISTS_TAC `&6 * abs B + &3` THEN X_GEN_TAC `b:real` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ZETA_ZERO_COUNT_WINDOW;
               REAL_ARITH `&2 <= b ==> &0 <= b /\ b <= b + &1`] THEN
  MP_TAC(SPECL [`B:real`; `&0`; `0`; `&1`; `b:real`; `b + &1`] RVM_ABSORB) THEN
  MP_TAC(SPECL [`B:real`; `&0`; `0`; `&1`; `b:real`; `b:real`] RVM_ABSORB) THEN
  MP_TAC(SPECL [`&1`; `b:real`; `b + &1`] RVM_MAIN_TERM_STEP) THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPEC `b + &1` th) THEN MP_TAC(SPEC `b:real` th)) THEN
  ASM_SIMP_TAC[REAL_MUL_LID; LOG_1; REAL_ARITH `&2 <= b ==> &2 <= b + &1`] THEN
  REWRITE_TAC[real_div; REAL_INV_MUL] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The function x log x - x, whose derivative is log x, lies above its       *)
(* tangents: (y - x) log x <= (y log y - y) - (x log x - x) for x, y > 0.    *)
(* This is y (log x - log y) <= x - y, that is, log u <= u - 1 at u = x / y  *)
(* (LOG_LE_STRONG). With x and y exchanged it is the bound from above,       *)
(* (y log y - y) - (x log x - x) <= (y - x) log y.                           *)
(* ------------------------------------------------------------------------- *)

let ZETA_ZERO_MAIN_TERM_STEP = prove
 (`!x y. &0 < x /\ &0 < y
         ==> (y - x) * log x <= (y * log y - y) - (x * log x - x)`,
  REPEAT STRIP_TAC THEN MP_TAC(SPEC `x / y - &1` LOG_LE_STRONG) THEN
  ASM_SIMP_TAC[REAL_ARITH `&1 + (a - &1) = a`; REAL_LT_DIV; LOG_DIV;
               REAL_ARITH `a - b <= c / d - &1 <=> a - b + &1 <= c / d`;
               REAL_LE_RDIV_EQ] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The logarithms of the gap. Let b >= 64 and 0 <= c <= b. Then log b > 0,   *)
(* as b > 1; 2 log(2 pi) <= log b, as (2 pi)^2 <= 8^2 = 64 <= b (LOG_POW,    *)
(* LOG_MONO_LE_IMP); and 0 <= log(b + c) <= 2 log b, as 1 <= b + c <= b^2    *)
(* (VK_LOG_LE of Extras/von_koch_contour.ml).                                *)
(* ------------------------------------------------------------------------- *)

let ZETA_ZERO_GAP_LOG_BOUNDS = prove
 (`!b c. &64 <= b /\ &0 <= c /\ c <= b
         ==> &0 < log b /\ &2 * log(&2 * pi) <= log b /\
             &0 <= log(b + c) /\ log(b + c) <= &2 * log b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &2 * pi /\ &2 * pi <= &8` STRIP_ASSUME_TAC THENL
   [MP_TAC PI_APPROX_32 THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC LOG_POS_LT THEN ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[GSYM LOG_POW] THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN
    ASM_SIMP_TAC[REAL_POW_LT] THEN
    MP_TAC(SPECL [`2`; `&2 * pi`; `&8`] REAL_POW_LE2) THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC VK_LOG_LE THEN
    MP_TAC(SPECL [`b - &2`; `b:real`] REAL_LE_MUL) THEN
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* A zero in every interval (T, T + C] with T >= C. Let B and F be as above, *)
(* C = 48 |B| + 64 and T >= C. By ZETA_ZERO_MAIN_TERM_STEP at x = T / 2 pi   *)
(* and y = (T + C) / 2 pi,                                                   *)
(*   F(T + C) - F(T) >= (C / 2 pi) log(T / 2 pi) >= (C / 8) (log T) / 2,     *)
(* because 2 pi <= 8 and 2 log(2 pi) <= log T. Also log(T + C) <= 2 log T.   *)
(* Both bounds are in ZETA_ZERO_GAP_LOG_BOUNDS, at b = T and c = C. So       *)
(*   N(T + C) - N(T) >= (C / 16 - 3 |B|) log T = 4 log T > 0,                *)
(* and N(T + C) - N(T) is the sum of the orders over the ordinates in        *)
(* (T, T + C] (ZETA_ZERO_COUNT_WINDOW), which would be 0 if there were none. *)
(* ------------------------------------------------------------------------- *)

let ZETA_ZERO_GAP_BOUNDED = prove
 (`?C. !T. C <= T
           ==> ?t. T < t /\ t <= T + C /\
                   riemann_zeta(Cx(&1 / &2) + ii * Cx t) = Cx(&0)`,
  X_CHOOSE_TAC `B:real` RIEMANN_VON_MANGOLDT_LINE THEN
  EXISTS_TAC `&48 * abs B + &64` THEN X_GEN_TAC `b:real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\t. &(minimal k. ~(higher_complex_derivative k riemann_zeta
                          (Cx(&1 / &2) + ii * Cx t) = Cx(&0)))`;
    `b:real`; `b + &48 * abs B + &64`] ZETA_ZERO_COUNT_WINDOW) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC
   `{t | b < t /\ t <= b + &48 * abs B + &64 /\
         riemann_zeta(Cx(&1 / &2) + ii * Cx t) = Cx(&0)} = {}`
  THENL
   [ALL_TAC;
    DISCH_THEN(K ALL_TAC) THEN POP_ASSUM MP_TAC THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM]] THEN
  ASM_REWRITE_TAC[SUM_CLAUSES] THEN
  MATCH_MP_TAC(TAUT `~p ==> p ==> q`) THEN
  MATCH_MP_TAC(REAL_ARITH `a < b ==> ~(&0 = b - a)`) THEN
  SUBGOAL_THEN `&0 < pi /\ pi <= &4` STRIP_ASSUME_TAC THENL
   [MP_TAC PI_APPROX_32 THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `c = &48 * abs B + &64` THEN
  MP_TAC(SPECL [`b:real`; `c:real`] ZETA_ZERO_GAP_LOG_BOUNDS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  ABBREV_TAC `p = &2 * pi` THEN
  SUBGOAL_THEN
   `&0 < p /\ p <= &8 /\ &0 <= c /\ &0 < b /\ &0 < b + c /\ &2 <= b /\
    &2 <= b + c`
  STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`b / p`; `(b + c) / p`] ZETA_ZERO_MAIN_TERM_STEP) THEN
  MP_TAC(SPECL [`c / &8`; `c / p`; `log b / &2`; `log b - log p`]
    REAL_LE_MUL2) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
      ASM_REWRITE_TAC[];
      ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`B:real`; `log(b + c)`; `&2 * log b`] REAL_LE_LMUL_ABS) THEN
  MP_TAC(SPECL [`B:real`; `log b`; `log b`] REAL_LE_LMUL_ABS) THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPEC `b + c` th) THEN MP_TAC(SPEC `b:real` th)) THEN
  ASM_SIMP_TAC[LOG_DIV; REAL_LT_DIV; REAL_LE_REFL; REAL_LT_IMP_LE] THEN
  EXPAND_TAC "c" THEN REWRITE_TAC[real_div] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A weaker form of the formula, which is enough for the three theorems that *)
(* follow: 2 pi N(T) = T log T + O(T) for T >= 2. For                        *)
(* 2 pi F(T) = T log T - (log(2 pi) + 1) T, and 0 <= log T <= T.             *)
(* ------------------------------------------------------------------------- *)

let ZETA_ZERO_COUNT_LINEAR = prove
 (`?C. !T. &2 <= T
           ==> abs(&2 * pi *
                   sum {t | &0 < t /\ t <= T /\
                            riemann_zeta(Cx(&1 / &2) + ii * Cx t) = Cx(&0)}
                       (\t. &(minimal k. ~(higher_complex_derivative k
                                             riemann_zeta
                                             (Cx(&1 / &2) + ii * Cx t) =
                                           Cx(&0)))) -
                   T * log T)
               <= C * T`,
  X_CHOOSE_TAC `B:real` RIEMANN_VON_MANGOLDT_LINE THEN
  EXISTS_TAC `&2 * pi * abs B + abs(log(&2 * pi) + &1)` THEN
  X_GEN_TAC `b:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `b:real`) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < pi /\ &0 < b /\ &0 <= log b /\ log b <= b`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[PI_POS] THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LT_IMP_LE THEN MATCH_MP_TAC LOG_LT_X THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LOG_DIV; REAL_LT_MUL; REAL_OF_NUM_LT; ARITH] THEN
  SUBGOAL_THEN
   `!n l. n - (b / (&2 * pi) * l - b / (&2 * pi)) =
          (&2 * pi * n - (b * l - b)) / (&2 * pi)`
   (fun th -> REWRITE_TAC[th]) THENL
   [UNDISCH_TAC `&0 < pi` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ABS_MUL; REAL_ABS_NUM; REAL_ABS_PI;
               REAL_LE_LDIV_EQ; REAL_LT_MUL; REAL_OF_NUM_LT; ARITH] THEN
  MP_TAC(SPECL [`B * &2 * pi`; `log b`; `b:real`] REAL_LE_LMUL_ABS) THEN
  ASM_REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM; REAL_ABS_PI] THEN
  SUBGOAL_THEN
   `abs((log(&2 * pi) + &1) * b) = abs(log(&2 * pi) + &1) * b`
  MP_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN AP_TERM_TAC THEN ASM_REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The counting function takes its values at the ordinates. If the sum of f  *)
(* over the ordinates in (0,b] is not 0, there is an ordinate in (0,b]; the  *)
(* largest of them, g, exists because they are finitely many (SUP_FINITE),   *)
(* and the ordinates in (0,g] are those in (0,b].                            *)
(* ------------------------------------------------------------------------- *)

let ZETA_ZERO_COUNT_ATTAINED = prove
 (`!f b. ~(sum {t | &0 < t /\ t <= b /\
                    riemann_zeta(Cx(&1 / &2) + ii * Cx t) = Cx(&0)} f = &0)
         ==> ?g. &0 < g /\ g <= b /\
                 riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0) /\
                 sum {t | &0 < t /\ t <= g /\
                          riemann_zeta(Cx(&1 / &2) + ii * Cx t) = Cx(&0)} f =
                 sum {t | &0 < t /\ t <= b /\
                          riemann_zeta(Cx(&1 / &2) + ii * Cx t) = Cx(&0)} f`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `s = {t | &0 < t /\ t <= b /\
             riemann_zeta(Cx(&1 / &2) + ii * Cx t) = Cx(&0)}` THEN
  ASM_CASES_TAC `s:real->bool = {}` THEN ASM_REWRITE_TAC[SUM_CLAUSES] THEN
  DISCH_THEN(K ALL_TAC) THEN MP_TAC(ISPEC `s:real->bool` SUP_FINITE) THEN
  ABBREV_TAC `g = sup s` THEN EXPAND_TAC "s" THEN
  REWRITE_TAC[ZETA_ZERO_ORDINATES_FINITE; IN_ELIM_THM] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  EXISTS_TAC `g:real` THEN ASM_REWRITE_TAC[] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN EXPAND_TAC "s" THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `t:real` THEN
  EQ_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* For every n >= 1 there is exactly one n-th positive ordinate, counted     *)
(* with multiplicity: one g with N(g) >= n and N(u) < n for all u < g. Let A *)
(* be a constant of ZETA_ZERO_COUNT_LINEAR. At b = exp(|A| + 2 pi) + n + 2   *)
(* we have log b >= |A| + 2 pi, so that 2 pi N(b) >= b log b - |A| b >=      *)
(* 2 pi b and N(b) >= b >= n. By the last lemma N(g0) = N(b) at an ordinate  *)
(* g0 <= b; so the set of the ordinates t <= b with N(t) >= n is not empty,  *)
(* and it is finite. Let g be its least element (INF_FINITE). Then           *)
(* N(g) >= n. If N(u) >= n for some u < g, then N(g1) = N(u) >= n at an      *)
(* ordinate g1 <= u < g, again by the last lemma, and g would not be the     *)
(* least. If two numbers g1 < g2 both had the property, N(g1) < n by the     *)
(* property of g2: so g is the only one.                                     *)
(* ------------------------------------------------------------------------- *)

let ZETA_ZERO_ORDINATE_EXISTS = prove
 (`!n. 1 <= n
       ==> ?!g. &n <= sum {t | &0 < t /\ t <= g /\
                               riemann_zeta(Cx(&1 / &2) + ii * Cx t) =
                               Cx(&0)}
                          (\t. &(minimal k. ~(higher_complex_derivative k
                                                riemann_zeta
                                                (Cx(&1 / &2) + ii * Cx t) =
                                              Cx(&0)))) /\
                (!u. u < g
                     ==> sum {t | &0 < t /\ t <= u /\
                                  riemann_zeta(Cx(&1 / &2) + ii * Cx t) =
                                  Cx(&0)}
                             (\t. &(minimal k. ~(higher_complex_derivative k
                                                   riemann_zeta
                                                   (Cx(&1 / &2) + ii * Cx t) =
                                                 Cx(&0))))
                         < &n)`,
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MAP_EVERY X_GEN_TAC [`g1:real`; `g2:real`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g1:real`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g2:real`) THEN ASM_REAL_ARITH_TAC] THEN
  MP_TAC(ISPEC
   `\t. &(minimal k. ~(higher_complex_derivative k riemann_zeta
                         (Cx(&1 / &2) + ii * Cx t) = Cx(&0)))`
   ZETA_ZERO_COUNT_ATTAINED) THEN
  DISCH_THEN(LABEL_TAC "att") THEN
  SUBGOAL_THEN
   `?b. &n <= sum {t | &0 < t /\ t <= b /\
                       riemann_zeta(Cx(&1 / &2) + ii * Cx t) = Cx(&0)}
                  (\t. &(minimal k. ~(higher_complex_derivative k
                                        riemann_zeta
                                        (Cx(&1 / &2) + ii * Cx t) =
                                      Cx(&0))))`
  (X_CHOOSE_TAC `b:real`) THENL
   [X_CHOOSE_TAC `A:real` ZETA_ZERO_COUNT_LINEAR THEN
    ABBREV_TAC `b = exp(abs A + &2 * pi) + &n + &2` THEN
    EXISTS_TAC `b:real` THEN
    SUBGOAL_THEN `&2 <= b /\ &n <= b /\ abs A + &2 * pi <= log b`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "b" THEN
      SMT_TAC[REAL_EXP_POS_LT; REAL_POS; LOG_EXP; LOG_MONO_LE_IMP];
      ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `x <= b /\ b <= s ==> x <= s`) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LCANCEL_IMP THEN
    EXISTS_TAC `pi` THEN REWRITE_TAC[PI_POS] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `b:real`) THEN
    MP_TAC(SPECL [`b:real`; `abs A + &2 * pi`; `log b`] REAL_LE_LMUL) THEN
    MP_TAC(SPECL [`A:real`; `b:real`; `b:real`] REAL_LE_LMUL_ABS) THEN
    ASM_SIMP_TAC[REAL_LE_REFL; REAL_ARITH `&2 <= b ==> &0 <= b`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= &n` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
  USE_THEN "att" (MP_TAC o SPEC `b:real`) THEN ANTS_TAC THENL
   [ASM_REAL_ARITH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `g0:real` STRIP_ASSUME_TAC)] THEN
  ABBREV_TAC
   `s = {t | &0 < t /\ t <= b /\
             riemann_zeta(Cx(&1 / &2) + ii * Cx t) = Cx(&0) /\
             &n <= sum {u | &0 < u /\ u <= t /\
                            riemann_zeta(Cx(&1 / &2) + ii * Cx u) = Cx(&0)}
                       (\t. &(minimal k. ~(higher_complex_derivative k
                                             riemann_zeta
                                             (Cx(&1 / &2) + ii * Cx t) =
                                           Cx(&0))))}` THEN
  MP_TAC(ISPEC `s:real->bool` INF_FINITE) THEN
  ABBREV_TAC `g = inf s` THEN EXPAND_TAC "s" THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `{t | &0 < t /\ t <= b /\
             riemann_zeta(Cx(&1 / &2) + ii * Cx t) = Cx(&0)}` THEN
      REWRITE_TAC[ZETA_ZERO_ORDINATES_FINITE; SUBSET; IN_ELIM_THM] THEN
      SIMP_TAC[];
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
      EXISTS_TAC `g0:real` THEN ASM_REWRITE_TAC[]];
    STRIP_TAC] THEN
  EXISTS_TAC `g:real` THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `u:real` THEN
  DISCH_TAC THEN ONCE_REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
  USE_THEN "att" (MP_TAC o SPEC `u:real`) THEN ANTS_TAC THENL
   [ASM_REAL_ARITH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `g1:real` STRIP_ASSUME_TAC)] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g1:real`) THEN ASM_REWRITE_TAC[] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The inversion. Let b > 0 and e > 0, and let C be a real number. For all   *)
(* large g, every x with |b x - g log g| <= C g satisfies                    *)
(* |g log x / (b x) - 1| <= e. Put l = log g and w = b x / g: then           *)
(* |w - l| <= |C|, x = g w / b, and                                          *)
(*   g log x / (b x) - 1 = (log x - w) / w = (l - w + log w - log b) / w.    *)
(* Let K = |log(2 / e)| + |log b| + |C| and l >= 1 + |C| + 2 K / e. Then     *)
(* w >= 1 and K <= (e / 2) w; and                                            *)
(* 0 <= log w <= (e / 2) w + |log(2 / e)| - 1, by log u <= u - 1 at          *)
(* u = (e / 2) w (LOG_LE_STRONG). Hence                                      *)
(*   -K <= l - w + log w - log b <= (e / 2) w + K - 1,                       *)
(* and both bounds are at most e w in absolute value. So the statement holds *)
(* for g >= exp(1 + |C| + 2 K / e).                                          *)
(* ------------------------------------------------------------------------- *)

let ZETA_ZERO_ORDINATE_INVERSION = prove
 (`!b C e. &0 < b /\ &0 < e
           ==> ?G. !g x. G <= g /\ abs(b * x - g * log g) <= C * g
                         ==> abs(g * log x / (b * x) - &1) <= e`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `K = abs(log(&2 / e)) + abs(log b) + abs C` THEN
  EXISTS_TAC `exp(&1 + abs C + &2 * K / e)` THEN
  MAP_EVERY X_GEN_TAC [`g:real`; `x:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < g /\ &1 + abs C + &2 * K / e <= log g` MP_TAC THENL
   [UNDISCH_TAC `exp(&1 + abs C + &2 * K / e) <= g` THEN
    SMT_TAC[REAL_EXP_POS_LT; LOG_EXP; LOG_MONO_LE_IMP];
    ALL_TAC] THEN
  ABBREV_TAC `l = log g` THEN STRIP_TAC THEN
  ABBREV_TAC `w = b * x / g` THEN
  SUBGOAL_THEN `b * x = g * w` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN UNDISCH_TAC `&0 < g` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(w - l) <= abs C` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LCANCEL_IMP THEN EXISTS_TAC `g:real` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`C:real`; `g:real`; `g:real`] REAL_LE_LMUL_ABS) THEN
    UNDISCH_TAC `abs(b * x - g * l) <= C * g` THEN
    ASM_REWRITE_TAC[GSYM REAL_SUB_LDISTRIB; REAL_ABS_MUL] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= K / e` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= w /\ &0 < w /\ K <= w / &2 * e` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= log w /\ log w <= w / &2 * e + abs(log(&2 / e)) - &1`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC LOG_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(SPEC `w / (&2 / e) - &1` LOG_LE_STRONG) THEN
    REWRITE_TAC[REAL_ARITH `&1 + (a - &1) = a`] THEN
    ASM_SIMP_TAC[LOG_DIV; REAL_LT_DIV; REAL_OF_NUM_LT; ARITH] THEN
    SUBGOAL_THEN `w / (&2 / e) = w / &2 * e` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < e` THEN CONV_TAC REAL_FIELD; REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `log x = l + log w - log b` ASSUME_TAC THENL
   [SUBGOAL_THEN `x = g * w / b` SUBST1_TAC THENL
     [UNDISCH_TAC `b * x = g * w` THEN UNDISCH_TAC `&0 < b` THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    ASM_SIMP_TAC[LOG_MUL; LOG_DIV; REAL_LT_DIV] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!y. g * y / (g * w) - &1 = (y - w) / w`
   (fun th -> REWRITE_TAC[th]) THENL
   [UNDISCH_TAC `&0 < g` THEN UNDISCH_TAC `&0 < w` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ABS_DIV; REAL_LE_LDIV_EQ;
               REAL_ARITH `&0 < w ==> abs w = w`] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The n-th jump of a counting function. Let N be a real function that does  *)
(* not decrease, with |b N(t) - t log t| <= A t for t >= 2, where b > 0. For *)
(* every e > 0 and all large n, every g with N(g) >= n and N(u) < n for all  *)
(* u < g satisfies |g log n / (b n) - 1| <= e. Let G be a bound of the       *)
(* inversion for C = |A| + 1, and M a natural number above N(max(G,3)). If   *)
(* n >= M and N(g) >= n, then g > max(G,3), because N does not decrease. Now *)
(* b n <= b N(g) <= g log g + |A| g, and                                     *)
(*   b n >= b N(g - 1) >= (g - 1) log(g - 1) - |A| g >= g log g - g - |A| g, *)
(* the last step by ZETA_ZERO_MAIN_TERM_STEP at the points g and g - 1 and   *)
(* by log g <= g - 1. So |b n - g log g| <= (|A| + 1) g, and the inversion   *)
(* applies with x = n.                                                       *)
(* ------------------------------------------------------------------------- *)

let ZETA_ZERO_ORDINATE_GENERAL = prove
 (`!N b A. &0 < b /\ (!u v. u <= v ==> N u <= N v) /\
           (!t. &2 <= t ==> abs(b * N t - t * log t) <= A * t)
           ==> !e. &0 < e
                   ==> ?M. !n g. M <= n /\ &n <= N g /\
                                 (!u. u < g ==> N u < &n)
                                 ==> abs(g * log(&n) / (b * &n) - &1) <= e`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "mono") (LABEL_TAC "form"))) THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`b:real`; `abs A + &1`; `e:real`]
    ZETA_ZERO_ORDINATE_INVERSION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `G:real` (LABEL_TAC "inv")) THEN
  MP_TAC(SPEC `(N:real->real) (max G (&3))` REAL_ARCH_LT) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `M:num` THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `g:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `max G (&3) < g` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
    REMOVE_THEN "mono" (MP_TAC o SPECL [`g:real`; `max G (&3)`]) THEN
    SUBGOAL_THEN `&M <= &n` MP_TAC THENL
     [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REMOVE_THEN "inv" MATCH_MP_TAC THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `&2 <= g /\ &2 <= g - &1 /\ &0 < g /\ &0 < g - &1 /\ &0 <= g /\
    &0 <= g - &1 /\ g - &1 <= g`
  STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REMOVE_THEN "form" (fun th ->
    MP_TAC(SPEC `g - &1` th) THEN MP_TAC(SPEC `g:real` th)) THEN
  MP_TAC(SPECL [`g:real`; `g - &1`] ZETA_ZERO_MAIN_TERM_STEP) THEN
  MP_TAC(SPEC `g - &1` LOG_LE) THEN
  MP_TAC(SPECL [`A:real`; `g:real`; `g:real`] REAL_LE_LMUL_ABS) THEN
  MP_TAC(SPECL [`A:real`; `g - &1`; `g:real`] REAL_LE_LMUL_ABS) THEN
  MP_TAC(SPECL [`b:real`; `&n`; `(N:real->real) g`] REAL_LE_LMUL) THEN
  MP_TAC(SPECL [`b:real`; `(N:real->real) (g - &1)`; `&n`] REAL_LE_LMUL) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g - &1`) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_REFL; REAL_ARITH `g - &1 < g`;
               REAL_ARITH `&1 + (g - &1) = g`] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The n-th ordinate of zeta is (2 pi n / log n) (1 + o(1)): the last lemma  *)
(* for the counting function N(T) of the ordinates with b = 2 pi, by         *)
(* ZETA_ZERO_COUNT_LINEAR and ZETA_ZERO_COUNT_MONO.                          *)
(* ------------------------------------------------------------------------- *)

let ZETA_ZERO_ORDINATE_ASYMPTOTIC = prove
 (`!e. &0 < e
       ==> ?N. !n g.
                 N <= n /\
                 &n <= sum {t | &0 < t /\ t <= g /\
                                riemann_zeta(Cx(&1 / &2) + ii * Cx t) =
                                Cx(&0)}
                           (\t. &(minimal k. ~(higher_complex_derivative k
                                                 riemann_zeta
                                                 (Cx(&1 / &2) + ii * Cx t) =
                                               Cx(&0)))) /\
                 (!u. u < g
                      ==> sum {t | &0 < t /\ t <= u /\
                                   riemann_zeta(Cx(&1 / &2) + ii * Cx t) =
                                   Cx(&0)}
                              (\t. &(minimal k.
                                       ~(higher_complex_derivative k
                                           riemann_zeta
                                           (Cx(&1 / &2) + ii * Cx t) =
                                         Cx(&0))))
                          < &n)
                 ==> abs(g * log(&n) / (&2 * pi * &n) - &1) <= e`,
  X_CHOOSE_TAC `A:real` ZETA_ZERO_COUNT_LINEAR THEN
  MP_TAC(ISPECL
   [`\b. sum {t | &0 < t /\ t <= b /\
                  riemann_zeta(Cx(&1 / &2) + ii * Cx t) = Cx(&0)}
             (\t. &(minimal k. ~(higher_complex_derivative k riemann_zeta
                                   (Cx(&1 / &2) + ii * Cx t) = Cx(&0))))`;
    `&2 * pi`; `A:real`] ZETA_ZERO_ORDINATE_GENERAL) THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC PI_POS THEN REAL_ARITH_TAC;
    REPEAT STRIP_TAC THEN MATCH_MP_TAC ZETA_ZERO_COUNT_MONO THEN
    ASM_REWRITE_TAC[REAL_POS]]);;

(* ------------------------------------------------------------------------- *)
(* N(T) / (T log T) tends to 1 / (2 pi). With a constant A of                *)
(* ZETA_ZERO_COUNT_LINEAR, the difference N(T) / (T log T) - 1 / (2 pi) is   *)
(* (2 pi N(T) - T log T) / (2 pi T log T), at most |A| / (2 pi log T) in     *)
(* absolute value. This is less than e for T >= exp(|A| / e) + 2, as then    *)
(* log T >= |A| / e and 2 pi > 1.                                            *)
(* ------------------------------------------------------------------------- *)

let ZETA_ZERO_COUNT_LIMIT = prove
 (`((\T. sum {t | &0 < t /\ t <= T /\
                  riemann_zeta(Cx(&1 / &2) + ii * Cx t) = Cx(&0)}
             (\t. &(minimal k. ~(higher_complex_derivative k riemann_zeta
                                   (Cx(&1 / &2) + ii * Cx t) = Cx(&0)))) /
         (T * log T)) ---> inv(&2 * pi)) at_posinfinity`,
  X_CHOOSE_TAC `A:real` ZETA_ZERO_COUNT_LINEAR THEN
  REWRITE_TAC[REALLIM_AT_POSINFINITY] THEN X_GEN_TAC `e:real` THEN
  DISCH_TAC THEN EXISTS_TAC `exp(abs A / e) + &2` THEN
  X_GEN_TAC `b:real` THEN REWRITE_TAC[real_ge] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&1 < pi /\ &2 <= b /\ &0 < b /\ abs A / e <= log b`
  STRIP_ASSUME_TAC THENL
   [MP_TAC PI_APPROX_32 THEN
    MP_TAC(SPEC `abs A / e` REAL_EXP_POS_LT) THEN
    MP_TAC(SPECL [`exp(abs A / e)`; `b:real`] LOG_MONO_LE_IMP) THEN
    REWRITE_TAC[LOG_EXP] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < log b` ASSUME_TAC THENL
   [MATCH_MP_TAC LOG_POS_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < e * b * log b /\ abs A <= log b * e`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MUL; GSYM REAL_LE_LDIV_EQ]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `b:real`) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!n. n / (b * log b) - inv(&2 * pi) =
        (&2 * pi * n - b * log b) / (&2 * pi * b * log b)`
   (fun th -> REWRITE_TAC[th]) THENL
   [MAP_EVERY UNDISCH_TAC [`&1 < pi`; `&0 < b`; `&0 < log b`] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &2 * pi * b * log b` ASSUME_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ABS_DIV; REAL_LT_LDIV_EQ;
               REAL_ARITH `&0 < x ==> abs x = x`] THEN
  MP_TAC(SPECL [`A:real`; `b:real`; `b:real`] REAL_LE_LMUL_ABS) THEN
  MP_TAC(SPECL [`abs A`; `log b * e`; `b:real`] REAL_LE_RMUL) THEN
  MP_TAC(SPECL [`&1`; `pi`; `e * b * log b`] REAL_LT_RMUL) THEN
  ASM_SIMP_TAC[REAL_LE_REFL; REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC);;

prioritize_real();;
prioritize_num();;
