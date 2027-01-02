(* ========================================================================= *)
(* Landau's formula: for a real number x > 1 the sum of x^rho over the zeros *)
(* rho of the Riemann zeta function with 0 < Im rho <= T, counted with their *)
(* orders, is -(T / 2 pi) Lambda(x) + O(log T), where Lambda(x) is the von   *)
(* Mangoldt function at x if x is a natural number, and 0 otherwise.         *)
(*                                                                           *)
(*   LANDAU_FORMULA                                                          *)
(*     |- !x. &1 < x                                                         *)
(*            ==> ?C. !T. &2 <= T                                            *)
(*                        ==> norm(vsum {t | &0 < t /\ t <= T /\             *)
(*                                           riemann_zeta                    *)
(*                                            (Cx(&1 / &2) + ii * Cx t) =    *)
(*                                           Cx(&0)}                         *)
(*                                      (\t. Cx(&(minimal k.                 *)
(*                                               ~(higher_complex_derivative *)
(*                                                   k riemann_zeta          *)
(*                                                   (Cx(&1 / &2) +          *)
(*                                                    ii * Cx t) =           *)
(*                                                 Cx(&0)))) *               *)
(*                                           Cx x cpow                       *)
(*                                           (Cx(&1 / &2) + ii * Cx t)) +    *)
(*                                 Cx(T / (&2 * pi) *                        *)
(*                                    sum {n | &n = x} mangoldt))            *)
(*                            <= C * log T                                   *)
(*   LANDAU_FORMULA_ORDINATES                                                *)
(*     |- !x. &1 < x                                                         *)
(*            ==> ?C. !T. &2 <= T                                            *)
(*                        ==> norm(vsum {t | &0 < t /\ t <= T /\             *)
(*                                           riemann_zeta                    *)
(*                                            (Cx(&1 / &2) + ii * Cx t) =    *)
(*                                           Cx(&0)}                         *)
(*                                      (\t. Cx(&(minimal k.                 *)
(*                                               ~(higher_complex_derivative *)
(*                                                   k riemann_zeta          *)
(*                                                   (Cx(&1 / &2) +          *)
(*                                                    ii * Cx t) =           *)
(*                                                 Cx(&0)))) *               *)
(*                                           cexp(ii * Cx(t * log x))) +     *)
(*                                 Cx(T / (&2 * pi) *                        *)
(*                                    sum {n | &n = x} mangoldt / sqrt x))   *)
(*                            <= C * log T                                   *)
(*   LANDAU_FORMULA_COS                                                      *)
(*     |- !x. &1 < x                                                         *)
(*            ==> ?C. !T. &2 <= T                                            *)
(*                        ==> abs(sum {t | &0 < t /\ t <= T /\               *)
(*                                         riemann_zeta                      *)
(*                                          (Cx(&1 / &2) + ii * Cx t) =      *)
(*                                         Cx(&0)}                           *)
(*                                    (\t. &(minimal k.                      *)
(*                                             ~(higher_complex_derivative   *)
(*                                                 k riemann_zeta            *)
(*                                                 (Cx(&1 / &2) +            *)
(*                                                  ii * Cx t) =             *)
(*                                               Cx(&0))) *                  *)
(*                                         cos(t * log x)) +                 *)
(*                                T / (&2 * pi) *                            *)
(*                                sum {n | &n = x} mangoldt / sqrt x)        *)
(*                            <= C * log T                                   *)
(*                                                                           *)
(* In the usual notation. Call a real number g an ordinate if                *)
(* zeta(1/2 + i g) = 0, and let m(g) be the order of that zero, the least k  *)
(* such that the k-th derivative of zeta at 1/2 + i g is not 0. Let x > 1 be *)
(* a real number, and let Lambda(x) be log p if x is a power p^k, k >= 1, of *)
(* a prime p, and 0 otherwise (also for an x that is no natural number).     *)
(* There is a constant C, which depends on x, such that for every T >= 2     *)
(*   |sum of m(g) x^(1/2 + i g) + (T / 2 pi) Lambda(x)| <= C log T,          *)
(*   |sum of m(g) x^(i g) + (T / 2 pi) Lambda(x) / sqrt x| <= C log T,       *)
(*   |sum of m(g) cos(g log x) + (T / 2 pi) Lambda(x) / sqrt x| <= C log T,  *)
(* the sums over the ordinates g with 0 < g <= T. So the sum of x^(i g) over *)
(* the ordinates up to T is -(T / 2 pi) log p / sqrt x + O(log T) if x is a  *)
(* power of the prime p, which is of the size of T, and it is O(log T) for   *)
(* every other x.                                                            *)
(*                                                                           *)
(* This is the formula of E. Landau ("Ueber die Nullstellen der              *)
(* Zetafunktion", Mathematische Annalen 71 (1912), 548-564). Landau's        *)
(* formula needs no hypothesis: in the books the sum is over all the zeros   *)
(* rho of the critical strip with 0 < Im rho <= T. The statements here are   *)
(* for the zeros on the critical line, which by the Riemann hypothesis are   *)
(* all the zeros of the strip (RVM_ZERO_STRIP and RVM_ZETA_LINE_SUM of       *)
(* Extras/zero_counting.ml pass from the one set to the other). The Riemann  *)
(* hypothesis is a theorem of this repository (RH_MAIN_RIEMANN_HYPOTHESIS,   *)
(* RH/riemann_hypothesis.ml), so the statements have no hypothesis; the      *)
(* proof uses it, in the form VK_XI_ZERO_HALF of Extras/von_koch_zeta.ml: a  *)
(* zero of Z(s) = (s - 1) zeta(s) in the half-plane Re s > 0 has the real    *)
(* part 1/2. The constant C is only said to exist, and it depends on x; a    *)
(* form of the formula that is uniform in x (S. M. Gonek, 1993) is not       *)
(* proved here. In the statements:                                           *)
(*                                                                           *)
(* - riemann_zeta is the zeta function of HOL Light (Multivariate/zeta.ml);  *)
(*   Cx embeds the real numbers in the complex numbers, ii is the imaginary  *)
(*   unit, and w cpow z is the power w^z of HOL Light, exp(z log w) for w    *)
(*   other than 0 (Multivariate/transcendentals.ml).                         *)
(* - minimal k. P k is the least natural number k with P k, and              *)
(*   higher_complex_derivative k f z is the k-th derivative of f at z: the   *)
(*   factor at t is the order m(t), as in RIEMANN_VON_MANGOLDT_LINE of       *)
(*   Extras/zero_counting.ml.                                                *)
(* - The set of the ordinates in (0,T] is finite (ZETA_ZERO_ORDINATES_FINITE *)
(*   of Extras/zero_ordinates.ml), so that vsum and sum are finite sums of   *)
(*   complex and of real numbers.                                            *)
(* - mangoldt is the von Mangoldt function (Examples/mangoldt.ml of HOL      *)
(*   Light), and sum {n | &n = x} mangoldt is Lambda(x): the set of the      *)
(*   natural numbers n equal to x is {n} if x is the natural number n, and   *)
(*   empty otherwise.                                                        *)
(* - The second statement is the first divided by sqrt x, as                 *)
(*   x^(1/2 + i t) = sqrt x exp(i t log x), and the third is the real part   *)
(*   of the second.                                                          *)
(*                                                                           *)
(* Notation for the proof. Z(s) = (s - 1) zeta(s) is the entire function     *)
(* rh_zeta_continuation (RH/rh_rational.ml); A(s) = rvm_gamma_log s is the   *)
(* logarithm of the factor (s/2) pi^(-s/2) Gamma(s/2) of the functional      *)
(* equation (Extras/zero_counting.ml). linepath(p,q) is the segment from p   *)
(* to q, and rh_rectangle_path a b c d is the boundary of the rectangle      *)
(* [a,b] x [c,d], run through counterclockwise from its lower left corner.   *)
(* lf_ordinate_sum x a b is the sum of m(t) x^(1/2 + i t) over the ordinates *)
(* t in (a,b], a constant that serves the proofs.                            *)
(*                                                                           *)
(* The route. For 2 <= c < d such that Z has no zero on the segments from    *)
(* 9/20 + i c and from 9/20 + i d to the line Re s = 2, the residue theorem  *)
(* on the box [9/20,2] x [c,d] (LF_BOX_RESIDUES of Extras/landau_contour.ml, *)
(* with the kernel x^s) gives the sum of m(z) x^z over the zeros z of Z in   *)
(* the box, which is the sum over the ordinates in (c,d]                     *)
(* (CM_ZERO_SUM_ORDINATES of Extras/zero_pair_sums.ml):                      *)
(*   2 pi i lf_ordinate_sum x c d                                            *)
(*     = the integral of Z'/Z(s) x^s over the boundary of the box,           *)
(* the sum of four sides (LF_BOX_FORMULA):                                   *)
(* - The lower and the upper side are O(log d) (LF_HORIZONTAL of             *)
(*   Extras/landau_contour.ml).                                              *)
(* - The right side. On the line Re s = 2, Z'/Z(s) = 1/(s - 1) - D(s) with   *)
(*   the Dirichlet series D of Lambda (VK_XI_LD_DSERIES of                   *)
(*   Extras/von_koch_contour.ml). The integral of D(s) y^s from 2 + i c to   *)
(*   2 + i d is i (d - c) Lambda(y) + O(1) for every y > 0 (LF_RIGHT_SIDE of *)
(*   Extras/landau_contour.ml), and y^s / (s - 1) is at most y^2 / |Im s| in *)
(*   absolute value, so that its integral is at most y^2 |log(d / c)|        *)
(*   (LF_VERTICAL_LOG_BOUND of Extras/zeta_logderiv_reflection.ml). This is  *)
(*   LF_RIGHT_SIDE_ZETA; for y = x it gives the main term.                   *)
(* - The left side, on the line Re s = 9/20, is O(log d) (LF_LEFT_SIDE), and *)
(*   this is where the work is: the trivial bound is d log d. By the         *)
(*   functional equation in the form of the logarithmic derivative           *)
(*   (LF_LOGDERIV_REFLECT of Extras/zeta_logderiv_reflection.ml),            *)
(*     Z'/Z(s) = -Z'/Z(1 - s) - A'(1 - s) - A'(s)   for 0 < Re s < 1/2.      *)
(*   The first term times x^s is the function Z'/Z(w) x^(1 - w) at the       *)
(*   point w = 1 - s, and the reflection of the left side is the segment     *)
(*   from 11/20 - i d to 11/20 - i c (LF_PATH_INTEGRAL_REFLECT). Z'/Z is     *)
(*   holomorphic in the half-plane Re w > 1/2 by the Riemann hypothesis      *)
(*   (LF_LOGDERIV_HOLOMORPHIC), so Cauchy's theorem moves that segment to    *)
(*   the line Re w = 2 at the price of two horizontal segments, on which     *)
(*   |Z'/Z(w)| is O(log d) (LH_LD_BOUND of Extras/lindelof_hypothesis.ml)    *)
(*   and |x^(1 - w)| <= x^(9/20); and on the line Re w = 2 the factor        *)
(*   x^(1 - w) is x (1/x)^w (LF_CPOW_REFLECT), so that LF_RIGHT_SIDE_ZETA    *)
(*   for y = 1/x applies, without a main term, as no natural number equals   *)
(*   1/x. This is LF_LEFT_REFLECTED. The other two terms are the gamma       *)
(*   factor (LF_GAMMA_SIDE): at s = 9/20 + i t,                              *)
(*     A'(s) + A'(1 - s) = log(t / 2 pi) + O(1/t)                            *)
(*   (LF_GAMMA_FACTOR_DERIV of Extras/zeta_logderiv_reflection.ml, from a    *)
(*   bound for the digamma function), and the integral of log(t / 2 pi) x^s  *)
(*   is O(log d) by one partial integration: log(t / 2 pi) is the value on   *)
(*   the line of L(s) = clog(-i (s - 9/20)) - log(2 pi), which is            *)
(*   holomorphic in the upper half-plane with L'(s) = 1/(s - 9/20), and      *)
(*   L(s) x^s / log x has the derivative                                     *)
(*   L(s) x^s + x^s / ((s - 9/20) log x).                                    *)
(* Then the heights (LANDAU_FORMULA). A height c in [2,3] without a zero of  *)
(* Z on its segment is fixed, and for T >= 2 there is such a height d in     *)
(* [T + 2, T + 3] (VK_XI_LD_GOOD_HEIGHT of Extras/von_koch_zeta.ml). The sum *)
(* over the ordinates in (0,T] is the sum over (c,d], plus the sum over      *)
(* (0,c], less the sum over (T,d] (LF_ORDINATE_WINDOW). Each term of the     *)
(* sum has the absolute value m(t) sqrt x (LF_ORDINATE_SUM_BOUND); the       *)
(* ordinates up to 3 are a fixed finite set, and those in (T,d] are          *)
(* O(log T) with their orders (LF_ORDINATES_SHORT, from                      *)
(* ZETA_ZEROS_UNIT_INTERVAL of Extras/zero_ordinates.ml). The main term      *)
(* moves by at most Lambda(x), as |T - (d - c)| <= 1.                        *)
(*                                                                           *)
(* The Riemann hypothesis enters in the residue theorem and in the           *)
(* horizontal sides (the two lemmas of Extras/landau_contour.ml are for      *)
(* functions whose zeros lie on the line), in the functional equation for    *)
(* Z'/Z, in the reflected left side, where it moves the zeta factor to the   *)
(* right of the line Re s = 1, and in the passage from the zeros of Z to the *)
(* ordinates (CM_ZERO_SUM_ORDINATES of Extras/zero_pair_sums.ml).            *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   LF_LOG_ABSORB            1 <= 2 log t and 0 <= log u <= 3 log t for     *)
(*                            t >= 2 and 1 <= u <= t + 3                     *)
(*   LF_LOGDERIV_HOLOMORPHIC  Z'/Z times a kernel is holomorphic in the      *)
(*                            half-plane Re s > 1/2                          *)
(*   LF_CPOW_REFLECT          x^(1 - s) = x (1/x)^s                          *)
(*   LF_RIGHT_SIDE_ZETA       the integral of Z'/Z(s) y^s over a segment of  *)
(*                            the line Re s = 2                              *)
(*   LF_LEFT_REFLECTED        the integral of Z'/Z(s) x^(1 - s) from         *)
(*                            11/20 - i d to 11/20 - i c is O(log d)         *)
(*   LF_GAMMA_HOLOMORPHIC     A'(s) + A'(1 - s) times a kernel is            *)
(*                            holomorphic in the strip 0 < Re s < 1          *)
(*   LF_GAMMA_SIDE            the integral of (A'(s) + A'(1 - s)) x^s over   *)
(*                            the left side is O(log d)                      *)
(*   LF_LEFT_SIDE             the integral of Z'/Z(s) x^s over the left side *)
(*                            is O(log d)                                    *)
(*   lf_ordinate_sum          the sum of m(t) x^(1/2 + i t) over the         *)
(*                            ordinates in (a,b] (a definition)              *)
(*   LF_BOX_FORMULA           the formula between two heights without zeros  *)
(*   LF_ORDINATE_WINDOW       the sum over (a,b] as the difference of the    *)
(*                            sums over (0,b] and (0,a]                      *)
(*   LF_ORDINATE_SUM_BOUND    the sum over (a,b] is at most sqrt x times the *)
(*                            number of the ordinates in (a,b]               *)
(*   LF_ORDINATES_SHORT       the ordinates in a window of length at most 3  *)
(*                            above b are O(log b)                           *)
(*                                                                           *)
(* Needs: Extras/landau_contour.ml (LF_BOX_RESIDUES, LF_RIGHT_SIDE,          *)
(* LF_HORIZONTAL), Extras/zeta_logderiv_reflection.ml (LF_LOGDERIV_REFLECT,  *)
(* LF_GAMMA_FACTOR_DERIV, LF_PATH_INTEGRAL_REFLECT, LF_VERTICAL_LOG_BOUND,   *)
(* LF_CONVEX_PRIMITIVE_SEGMENT), Extras/zero_counting.ml (rvm_gamma_log,     *)
(* RVM_GAMMA_LOG_HOLOMORPHIC, RVM_ZETA_HYPOTHESES, RVM_PRIMITIVE_SEGMENT,    *)
(* RVM_ABSORB), Extras/zero_ordinates.ml (ZETA_ZERO_ORDINATES_FINITE,        *)
(* ZETA_ZERO_COUNT_WINDOW, ZETA_ZERO_COUNT_MONO, ZETA_ZEROS_UNIT_INTERVAL),  *)
(* Extras/zero_pair_sums.ml (CM_ZERO_SUM_ORDINATES, CM_LINE_POINT,           *)
(* CM_ORDINATES_FINITE),                                                     *)
(* Extras/lindelof_hypothesis.ml (LH_LD_BOUND), Extras/von_koch_contour.ml   *)
(* (VK_RECTANGLE_SIDES, VK_XI_LD_DSERIES), Extras/von_koch_zeta.ml           *)
(* (vk_order, VK_XI_ADMISSIBLE, VK_XI_ZERO_HALF, VK_XI_ORDER,                *)
(* VK_XI_LD_GOOD_HEIGHT, VK_LOG_12), RH/rh_primes_zeta.ml                    *)
(* (RH_PRIMES_ZETA_XI_HOLOMORPHIC, RH_PRIMES_ZETA_XI_ZERO) and               *)
(* RH/rh_rational.ml (rh_zeta_continuation). Of HOL Light:                   *)
(* Examples/mangoldt.ml (mangoldt), Sieve/dseries.ml (dseries),              *)
(* Sieve/perron.ml (SEGMENT_COMPONENTS), ANT/algmisc.ml (REAL_LE_LMUL_ABS),  *)
(* Multivariate/zeta.ml (riemann_zeta), Multivariate/cauchy.ml (the path     *)
(* integrals with HAS_PATH_INTEGRAL_BOUND_LINEPATH, HAS_PATH_INTEGRAL_EQ,    *)
(* HAS_PATH_INTEGRAL_SUB, HAS_PATH_INTEGRAL_NEG,                             *)
(* HAS_PATH_INTEGRAL_COMPLEX_DIV, HAS_PATH_INTEGRAL_REVERSE_LINEPATH,        *)
(* HAS_PATH_INTEGRAL_INTEGRAL and PATH_INTEGRAL_UNIQUE;                      *)
(* HOLOMORPHIC_COMPLEX_DERIVATIVE), Multivariate/canal.ml (COMPLEX_DIFF_TAC, *)
(* HOLOMORPHIC_ON_MUL, HOLOMORPHIC_ON_DIV, HOLOMORPHIC_ON_ADD,               *)
(* HOLOMORPHIC_ON_COMPOSE_GEN, the half-planes),                             *)
(* Multivariate/transcendentals.ml (cpow with NORM_CPOW_REAL and             *)
(* HOLOMORPHIC_ON_CPOW_RIGHT; CX_LOG, LOG_DIV, LOG_INV, LOG_SQRT, EXP_LOG,   *)
(* LOG_MONO_LE_IMP, LOG_POS, RE_CEXP, PI_APPROX_32),                         *)
(* Multivariate/complex_algebra.ml (COMPLEX_NORM_GE_RE_IM, RE_VSUM, IM_VSUM, *)
(* VSUM_COMPLEX_LMUL, VSUM_CX), Multivariate/vectors.ml (VSUM_NORM_LE,       *)
(* NORM_ARITH) and the core (SUM_LMUL, SUM_POS_LE).                          *)
(* Priority: complex.                                                        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/landau_contour.ml";;
type_invention_error := false;;
needs "Extras/zeta_logderiv_reflection.ml";;
type_invention_error := false;;
needs "Extras/zero_counting.ml";;
type_invention_error := false;;
needs "Extras/zero_ordinates.ml";;
type_invention_error := false;;
needs "Extras/zero_pair_sums.ml";;
type_invention_error := false;;
needs "Extras/lindelof_hypothesis.ml";;
type_invention_error := false;;
needs "Extras/von_koch_contour.ml";;
type_invention_error := false;;
needs "Extras/von_koch_zeta.ml";;
type_invention_error := false;;
needs "RH/rh_primes_zeta.ml";;
type_invention_error := false;;
needs "RH/rh_rational.ml";;
type_invention_error := false;;
needs "Examples/mangoldt.ml";;
type_invention_error := false;;
needs "Multivariate/cauchy.ml";;
type_invention_error := false;;
needs "Multivariate/zeta.ml";;
type_invention_error := false;;
needs "Sieve/dseries.ml";;
type_invention_error := false;;
needs "Sieve/perron.ml";;
type_invention_error := false;;
needs "ANT/algmisc.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Logarithms: for t >= 2 and 1 <= u <= t + 3, 1 <= 2 log t and              *)
(* 0 <= log u <= 3 log t (RVM_ABSORB of Extras/zero_counting.ml).            *)
(* ------------------------------------------------------------------------- *)

let LF_LOG_ABSORB = prove
 (`!t u. &2 <= t /\ &1 <= u /\ u <= t + &3
         ==> &1 <= &2 * log t /\ &0 <= log u /\ log u <= &3 * log t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`&1`; `&0`; `0`; `&1`; `t:real`; `u:real`] RVM_ABSORB) THEN
  MP_TAC(SPECL [`&0`; `&1`; `0`; `&1`; `t:real`; `u:real`] RVM_ABSORB) THEN
  MP_TAC(SPEC `u:real` LOG_POS) THEN
  ASM_REWRITE_TAC[LOG_1; REAL_LE_REFL; REAL_ABS_NUM] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Z'/Z times a kernel is holomorphic in the half-plane Re s > 1/2, where    *)
(* Z(s) = (s - 1) zeta(s) is the entire function rh_zeta_continuation: Z has *)
(* no zero there (VK_XI_ZERO_HALF of Extras/von_koch_zeta.ml, the Riemann    *)
(* hypothesis).                                                              *)
(* ------------------------------------------------------------------------- *)

let LF_LOGDERIV_HOLOMORPHIC = prove
 (`!k. k holomorphic_on {s | Re s > &1 / &2}
       ==> (\s. complex_derivative rh_zeta_continuation s /
                rh_zeta_continuation s * k s)
           holomorphic_on {s | Re s > &1 / &2}`,
  GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN ASM_REWRITE_TAC[ETA_AX] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN
  REWRITE_TAC[ETA_AX; IN_ELIM_THM; real_gt] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN EXISTS_TAC `(:complex)` THEN
    SIMP_TAC[SUBSET_UNIV; HOLOMORPHIC_COMPLEX_DERIVATIVE; OPEN_UNIV;
             RH_PRIMES_ZETA_XI_HOLOMORPHIC];
    MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN EXISTS_TAC `(:complex)` THEN
    REWRITE_TAC[SUBSET_UNIV; RH_PRIMES_ZETA_XI_HOLOMORPHIC];
    X_GEN_TAC `s:complex` THEN REPEAT DISCH_TAC THEN
    MP_TAC(SPEC `s:complex` VK_XI_ZERO_HALF) THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* x^(1 - s) = x (1/x)^s for x > 0.                                          *)
(* ------------------------------------------------------------------------- *)

let LF_CPOW_REFLECT = prove
 (`!x s. &0 < x ==> Cx x cpow (Cx(&1) - s) = Cx x * Cx(inv x) cpow s`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[cpow; CX_INJ; REAL_INV_EQ_0; REAL_LT_IMP_NZ; GSYM CX_LOG;
               REAL_LT_INV_EQ; LOG_INV] THEN
  REWRITE_TAC[CX_NEG; COMPLEX_RING `(Cx(&1) - s) * l = l + s * --l`;
              CEXP_ADD; GSYM CX_EXP] THEN
  ASM_SIMP_TAC[EXP_LOG]);;

(* ------------------------------------------------------------------------- *)
(* The right side of the contour for zeta, and for any y > 0: the integral   *)
(* of Z'/Z(s) y^s over a segment of the line Re s = 2 between the heights c  *)
(* and d of the same sign is -i (d - c) Lambda(y) up to B (1 + |log(d/c)|),  *)
(* where Lambda(y) is the sum of the von Mangoldt function over the natural  *)
(* numbers equal to y. On the line Z'/Z(s) = 1/(s - 1) - D(s) with the       *)
(* Dirichlet series D of Lambda (VK_XI_LD_DSERIES of                         *)
(* Extras/von_koch_contour.ml); the integral of D(s) y^s is                  *)
(* i (d - c) Lambda(y) up to a constant (LF_RIGHT_SIDE of                    *)
(* Extras/landau_contour.ml), and y^s / (s - 1) is at most y^2 / |Im s| in   *)
(* absolute value (LF_VERTICAL_LOG_BOUND).                                   *)
(* ------------------------------------------------------------------------- *)

let LF_RIGHT_SIDE_ZETA = prove
 (`!y. &0 < y
       ==> ?B. !c d.
                 &0 < c * d
                 ==> norm(path_integral
                           (linepath(Cx(&2) + ii * Cx c,Cx(&2) + ii * Cx d))
                           (\s. complex_derivative rh_zeta_continuation s /
                                rh_zeta_continuation s * Cx y cpow s) +
                          ii * Cx((d - c) * sum {n | &n = y} mangoldt))
                     <= B * (&1 + abs(log(d / c)))`,
  X_GEN_TAC `y:real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`\n. Cx(mangoldt n)`; `y:real`] LF_RIGHT_SIDE) THEN
  ASM_REWRITE_TAC[RVM_ZETA_HYPOTHESES; VSUM_CX; ETA_AX] THEN
  DISCH_THEN(X_CHOOSE_TAC `B:real`) THEN
  EXISTS_TAC `abs B + exp(&2 * log y)` THEN
  MAP_EVERY X_GEN_TAC [`c:real`; `d:real`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`c:real`; `d:real`] o
    check (is_forall o concl)) THEN
  MP_TAC(ISPECL
   [`\s. complex_derivative rh_zeta_continuation s /
         rh_zeta_continuation s * Cx y cpow s`;
    `{s | Re s > &1 / &2}`] LF_CONVEX_PRIMITIVE_SEGMENT) THEN
  REWRITE_TAC[CONVEX_HALFSPACE_RE_GT] THEN ANTS_TAC THENL
   [MATCH_MP_TAC LF_LOGDERIV_HOLOMORPHIC THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_CPOW_RIGHT THEN
    REWRITE_TAC[HOLOMORPHIC_ON_ID];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:complex->complex` (MP_TAC o SPECL
   [`Cx(&2) + ii * Cx c`; `Cx(&2) + ii * Cx d`])) THEN
  REWRITE_TAC[IN_ELIM_THM; RE_ADD; RE_CX; RE_MUL_II; IM_CX] THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; DISCH_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP PATH_INTEGRAL_UNIQUE) THEN
  MP_TAC(ISPECL
   [`\s. Cx y cpow s / (s - Cx(&1))`; `{s | Re s > &1}`]
   LF_CONVEX_PRIMITIVE_SEGMENT) THEN
  REWRITE_TAC[CONVEX_HALFSPACE_RE_GT] THEN ANTS_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN
    REWRITE_TAC[IN_ELIM_THM; COMPLEX_SUB_0] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_CPOW_RIGHT THEN
      REWRITE_TAC[HOLOMORPHIC_ON_ID];
      SIMP_TAC[HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_ID];
      X_GEN_TAC `s:complex` THEN REPEAT DISCH_TAC THEN
      UNDISCH_TAC `Re s > &1` THEN ASM_REWRITE_TAC[RE_CX] THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:complex->complex` (MP_TAC o SPECL
   [`Cx(&2) + ii * Cx c`; `Cx(&2) + ii * Cx d`])) THEN
  REWRITE_TAC[IN_ELIM_THM; RE_ADD; RE_CX; RE_MUL_II; IM_CX] THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN
   `((\s. dseries (\n. Cx(mangoldt n)) s * Cx y cpow s) has_path_integral
     (h(Cx(&2) + ii * Cx d) - h(Cx(&2) + ii * Cx c)) -
     (g(Cx(&2) + ii * Cx d) - g(Cx(&2) + ii * Cx c)))
    (linepath(Cx(&2) + ii * Cx c,Cx(&2) + ii * Cx d))`
  (SUBST1_TAC o MATCH_MP PATH_INTEGRAL_UNIQUE) THENL
   [MATCH_MP_TAC HAS_PATH_INTEGRAL_EQ THEN
    EXISTS_TAC
     `\s. Cx y cpow s / (s - Cx(&1)) -
          complex_derivative rh_zeta_continuation s /
          rh_zeta_continuation s * Cx y cpow s` THEN
    CONJ_TAC THENL
     [X_GEN_TAC `s:complex` THEN REWRITE_TAC[PATH_IMAGE_LINEPATH] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1 o MATCH_MP SEGMENT_COMPONENTS) THEN
      REWRITE_TAC[RE_ADD; RE_CX; RE_MUL_II; IM_CX; REAL_NEG_0;
                  REAL_ADD_RID] THEN
      DISCH_TAC THEN MP_TAC(SPEC `s:complex` VK_XI_LD_DSERIES) THEN
      ANTS_TAC THENL
       [ASM_REAL_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING;
      MATCH_MP_TAC HAS_PATH_INTEGRAL_SUB THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\s. Cx y cpow s / (s - Cx(&1))`;
    `(h:complex->complex)(Cx(&2) + ii * Cx d) - h(Cx(&2) + ii * Cx c)`;
    `&2`; `c:real`; `d:real`; `exp(&2 * log y)`] LF_VERTICAL_LOG_BOUND) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `t:real` THEN DISCH_THEN(K ALL_TAC) THEN
    ASM_SIMP_TAC[COMPLEX_NORM_DIV; NORM_CPOW_REAL; REAL_CX; RE_CX; RE_ADD;
                 RE_MUL_II; IM_CX; REAL_NEG_0; REAL_ADD_RID] THEN
    SUBGOAL_THEN
     `abs t <= norm((Cx(&2) + ii * Cx t) - Cx(&1)) /\
      &0 < norm((Cx(&2) + ii * Cx t) - Cx(&1))`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(SPEC `(Cx(&2) + ii * Cx t) - Cx(&1)` COMPLEX_NORM_GE_RE_IM) THEN
      REWRITE_TAC[RE_SUB; IM_SUB; RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II;
                  IM_MUL_II] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[real_div; GSYM REAL_MUL_ASSOC] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
    ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN REWRITE_TAC[GSYM real_div] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_MUL_LID];
    ALL_TAC] THEN
  REWRITE_TAC[CX_MUL] THEN
  MATCH_MP_TAC(NORM_ARITH
   `e + abs b <= k
    ==> norm(j:complex) <= e ==> norm(j - i - w) <= b
        ==> norm(i + w) <= k`) THEN
  MP_TAC(SPECL [`abs B`; `abs(log(d / c))`] REAL_LE_MUL) THEN
  MP_TAC(SPEC `&2 * log y` REAL_EXP_POS_LE) THEN
  REWRITE_TAC[REAL_ABS_POS] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The reflected zeta factor of the left side. For x > 1 and 2 <= c <= d the *)
(* integral of Z'/Z(s) x^(1 - s) over the segment from 11/20 - i d to        *)
(* 11/20 - i c is O(log d). The integrand is holomorphic in the half-plane   *)
(* Re s > 1/2 (LF_LOGDERIV_HOLOMORPHIC: the Riemann hypothesis), so the      *)
(* integral is the sum of the integrals over the three segments by way of    *)
(* 2 - i d and 2 - i c (LF_CONVEX_PRIMITIVE_SEGMENT). On the two horizontal  *)
(* ones |Z'/Z(s)| <= 63 C log(12 (|Im s| + 2)) (LH_LD_BOUND of               *)
(* Extras/lindelof_hypothesis.ml with d = 1/20) and |x^(1 - s)| <= x^(9/20), *)
(* and their length is 29/20. On the line Re s = 2, x^(1 - s) = x (1/x)^s    *)
(* (LF_CPOW_REFLECT), and LF_RIGHT_SIDE_ZETA for y = 1/x has no main term,   *)
(* as no natural number equals 1/x.                                          *)
(* ------------------------------------------------------------------------- *)

let LF_LEFT_REFLECTED = prove
 (`!x. &1 < x
       ==> ?C. !c d. &2 <= c /\ c <= d
                     ==> norm(path_integral
                               (linepath(Cx(&11 / &20) - ii * Cx d,
                                         Cx(&11 / &20) - ii * Cx c))
                               (\s. complex_derivative rh_zeta_continuation s /
                                    rh_zeta_continuation s *
                                    Cx x cpow (Cx(&1) - s)))
                         <= C * log d`,
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < x /\ &0 < inv x /\ inv x < &1 /\ &0 < log x`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_INV_EQ; LOG_POS_LT; REAL_INV_LT_1] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_CHOOSE_TAC `C0:real` LH_LD_BOUND THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`2`; `&12`; `rh_zeta_continuation`]) THEN
  REWRITE_TAC[VK_XI_ADMISSIBLE; VK_XI_ZERO_HALF] THEN
  DISCH_THEN(MP_TAC o SPEC `&1 / &20`) THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN DISCH_THEN(LABEL_TAC "ld") THEN
  MP_TAC(SPEC `inv(x:real)` LF_RIGHT_SIDE_ZETA) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `{n | &n = inv x} = {}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
    X_GEN_TAC `n:num` THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    UNDISCH_TAC `&n < &1` THEN UNDISCH_TAC `&0 < &n` THEN
    REWRITE_TAC[REAL_OF_NUM_LT] THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[SUM_CLAUSES; REAL_MUL_RZERO; COMPLEX_MUL_RZERO;
              COMPLEX_ADD_RID] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` (LABEL_TAC "vert")) THEN
  MP_TAC(ISPECL
   [`\s. complex_derivative rh_zeta_continuation s /
         rh_zeta_continuation s * Cx x cpow (Cx(&1) - s)`;
    `{s | Re s > &1 / &2}`] LF_CONVEX_PRIMITIVE_SEGMENT) THEN
  REWRITE_TAC[CONVEX_HALFSPACE_RE_GT; IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC LF_LOGDERIV_HOLOMORPHIC THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_CPOW_RIGHT THEN
    SIMP_TAC[HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_ID];
    DISCH_THEN(X_CHOOSE_THEN `g:complex->complex` (LABEL_TAC "g"))] THEN
  ABBREV_TAC `E = exp(&9 / &20 * log x)` THEN
  EXISTS_TAC `&2741 * abs C0 * E + &3 * x * abs B` THEN
  MAP_EVERY X_GEN_TAC [`c:real`; `d:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < c /\ &0 < d` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`d:real`; `d + &2`] LF_LOG_ABSORB) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPEC `d + &2` VK_LOG_12) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `&0 <= log c /\ log c <= log d /\ &0 < E`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN CONJ_TAC THENL
     [MATCH_MP_TAC LOG_POS; MATCH_MP_TAC LOG_MONO_LE_IMP] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h. &2 <= h /\ h <= d
        ==> norm(g(Cx(&2) - ii * Cx h) - g(Cx(&11 / &20) - ii * Cx h))
            <= ((abs C0 * &63 * log(&12 * (d + &2))) * E) * &29 / &20`
  (LABEL_TAC "hor") THENL
   [X_GEN_TAC `h:real` THEN STRIP_TAC THEN
    USE_THEN "g" (MP_TAC o SPECL
     [`Cx(&11 / &20) - ii * Cx h`; `Cx(&2) - ii * Cx h`]) THEN
    REWRITE_TAC[RE_SUB; RE_CX; RE_MUL_II; IM_CX] THEN
    ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o
      SPEC `(abs C0 * &63 * log(&12 * (d + &2))) * E` o
      MATCH_MP (REWRITE_RULE[IMP_CONJ] HAS_PATH_INTEGRAL_BOUND_LINEPATH)) THEN
    REWRITE_TAC[COMPLEX_RING `(a - w) - (b - w):complex = a - b`;
                GSYM CX_SUB; COMPLEX_NORM_CX] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[IMP_IMP] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `s:complex` THEN
    DISCH_THEN(MP_TAC o MATCH_MP SEGMENT_COMPONENTS) THEN
    REWRITE_TAC[RE_SUB; IM_SUB; RE_CX; IM_CX; RE_MUL_II; IM_MUL_II] THEN
    DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    REWRITE_TAC[NORM_POS_LE] THEN CONJ_TAC THENL
     [REMOVE_THEN "ld" (MP_TAC o SPEC `s:complex`) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `abs(Im s) = h` SUBST1_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH
       `&0 <= a * (q - p) /\ abs(c * p) <= a * p
        ==> n <= c * &21 * &3 * p ==> n <= a * &63 * q`) THEN
      SUBGOAL_THEN
       `&0 <= log(&12 * (h + &2)) /\
        log(&12 * (h + &2)) <= log(&12 * (d + &2))`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [MATCH_MP_TAC LOG_POS; MATCH_MP_TAC LOG_MONO_LE_IMP] THEN
        ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
        REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
        ASM_REAL_ARITH_TAC];
      ASM_SIMP_TAC[NORM_CPOW_REAL; REAL_CX; RE_CX; RE_SUB] THEN
      EXPAND_TAC "E" THEN REWRITE_TAC[REAL_EXP_MONO_LE] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  USE_THEN "g" (MP_TAC o SPECL
   [`Cx(&11 / &20) - ii * Cx d`; `Cx(&11 / &20) - ii * Cx c`]) THEN
  REWRITE_TAC[RE_SUB; RE_CX; RE_MUL_II; IM_CX] THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP PATH_INTEGRAL_UNIQUE) THEN
  SUBGOAL_THEN
   `norm(g(Cx(&2) - ii * Cx c) - g(Cx(&2) - ii * Cx d))
    <= (abs B * (&1 + log d)) * x`
  MP_TAC THENL
   [USE_THEN "g" (MP_TAC o SPECL
     [`Cx(&2) - ii * Cx d`; `Cx(&2) - ii * Cx c`]) THEN
    REWRITE_TAC[RE_SUB; RE_CX; RE_MUL_II; IM_CX] THEN
    ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `Cx x` o
      MATCH_MP HAS_PATH_INTEGRAL_COMPLEX_DIV) THEN
    ASM_SIMP_TAC[LF_CPOW_REFLECT] THEN
    SUBGOAL_THEN
     `!s. (complex_derivative rh_zeta_continuation s /
           rh_zeta_continuation s * Cx x * Cx(inv x) cpow s) / Cx x =
          complex_derivative rh_zeta_continuation s /
          rh_zeta_continuation s * Cx(inv x) cpow s`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN SUBGOAL_THEN `~(Cx x = Cx(&0))` MP_TAC THENL
       [ASM_SIMP_TAC[CX_INJ; REAL_LT_IMP_NZ]; CONV_TAC COMPLEX_FIELD];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP PATH_INTEGRAL_UNIQUE) THEN
    REMOVE_THEN "vert" (MP_TAC o SPECL [`--d:real`; `--c:real`]) THEN
    REWRITE_TAC[REAL_NEG_MUL2; CX_NEG; COMPLEX_MUL_RNEG; GSYM complex_sub;
                real_div; REAL_INV_NEG] THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[GSYM real_div] THEN ASM_SIMP_TAC[LOG_DIV] THEN
    DISCH_TAC THEN DISCH_THEN(fun th ->
      POP_ASSUM MP_TAC THEN REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_CX; REAL_LE_LDIV_EQ;
                 REAL_ARITH `&0 < x ==> &0 < abs x`;
                 REAL_ARITH `&0 < x ==> abs x = x`] THEN
    MATCH_MP_TAC(REAL_ARITH `r <= s ==> n <= r ==> n <= (s:real)`) THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL_ABS THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "hor" (MP_TAC o SPEC `c:real`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "hor" (MP_TAC o SPEC `d:real`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(NORM_ARITH
   `h + h + v <= e
    ==> norm(a' - a:complex) <= h ==> norm(b' - b) <= h
        ==> norm(b' - a') <= v ==> norm(b - a) <= e`) THEN
  SUBGOAL_THEN
   `(abs C0 * E) * log(&12 * (d + &2)) <= (abs C0 * E) * &15 * log d /\
    &0 <= (abs C0 * E) * log d /\
    (x * abs B) * (&1 + log d) <= (x * abs B) * &3 * log d`
  MP_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL; MATCH_MP_TAC REAL_LE_MUL;
      MATCH_MP_TAC REAL_LE_LMUL] THEN
    (CONJ_TAC THENL
      [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
       ASM_REAL_ARITH_TAC]);
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The gamma factor of the left side. A(s) = rvm_gamma_log s is the          *)
(* logarithm of (s/2) pi^(-s/2) Gamma(s/2) of Extras/zero_counting.ml, and   *)
(* A'(s) + A'(1 - s) is holomorphic in the strip 0 < Re s < 1.               *)
(* ------------------------------------------------------------------------- *)

let LF_GAMMA_HOLOMORPHIC = prove
 (`!k. k holomorphic_on {s | Re s > &0} INTER {s | Re s < &1}
       ==> (\s. (complex_derivative rvm_gamma_log s +
                 complex_derivative rvm_gamma_log (Cx(&1) - s)) * k s)
           holomorphic_on {s | Re s > &0} INTER {s | Re s < &1}`,
  GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN ASM_REWRITE_TAC[ETA_AX] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_ADD THEN CONJ_TAC THENL
   [REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
    EXISTS_TAC `{s | Re s > &0}` THEN
    SIMP_TAC[HOLOMORPHIC_COMPLEX_DERIVATIVE; OPEN_HALFSPACE_RE_GT;
             RVM_GAMMA_LOG_HOLOMORPHIC; INTER_SUBSET];
    MP_TAC(ISPECL
     [`\s. Cx(&1) - s`; `complex_derivative rvm_gamma_log`;
      `{s | Re s > &0} INTER {s | Re s < &1}`; `{s | Re s > &0}`]
     HOLOMORPHIC_ON_COMPOSE_GEN) THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
    SIMP_TAC[HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_ID;
             HOLOMORPHIC_COMPLEX_DERIVATIVE; OPEN_HALFSPACE_RE_GT;
             RVM_GAMMA_LOG_HOLOMORPHIC] THEN
    REWRITE_TAC[IN_INTER; IN_ELIM_THM; RE_SUB; RE_CX] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Its integral against x^s over the left side. For x > 1 and 2 <= c <= d    *)
(* the integral of (A'(s) + A'(1 - s)) x^s over the segment from 9/20 + i d  *)
(* to 9/20 + i c is O(log d). On the segment, at s = 9/20 + i t,             *)
(*   A'(s) + A'(1 - s) = log(t / 2 pi) + O(1/t)   (LF_GAMMA_FACTOR_DERIV),   *)
(* and log(t / 2 pi) is the value there of the function                      *)
(* L(s) = clog(-i (s - 9/20)) - log(2 pi), which is holomorphic in the upper *)
(* half-plane with L'(s) = 1/(s - 9/20). One partial integration:            *)
(* P(s) = L(s) x^s / log x has the derivative                                *)
(* L(s) x^s + x^s / ((s - 9/20) log x) there, so the integral of that is     *)
(* P(9/20 + i c) - P(9/20 + i d), at most 2 (log d + |log(2 pi)|) x^(9/20) / *)
(* log x in absolute value; and the rest of the integrand is at most         *)
(* (C + 1/log x) x^(9/20) / t in absolute value (LF_VERTICAL_LOG_BOUND).     *)
(* ------------------------------------------------------------------------- *)

let LF_GAMMA_SIDE = prove
 (`!x. &1 < x
       ==> ?C. !c d.
                 &2 <= c /\ c <= d
                 ==> norm(path_integral
                           (linepath(Cx(&9 / &20) + ii * Cx d,
                                     Cx(&9 / &20) + ii * Cx c))
                           (\s. (complex_derivative rvm_gamma_log s +
                                 complex_derivative rvm_gamma_log
                                   (Cx(&1) - s)) *
                                Cx x cpow s))
                     <= C * log d`,
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < x /\ &0 < log x` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LOG_POS_LT] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_CHOOSE_THEN `C0:real` (LABEL_TAC "gfd") LF_GAMMA_FACTOR_DERIV THEN
  ABBREV_TAC `E = exp(&9 / &20 * log x)` THEN
  ABBREV_TAC `l0 = abs(log(&2 * pi))` THEN
  EXISTS_TAC `(abs C0 + (&3 + &4 * l0) / log x) * E` THEN
  MAP_EVERY X_GEN_TAC [`c:real`; `d:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < c /\ &0 < d /\ &2 <= d` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`d:real`; `c:real`] LF_LOG_ABSORB) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`c:real`; `d:real`] LOG_MONO_LE_IMP) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `&0 < E /\ &0 <= l0` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["E"; "l0"] THEN
    REWRITE_TAC[REAL_EXP_POS_LT; REAL_ABS_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. &0 < t
        ==> clog(--ii * ((Cx(&9 / &20) + ii * Cx t) - Cx(&9 / &20))) =
            Cx(log t) /\
            norm(Cx x cpow (Cx(&9 / &20) + ii * Cx t)) = E`
  (LABEL_TAC "pt") THENL
   [X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_RING `--ii * ((a + ii * w) - a) = w`] THEN
    ASM_SIMP_TAC[GSYM CX_LOG; NORM_CPOW_REAL; REAL_CX; RE_CX; RE_ADD;
                 RE_MUL_II; IM_CX; REAL_NEG_0; REAL_ADD_RID];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\s. (complex_derivative rvm_gamma_log s +
          complex_derivative rvm_gamma_log (Cx(&1) - s)) * Cx x cpow s`;
    `{s | Re s > &0} INTER {s | Re s < &1}`] LF_CONVEX_PRIMITIVE_SEGMENT) THEN
  SIMP_TAC[CONVEX_INTER; CONVEX_HALFSPACE_RE_GT; CONVEX_HALFSPACE_RE_LT] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC LF_GAMMA_HOLOMORPHIC THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_CPOW_RIGHT THEN
    REWRITE_TAC[HOLOMORPHIC_ON_ID];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:complex->complex` (MP_TAC o SPECL
   [`Cx(&9 / &20) + ii * Cx d`; `Cx(&9 / &20) + ii * Cx c`])) THEN
  REWRITE_TAC[IN_INTER; IN_ELIM_THM; RE_ADD; RE_CX; RE_MUL_II; IM_CX] THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; DISCH_THEN(LABEL_TAC "fG")] THEN
  USE_THEN "fG" (SUBST1_TAC o MATCH_MP PATH_INTEGRAL_UNIQUE) THEN
  ABBREV_TAC
   `P = \s. (clog(--ii * (s - Cx(&9 / &20))) - Cx(log(&2 * pi))) *
            Cx x cpow s / Cx(log x)` THEN
  SUBGOAL_THEN
   `((\s. (clog(--ii * (s - Cx(&9 / &20))) - Cx(log(&2 * pi))) *
          Cx x cpow s +
          Cx x cpow s / ((s - Cx(&9 / &20)) * Cx(log x)))
     has_path_integral
     (P(Cx(&9 / &20) + ii * Cx c) - P(Cx(&9 / &20) + ii * Cx d)))
    (linepath(Cx(&9 / &20) + ii * Cx d,Cx(&9 / &20) + ii * Cx c))`
  (LABEL_TAC "pr") THENL
   [MATCH_MP_TAC RVM_PRIMITIVE_SEGMENT THEN EXISTS_TAC `{s | Im s > &0}` THEN
    REWRITE_TAC[CONVEX_HALFSPACE_IM_GT; IN_ELIM_THM; IM_ADD; IM_CX;
                IM_MUL_II; RE_CX] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `s:complex` THEN DISCH_TAC THEN EXPAND_TAC "P" THEN
    SUBGOAL_THEN
     `~(Cx(log x) = Cx(&0)) /\ ~(s - Cx(&9 / &20) = Cx(&0)) /\
      &0 < Re(--ii * (s - Cx(&9 / &20)))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[CX_INJ; REAL_LT_IMP_NZ; COMPLEX_SUB_0] THEN
      REWRITE_TAC[COMPLEX_MUL_LNEG; RE_NEG; RE_MUL_II; IM_SUB; IM_CX] THEN
      CONJ_TAC THENL
       [DISCH_THEN SUBST_ALL_TAC THEN POP_ASSUM MP_TAC THEN
        REWRITE_TAC[IM_CX] THEN REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `!s. Cx x cpow s = cexp(s * Cx(log x))`
    (fun th -> REWRITE_TAC[th]) THENL
     [ASM_SIMP_TAC[cpow; CX_INJ; REAL_LT_IMP_NZ; CX_LOG]; ALL_TAC] THEN
    COMPLEX_DIFF_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(Cx(log x) = Cx(&0))` THEN
    UNDISCH_TAC `~(s - Cx(&9 / &20) = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `norm((g(Cx(&9 / &20) + ii * Cx c) - g(Cx(&9 / &20) + ii * Cx d)) -
         (P(Cx(&9 / &20) + ii * Cx c) - P(Cx(&9 / &20) + ii * Cx d)))
    <= ((abs C0 + inv(log x)) * E) * abs(log(c / d))`
  MP_TAC THENL
   [MATCH_MP_TAC LF_VERTICAL_LOG_BOUND THEN
    MAP_EVERY EXISTS_TAC
     [`\s. (complex_derivative rvm_gamma_log s +
            complex_derivative rvm_gamma_log (Cx(&1) - s)) * Cx x cpow s -
           ((clog(--ii * (s - Cx(&9 / &20))) - Cx(log(&2 * pi))) *
            Cx x cpow s +
            Cx x cpow s / ((s - Cx(&9 / &20)) * Cx(log x)))`;
      `&9 / &20`] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HAS_PATH_INTEGRAL_SUB THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `t:real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `&2 <= t /\ &0 < t /\ abs t = t` STRIP_ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    USE_THEN "pt" (MP_TAC o SPEC `t:real`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
    REMOVE_THEN "gfd" (MP_TAC o SPECL [`&9 / &20`; `t:real`]) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    ASM_SIMP_TAC[LOG_DIV; REAL_ARITH `&0 < &2 * p <=> &0 < p`; PI_POS] THEN
    SUBGOAL_THEN
     `Cx(&1) - (Cx(&9 / &20) + ii * Cx t) = Cx(&11 / &20) - ii * Cx t`
    SUBST1_TAC THENL
     [REWRITE_TAC[COMPLEX_RING `a - (b + w) = (a - b) - w`; GSYM CX_SUB] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_RING `(a + ii * w) - a = ii * w`] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    MAP_EVERY (fun (a,b) -> SPEC_TAC(a,b))
     [`complex_derivative rvm_gamma_log (Cx(&11 / &20) - ii * Cx t)`,
      `a2:complex`;
      `complex_derivative rvm_gamma_log (Cx(&9 / &20) + ii * Cx t)`,
      `a1:complex`;
      `Cx x cpow (Cx(&9 / &20) + ii * Cx t)`,`w:complex`] THEN
    REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN
     `(a1 + a2) * w -
      ((Cx(log t) - Cx(log(&2 * pi))) * w +
       w / ((ii * Cx t) * Cx(log x))) =
      (a1 + a2 - Cx(log t - log(&2 * pi))) * w -
      w / ((ii * Cx t) * Cx(log x))`
    SUBST1_TAC THENL
     [REWRITE_TAC[complex_div; CX_SUB] THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(C0 / t * E + E / (t * log x)) * t` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN
      CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
      MATCH_MP_TAC(NORM_ARITH
       `norm(a:complex) <= p /\ norm(b:complex) <= q
        ==> norm(a - b) <= p + q`) THEN
      CONJ_TAC THENL
       [ASM_REWRITE_TAC[COMPLEX_NORM_MUL] THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
        ASM_REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_MUL; COMPLEX_NORM_II;
                        COMPLEX_NORM_CX; REAL_MUL_LID] THEN
        ASM_SIMP_TAC[REAL_ARITH `&0 < l ==> abs l = l`; REAL_LE_REFL]];
      SUBGOAL_THEN
       `(C0 / t * E + E / (t * log x)) * t = C0 * E + inv(log x) * E`
      SUBST1_TAC THENL
       [UNDISCH_TAC `&0 < t` THEN UNDISCH_TAC `&0 < log x` THEN
        CONV_TAC REAL_FIELD;
        MP_TAC(SPECL [`C0:real`; `abs C0`; `E:real`] REAL_LE_RMUL) THEN
        ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. &2 <= t /\ t <= d
        ==> norm((P:complex->complex)(Cx(&9 / &20) + ii * Cx t))
            <= (log d + l0) * E * inv(log x)`
  (LABEL_TAC "end") THENL
   [X_GEN_TAC `t:real` THEN STRIP_TAC THEN EXPAND_TAC "P" THEN
    USE_THEN "pt" (MP_TAC o SPEC `t:real`) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_DIV; COMPLEX_NORM_CX;
                    GSYM CX_SUB; real_div] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < l ==> abs l = l`] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`t:real`; `d:real`] LOG_MONO_LE_IMP) THEN
      MP_TAC(SPEC `t:real` LOG_POS) THEN EXPAND_TAC "l0" THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LOG_DIV] THEN
  USE_THEN "end" (MP_TAC o SPEC `d:real`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[REAL_LE_REFL]; ALL_TAC] THEN
  USE_THEN "end" (MP_TAC o SPEC `c:real`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(NORM_ARITH
   `e + e + v <= k
    ==> norm(pq:complex) <= e ==> norm(pp:complex) <= e
        ==> norm((gq - gp) - (pq - pp)) <= v ==> norm(gq - gp) <= k`) THEN
  SUBGOAL_THEN
   `((abs C0 + inv(log x)) * E) * abs(log c - log d)
    <= ((abs C0 + inv(log x)) * E) * log d /\
    (l0 * E * inv(log x)) * &1 <= (l0 * E * inv(log x)) * &2 * log d`
  MP_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    (CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC]) THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_INV_EQ; REAL_LE_ADD; REAL_ABS_POS];
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The left side of the contour. For x > 1 and 2 <= c <= d the integral of   *)
(* Z'/Z(s) x^s over the segment from 9/20 + i d to 9/20 + i c is O(log d).   *)
(* On the segment Z'/Z(s) = -Z'/Z(1 - s) - A'(1 - s) - A'(s)                 *)
(* (LF_LOGDERIV_REFLECT of Extras/zeta_logderiv_reflection.ml). The first    *)
(* term times x^s is the integrand of LF_LEFT_REFLECTED at 1 - s, and the    *)
(* reflection of the segment is the segment from 11/20 - i d to 11/20 - i c  *)
(* (LF_PATH_INTEGRAL_REFLECT of that file); the other two are LF_GAMMA_SIDE. *)
(* ------------------------------------------------------------------------- *)

let LF_LEFT_SIDE = prove
 (`!x. &1 < x
       ==> ?C. !c d. &2 <= c /\ c <= d
                     ==> norm(path_integral
                               (linepath(Cx(&9 / &20) + ii * Cx d,
                                         Cx(&9 / &20) + ii * Cx c))
                               (\s. complex_derivative rh_zeta_continuation s /
                                    rh_zeta_continuation s * Cx x cpow s))
                         <= C * log d`,
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `C1:real` o MATCH_MP LF_LEFT_REFLECTED) THEN
  FIRST_ASSUM(X_CHOOSE_TAC `C2:real` o MATCH_MP LF_GAMMA_SIDE) THEN
  EXISTS_TAC `C1 + C2:real` THEN
  MAP_EVERY X_GEN_TAC [`c:real`; `d:real`] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPECL [`c:real`; `d:real`])) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`\s. complex_derivative rh_zeta_continuation s /
         rh_zeta_continuation s * Cx x cpow (Cx(&1) - s)`;
    `{s | Re s > &1 / &2}`] LF_CONVEX_PRIMITIVE_SEGMENT) THEN
  REWRITE_TAC[CONVEX_HALFSPACE_RE_GT; IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC LF_LOGDERIV_HOLOMORPHIC THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_CPOW_RIGHT THEN
    SIMP_TAC[HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_ID];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:complex->complex` (MP_TAC o SPECL
   [`Cx(&11 / &20) - ii * Cx d`; `Cx(&11 / &20) - ii * Cx c`])) THEN
  REWRITE_TAC[RE_SUB; RE_CX; RE_MUL_II; IM_CX] THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; DISCH_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP PATH_INTEGRAL_UNIQUE) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `Cx(&1)` o
    MATCH_MP LF_PATH_INTEGRAL_REFLECT) THEN
  REWRITE_TAC[COMPLEX_RING `a - (a - s):complex = s`] THEN
  REWRITE_TAC[COMPLEX_RING `a - (b - w):complex = (a - b) + w`;
              GSYM CX_SUB] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\s. (complex_derivative rvm_gamma_log s +
          complex_derivative rvm_gamma_log (Cx(&1) - s)) * Cx x cpow s`;
    `{s | Re s > &0} INTER {s | Re s < &1}`] LF_CONVEX_PRIMITIVE_SEGMENT) THEN
  SIMP_TAC[CONVEX_INTER; CONVEX_HALFSPACE_RE_GT; CONVEX_HALFSPACE_RE_LT] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC LF_GAMMA_HOLOMORPHIC THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_CPOW_RIGHT THEN
    REWRITE_TAC[HOLOMORPHIC_ON_ID];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:complex->complex` (MP_TAC o SPECL
   [`Cx(&9 / &20) + ii * Cx d`; `Cx(&9 / &20) + ii * Cx c`])) THEN
  REWRITE_TAC[IN_INTER; IN_ELIM_THM; RE_ADD; RE_CX; RE_MUL_II; IM_CX] THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; DISCH_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP PATH_INTEGRAL_UNIQUE) THEN
  SUBGOAL_THEN
   `path_integral
     (linepath(Cx(&9 / &20) + ii * Cx d,Cx(&9 / &20) + ii * Cx c))
     (\s. complex_derivative rh_zeta_continuation s /
          rh_zeta_continuation s * Cx x cpow s) =
    --(--(g(Cx(&11 / &20) - ii * Cx c) - g(Cx(&11 / &20) - ii * Cx d))) -
    (h(Cx(&9 / &20) + ii * Cx c) - h(Cx(&9 / &20) + ii * Cx d))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC PATH_INTEGRAL_UNIQUE THEN
    MATCH_MP_TAC HAS_PATH_INTEGRAL_EQ THEN
    EXISTS_TAC
     `\s. --(complex_derivative rh_zeta_continuation (Cx(&1) - s) /
             rh_zeta_continuation (Cx(&1) - s) * Cx x cpow s) -
          (complex_derivative rvm_gamma_log s +
           complex_derivative rvm_gamma_log (Cx(&1) - s)) * Cx x cpow s` THEN
    CONJ_TAC THENL
     [X_GEN_TAC `s:complex` THEN REWRITE_TAC[PATH_IMAGE_LINEPATH] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1 o MATCH_MP SEGMENT_COMPONENTS) THEN
      REWRITE_TAC[RE_ADD; RE_CX; RE_MUL_II; IM_CX; REAL_NEG_0;
                  REAL_ADD_RID] THEN
      DISCH_TAC THEN MP_TAC(SPEC `s:complex` LF_LOGDERIV_REFLECT) THEN
      ANTS_TAC THENL
       [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING;
      MATCH_MP_TAC HAS_PATH_INTEGRAL_SUB THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC HAS_PATH_INTEGRAL_NEG THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[REAL_ADD_RDISTRIB] THEN
    MATCH_ACCEPT_TAC(NORM_ARITH
     `norm(u:complex) <= a ==> norm(v:complex) <= b
      ==> norm(--(--u) - v) <= a + b`)]);;

(* ------------------------------------------------------------------------- *)
(* The sum of Landau's formula over the ordinates in (a,b]: the sum of       *)
(* m(t) x^(1/2 + i t) over the real numbers t in (a,b] with                  *)
(* zeta(1/2 + i t) = 0, where m(t) is the order of zeta at 1/2 + i t, the    *)
(* least k such that the k-th derivative of zeta there is not 0.             *)
(* ------------------------------------------------------------------------- *)

let lf_ordinate_sum = new_definition
 `lf_ordinate_sum x a b =
        vsum {t | a < t /\ t <= b /\
                  riemann_zeta(Cx(&1 / &2) + ii * Cx t) = Cx(&0)}
             (\t. Cx(&(minimal k. ~(higher_complex_derivative k riemann_zeta
                                      (Cx(&1 / &2) + ii * Cx t) = Cx(&0)))) *
                  Cx x cpow (Cx(&1 / &2) + ii * Cx t))`;;

(* ------------------------------------------------------------------------- *)
(* Landau's formula between two heights. Let x > 1, and let 2 <= c < d be    *)
(* such that Z has no zero on the segments from 9/20 + i c to 2 + i c and    *)
(* from 9/20 + i d to 2 + i d. Then the sum over the ordinates in (c,d] is   *)
(* -((d - c) / 2 pi) Lambda(x) + O(log d). That sum is the sum of m(z) x^z   *)
(* over the zeros z of Z in the half-plane Re s > 0 with c < Im z < d, where *)
(* m(z) is the order of Z at z (CM_ZERO_SUM_ORDINATES of                     *)
(* Extras/zero_pair_sums.ml, which has the Riemann hypothesis in it; the     *)
(* order vk_order of Z is rh_primes_zeta_order, VK_XI_ORDER; and d is no     *)
(* ordinate, as Z and zeta vanish together off the point 1). By the residue  *)
(* theorem on the box [9/20,2] x [c,d] (LF_BOX_RESIDUES of                   *)
(* Extras/landau_contour.ml with the kernel x^s) 2 pi i times the sum is the *)
(* integral of Z'/Z(s) x^s over the boundary, the sum of four sides          *)
(* (VK_RECTANGLE_SIDES of Extras/von_koch_contour.ml): the lower and the     *)
(* upper side are O(log d) (LF_HORIZONTAL of Extras/landau_contour.ml, with  *)
(* m = 2 and K = 12 for Z), the right side is                                *)
(* -i (d - c) Lambda(x) + O(log d) (LF_RIGHT_SIDE_ZETA), and the left side   *)
(* is O(log d) (LF_LEFT_SIDE).                                               *)
(* ------------------------------------------------------------------------- *)

let LF_BOX_FORMULA = prove
 (`!x. &1 < x
       ==> ?C. !c d.
                 &2 <= c /\ c < d /\
                 (!u. &9 / &20 <= u /\ u <= &2
                      ==> ~(rh_zeta_continuation(Cx u + ii * Cx c) = Cx(&0)) /\
                          ~(rh_zeta_continuation(Cx u + ii * Cx d) = Cx(&0)))
                 ==> norm(lf_ordinate_sum x c d +
                          Cx((d - c) / (&2 * pi) *
                             sum {n | &n = x} mangoldt))
                     <= C * log d`,
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `C1:real` (LABEL_TAC "hor") o
    MATCH_MP LF_HORIZONTAL) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `C2:real` (LABEL_TAC "left") o
    MATCH_MP LF_LEFT_SIDE) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `B:real` (LABEL_TAC "right") o
    MATCH_MP LF_RIGHT_SIDE_ZETA) THEN
  EXISTS_TAC `&28 * abs C1 + abs C2 + &3 * abs B` THEN
  MAP_EVERY X_GEN_TAC [`c:real`; `d:real`] THEN STRIP_TAC THEN
  ABBREV_TAC `L = sum {n | &n = x} mangoldt` THEN
  SUBGOAL_THEN `&0 < c /\ &0 < d /\ abs c = c /\ abs d = d`
  STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`d:real`; `c + &2`] LF_LOG_ABSORB) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`d:real`; `d + &2`] LF_LOG_ABSORB) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN
   `&0 <= log(&12) /\ log(&12) <= &5 * log d /\ &0 <= log c /\
    log c <= log d`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `d:real` VK_LOG_12) THEN
    MP_TAC(SPECL [`&12`; `&12 * d`] LOG_MONO_LE_IMP) THEN
    MP_TAC(SPECL [`c:real`; `d:real`] LOG_MONO_LE_IMP) THEN
    MP_TAC(SPEC `c:real` LOG_POS) THEN MP_TAC(SPEC `&12` LOG_POS) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`2`; `&12`; `rh_zeta_continuation`; `\s. Cx x cpow s`; `c:real`;
    `d:real`] LF_BOX_RESIDUES) THEN
  ASM_REWRITE_TAC[VK_XI_ADMISSIBLE; VK_XI_ZERO_HALF] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_CPOW_RIGHT THEN
    REWRITE_TAC[HOLOMORPHIC_ON_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `vsum {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
              c < Im z /\ Im z < d}
         (\z. Cx(&(vk_order rh_zeta_continuation z)) * Cx x cpow z) =
    lf_ordinate_sum x c d`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `~(riemann_zeta(Cx(&1 / &2) + ii * Cx d) = Cx(&0))`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `&1 / &2` o check (is_forall o concl)) THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN
      SIMP_TAC[RH_PRIMES_ZETA_XI_ZERO; CM_LINE_POINT];
      ALL_TAC] THEN
    REWRITE_TAC[lf_ordinate_sum; GSYM VK_XI_ORDER; REWRITE_RULE[]
     (ISPECL [`\g:real. c < g /\ g < d`; `\s. Cx x cpow s`]
        CM_ZERO_SUM_ORDINATES)] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `t:real` THEN
    ASM_CASES_TAC `t:real = d` THEN ASM_REWRITE_TAC[REAL_LT_REFL] THEN
    ASM_CASES_TAC `riemann_zeta(Cx(&1 / &2) + ii * Cx t) = Cx(&0)` THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP VK_RECTANGLE_SIDES) THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `norm(Cx(&2) * Cx pi * ii *
         (lf_ordinate_sum x c d + Cx((d - c) / (&2 * pi) * L)))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; COMPLEX_NORM_II;
                REAL_ABS_NUM; REAL_MUL_LID] THEN
    MATCH_MP_TAC(REAL_ARITH
     `&0 <= (&2 * p - &1) * n ==> n <= &2 * p * n`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    MP_TAC PI_APPROX_32 THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Cx(&2) * Cx pi * ii *
    (lf_ordinate_sum x c d + Cx((d - c) / (&2 * pi) * L)) =
    Cx(&2) * Cx pi * ii * lf_ordinate_sum x c d + ii * Cx((d - c) * L)`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `Cx((d - c) / (&2 * pi) * L) = Cx((d - c) * L) / (Cx(&2) * Cx pi) /\
      ~(Cx pi = Cx(&0))`
    (CONJUNCTS_THEN2 SUBST1_TAC MP_TAC) THENL
     [REWRITE_TAC[GSYM CX_MUL; GSYM CX_DIV; CX_INJ] THEN
      MP_TAC PI_POS THEN CONV_TAC REAL_FIELD;
      CONV_TAC COMPLEX_FIELD];
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl))] THEN
  REMOVE_THEN "hor" (fun th ->
    MP_TAC(SPECL [`2`; `&12`; `rh_zeta_continuation`; `c:real`] th) THEN
    MP_TAC(SPECL [`2`; `&12`; `rh_zeta_continuation`; `d:real`] th)) THEN
  ASM_SIMP_TAC[VK_XI_ADMISSIBLE; VK_XI_ZERO_HALF] THEN
  SUBGOAL_THEN
   `path_integral
     (linepath(Cx(&9 / &20) + ii * Cx d,Cx(&2) + ii * Cx d))
     (\s. complex_derivative rh_zeta_continuation s /
          rh_zeta_continuation s * Cx x cpow s) =
    --path_integral
     (linepath(Cx(&2) + ii * Cx d,Cx(&9 / &20) + ii * Cx d))
     (\s. complex_derivative rh_zeta_continuation s /
          rh_zeta_continuation s * Cx x cpow s)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC PATH_INTEGRAL_UNIQUE THEN
    MATCH_MP_TAC HAS_PATH_INTEGRAL_REVERSE_LINEPATH THEN
    MATCH_MP_TAC HAS_PATH_INTEGRAL_INTEGRAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "left" (MP_TAC o SPECL [`c:real`; `d:real`]) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REMOVE_THEN "right" (MP_TAC o SPECL [`c:real`; `d:real`]) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[LOG_DIV] THEN REWRITE_TAC[NORM_NEG] THEN
  MATCH_MP_TAC(NORM_ARITH
   `b1 + b2 + b3 + b4 <= e
    ==> norm(ir + w:complex) <= b2 ==> norm(il:complex) <= b4
        ==> norm(it:complex) <= b3 ==> norm(ib:complex) <= b1
            ==> norm((ib + ir + it + il) + w) <= e`) THEN
  SUBGOAL_THEN
   `C1 * (log(&12) + (&2 + &1) * log(c + &2)) <= abs C1 * &14 * log d /\
    C1 * (log(&12) + (&2 + &1) * log(d + &2)) <= abs C1 * &14 * log d /\
    C2 * log d <= abs C2 * log d /\
    B * (&1 + abs(log d - log c)) <= abs B * &3 * log d`
  MP_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_LE_LMUL_ABS THEN
    ASM_REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Sums over the ordinates: for 0 <= a <= b the sum over (a,b] is the        *)
(* difference of the sums over (0,b] and (0,a]. This is                      *)
(* ZETA_ZERO_COUNT_WINDOW of Extras/zero_ordinates.ml, which is for sums of  *)
(* real numbers, applied to the real and the imaginary parts (RE_VSUM,       *)
(* IM_VSUM).                                                                 *)
(* ------------------------------------------------------------------------- *)

let LF_ORDINATE_WINDOW = prove
 (`!x a b. &0 <= a /\ a <= b
           ==> lf_ordinate_sum x a b =
               lf_ordinate_sum x (&0) b - lf_ordinate_sum x (&0) a`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[lf_ordinate_sum] THEN
  SUBGOAL_THEN
   `FINITE {t | a < t /\ t <= b /\
                riemann_zeta(Cx(&1 / &2) + ii * Cx t) = Cx(&0)}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{t | &0 < t /\ t <= b /\
           riemann_zeta(Cx(&1 / &2) + ii * Cx t) = Cx(&0)}` THEN
    REWRITE_TAC[ZETA_ZERO_ORDINATES_FINITE; SUBSET; IN_ELIM_THM] THEN
    GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[COMPLEX_EQ; RE_SUB; IM_SUB; RE_VSUM; IM_VSUM;
                 ZETA_ZERO_ORDINATES_FINITE; ZETA_ZERO_COUNT_WINDOW]]);;

(* ------------------------------------------------------------------------- *)
(* The terms of the sum have the absolute value m(t) sqrt x, so that the sum *)
(* over the ordinates in (a,b] is at most x^(1/2) times the number of these  *)
(* ordinates, counted with their orders (VSUM_NORM_LE).                      *)
(* ------------------------------------------------------------------------- *)

let LF_ORDINATE_SUM_BOUND = prove
 (`!x a b.
        &0 < x
        ==> norm(lf_ordinate_sum x a b)
            <= exp(&1 / &2 * log x) *
               sum {t | a < t /\ t <= b /\
                        riemann_zeta(Cx(&1 / &2) + ii * Cx t) = Cx(&0)}
                   (\t. &(minimal k.
                            ~(higher_complex_derivative k riemann_zeta
                                (Cx(&1 / &2) + ii * Cx t) = Cx(&0))))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[lf_ordinate_sum; GSYM SUM_LMUL] THEN
  MATCH_MP_TAC VSUM_NORM_LE THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{t | abs t <= abs a + abs b /\
           riemann_zeta(Cx(&1 / &2) + ii * Cx t) = Cx(&0)}` THEN
    REWRITE_TAC[CM_ORDINATES_FINITE; SUBSET; IN_ELIM_THM] THEN
    GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_NUM;
                 NORM_CPOW_REAL; REAL_CX; RE_CX; RE_ADD; RE_MUL_II; IM_CX;
                 REAL_NEG_0; REAL_ADD_RID] THEN
    REWRITE_TAC[REAL_MUL_SYM; REAL_LE_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* The ordinates in a window of length at most 3 above the height b >= 2,    *)
(* counted with their orders, are O(log b): three unit intervals             *)
(* (ZETA_ZEROS_UNIT_INTERVAL, ZETA_ZERO_COUNT_WINDOW and                     *)
(* ZETA_ZERO_COUNT_MONO of Extras/zero_ordinates.ml).                        *)
(* ------------------------------------------------------------------------- *)

let LF_ORDINATES_SHORT = prove
 (`?C. !b d. &2 <= b /\ b <= d /\ d <= b + &3
             ==> sum {t | b < t /\ t <= d /\
                          riemann_zeta(Cx(&1 / &2) + ii * Cx t) = Cx(&0)}
                     (\t. &(minimal k.
                              ~(higher_complex_derivative k riemann_zeta
                                  (Cx(&1 / &2) + ii * Cx t) = Cx(&0))))
                 <= C * log b`,
  X_CHOOSE_THEN `C:real` (LABEL_TAC "win") ZETA_ZEROS_UNIT_INTERVAL THEN
  EXISTS_TAC `&9 * abs C` THEN
  MAP_EVERY X_GEN_TAC [`b:real`; `d:real`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\t. &(minimal k. ~(higher_complex_derivative k riemann_zeta
                          (Cx(&1 / &2) + ii * Cx t) = Cx(&0)))`;
    `d:real`; `b + &3`] ZETA_ZERO_COUNT_MONO) THEN
  ASM_REWRITE_TAC[REAL_POS] THEN
  REMOVE_THEN "win" (fun th ->
    MP_TAC(SPEC `b + &2` th) THEN MP_TAC(SPEC `b + &1` th) THEN
    MP_TAC(SPEC `b:real` th)) THEN
  REWRITE_TAC[REAL_ARITH `(b + &1) + &1 = b + &2`;
              REAL_ARITH `(b + &2) + &1 = b + &3`] THEN
  ASM_SIMP_TAC[ZETA_ZERO_COUNT_WINDOW;
               REAL_ARITH
                `&2 <= b
                 ==> &0 <= b /\ b <= b + &1 /\ &0 <= b + &1 /\
                     b + &1 <= b + &2 /\ &0 <= b + &2 /\
                     b + &2 <= b + &3 /\ &2 <= b + &1 /\ &2 <= b + &2`] THEN
  MP_TAC(SPECL [`b:real`; `b + &1`] LF_LOG_ABSORB) THEN
  MP_TAC(SPECL [`b:real`; `b + &2`] LF_LOG_ABSORB) THEN
  MP_TAC(SPECL [`b:real`; `b:real`] LF_LOG_ABSORB) THEN
  REPEAT(ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC]) THEN
  MP_TAC(SPECL [`C:real`; `log(b + &2)`; `&3 * log b`] REAL_LE_LMUL_ABS) THEN
  MP_TAC(SPECL [`C:real`; `log(b + &1)`; `&3 * log b`] REAL_LE_LMUL_ABS) THEN
  MP_TAC(SPECL [`C:real`; `log b`; `&3 * log b`] REAL_LE_LMUL_ABS) THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Landau's formula. Let x > 1. A height c in [2,3] without a zero of Z on   *)
(* the segment from 9/20 + i c to 2 + i c is fixed (VK_XI_LD_GOOD_HEIGHT of  *)
(* Extras/von_koch_zeta.ml); for T >= 2 there is such a height d in          *)
(* [T + 2, T + 3], above c. LF_BOX_FORMULA gives the sum over the ordinates  *)
(* in (c,d]. The sum over (0,T] is that sum, plus the sum over (0,c], less   *)
(* the sum over (T,d] (LF_ORDINATE_WINDOW): the second is at most sqrt x     *)
(* times the number of the ordinates up to 3, the third is O(log T)          *)
(* (LF_ORDINATE_SUM_BOUND, LF_ORDINATES_SHORT), and the main term moves by   *)
(* at most Lambda(x), as |T - (d - c)| <= 1.                                 *)
(* ------------------------------------------------------------------------- *)

let LANDAU_FORMULA = prove
 (`!x. &1 < x
       ==> ?C. !T. &2 <= T
                   ==> norm(vsum {t | &0 < t /\ t <= T /\
                                      riemann_zeta(Cx(&1 / &2) + ii * Cx t) =
                                      Cx(&0)}
                                 (\t. Cx(&(minimal k.
                                             ~(higher_complex_derivative k
                                                 riemann_zeta
                                                 (Cx(&1 / &2) + ii * Cx t) =
                                               Cx(&0)))) *
                                      Cx x cpow (Cx(&1 / &2) + ii * Cx t)) +
                            Cx(T / (&2 * pi) * sum {n | &n = x} mangoldt))
                       <= C * log T`,
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM lf_ordinate_sum] THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `C1:real` (LABEL_TAC "box") o
    MATCH_MP LF_BOX_FORMULA) THEN
  X_CHOOSE_THEN `C2:real` (LABEL_TAC "short") LF_ORDINATES_SHORT THEN
  X_CHOOSE_THEN `C3:real` (LABEL_TAC "good") VK_XI_LD_GOOD_HEIGHT THEN
  USE_THEN "good" (MP_TAC o SPEC `&2`) THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `L = sum {n | &n = x} mangoldt` THEN
  ABBREV_TAC `E = exp(&1 / &2 * log x)` THEN
  ABBREV_TAC
   `N3 = sum {t | &0 < t /\ t <= &3 /\
                  riemann_zeta(Cx(&1 / &2) + ii * Cx t) = Cx(&0)}
             (\t. &(minimal k. ~(higher_complex_derivative k riemann_zeta
                                   (Cx(&1 / &2) + ii * Cx t) = Cx(&0))))` THEN
  SUBGOAL_THEN `&0 < E /\ &0 <= N3` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["E"; "N3"] THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN
    MATCH_MP_TAC SUM_POS_LE THEN REWRITE_TAC[REAL_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `norm(lf_ordinate_sum x (&0) c) <= E * N3`
  (LABEL_TAC "low") THENL
   [MP_TAC(SPECL [`x:real`; `&0`; `c:real`] LF_ORDINATE_SUM_BOUND) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `a <= b ==> n <= a ==> n <= (b:real)`) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    EXPAND_TAC "N3" THEN MATCH_MP_TAC ZETA_ZERO_COUNT_MONO THEN
    REWRITE_TAC[REAL_POS] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `&3 * abs C1 + &2 * E * N3 + E * abs C2 + &2 * abs L` THEN
  X_GEN_TAC `b:real` THEN DISCH_TAC THEN
  USE_THEN "good" (MP_TAC o SPEC `b + &2`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`b:real`; `d:real`] LF_LOG_ABSORB) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `norm(Cx((b - d + c) / (&2 * pi) * L)) <= abs L`
  MP_TAC THENL
   [REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_MUL] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    REWRITE_TAC[REAL_ABS_DIV] THEN
    SUBGOAL_THEN `&0 < abs(&2 * pi) /\ &1 <= abs(&2 * pi)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC PI_APPROX_32 THEN REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `norm(lf_ordinate_sum x (&0) d - lf_ordinate_sum x (&0) b)
    <= E * C2 * log b`
  MP_TAC THENL
   [MP_TAC(SPECL [`x:real`; `b:real`; `d:real`] LF_ORDINATE_WINDOW) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MP_TAC(SPECL [`x:real`; `b:real`; `d:real`] LF_ORDINATE_SUM_BOUND) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `a <= b ==> n <= a ==> n <= (b:real)`) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    USE_THEN "short" MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "low" MP_TAC THEN
  USE_THEN "box" (MP_TAC o SPECL [`c:real`; `d:real`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC; ASM_MESON_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`x:real`; `c:real`; `d:real`] LF_ORDINATE_WINDOW) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC(NORM_ARITH
   `y = y1 + y2 /\ b1 + b2 + b3 + b4 <= e
    ==> norm((vd - vc) + y1:complex) <= b1 ==> norm vc <= b2
        ==> norm(vd - vb) <= b3 ==> norm(y2:complex) <= b4
            ==> norm(vb + y) <= e`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM CX_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `C1 * log d <= abs C1 * &3 * log b /\
    (E * N3) * &1 <= (E * N3) * &2 * log b /\
    E * C2 * log b <= E * abs C2 * log b /\
    abs L * &1 <= abs L * &2 * log b`
  MP_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL_ABS THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LE_LMUL THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_LMUL_ABS THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The formula for the ordinates: x^(1/2 + i t) = sqrt x exp(i t log x), so  *)
(* the statement is the last one divided by sqrt x.                          *)
(* ------------------------------------------------------------------------- *)

let LANDAU_FORMULA_ORDINATES = prove
 (`!x. &1 < x
       ==> ?C. !T. &2 <= T
                   ==> norm(vsum {t | &0 < t /\ t <= T /\
                                      riemann_zeta(Cx(&1 / &2) + ii * Cx t) =
                                      Cx(&0)}
                                 (\t. Cx(&(minimal k.
                                             ~(higher_complex_derivative k
                                                 riemann_zeta
                                                 (Cx(&1 / &2) + ii * Cx t) =
                                               Cx(&0)))) *
                                      cexp(ii * Cx(t * log x))) +
                            Cx(T / (&2 * pi) * sum {n | &n = x} mangoldt /
                               sqrt x))
                       <= C * log T`,
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `C:real` o MATCH_MP LANDAU_FORMULA) THEN
  EXISTS_TAC `C / sqrt x` THEN X_GEN_TAC `b:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `b:real`) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < x /\ &0 < sqrt x` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT; REAL_ARITH `&1 < x ==> &0 < x`]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m t. m * Cx x cpow (Cx(&1 / &2) + ii * Cx t) =
          Cx(sqrt x) * m * cexp(ii * Cx(t * log x))`
  (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT GEN_TAC THEN
    SUBGOAL_THEN
     `Cx x cpow (Cx(&1 / &2) + ii * Cx t) =
      Cx(sqrt x) * cexp(ii * Cx(t * log x))`
    SUBST1_TAC THENL [ALL_TAC; CONV_TAC COMPLEX_RING] THEN
    ASM_SIMP_TAC[cpow; CX_INJ; REAL_LT_IMP_NZ; GSYM CX_LOG] THEN
    REWRITE_TAC[COMPLEX_ADD_RDISTRIB; CEXP_ADD; GSYM COMPLEX_MUL_ASSOC;
                GSYM CX_MUL; GSYM CX_EXP] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[REAL_ARITH `&1 / &2 * l = l / &2`; GSYM LOG_SQRT;
                 EXP_LOG];
    ALL_TAC] THEN
  ABBREV_TAC `L = sum {n | &n = x} mangoldt` THEN
  SIMP_TAC[VSUM_COMPLEX_LMUL; ZETA_ZERO_ORDINATES_FINITE] THEN
  SUBGOAL_THEN
   `Cx(b / (&2 * pi) * L) = Cx(sqrt x) * Cx(b / (&2 * pi) * L / sqrt x)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM CX_MUL; CX_INJ] THEN UNDISCH_TAC `&0 < sqrt x` THEN
    MP_TAC PI_POS THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM COMPLEX_ADD_LDISTRIB; COMPLEX_NORM_MUL;
              COMPLEX_NORM_CX] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < s ==> abs s = s`;
               REAL_ARITH `(c:real) / s * l = (c * l) / s`;
               REAL_LE_RDIV_EQ] THEN
  REWRITE_TAC[REAL_MUL_SYM]);;

(* ------------------------------------------------------------------------- *)
(* The real part: the sum of m(t) cos(t log x).                              *)
(* ------------------------------------------------------------------------- *)

let LANDAU_FORMULA_COS = prove
 (`!x. &1 < x
       ==> ?C. !T. &2 <= T
                   ==> abs(sum {t | &0 < t /\ t <= T /\
                                    riemann_zeta(Cx(&1 / &2) + ii * Cx t) =
                                    Cx(&0)}
                               (\t. &(minimal k.
                                        ~(higher_complex_derivative k
                                            riemann_zeta
                                            (Cx(&1 / &2) + ii * Cx t) =
                                          Cx(&0))) *
                                    cos(t * log x)) +
                           T / (&2 * pi) * sum {n | &n = x} mangoldt /
                           sqrt x)
                       <= C * log T`,
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `C:real` o MATCH_MP LANDAU_FORMULA_ORDINATES) THEN
  EXISTS_TAC `C:real` THEN X_GEN_TAC `b:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `b:real`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `abs r <= n ==> n <= c ==> abs r <= c`) THEN
  W(MP_TAC o CONJUNCT1 o C SPEC COMPLEX_NORM_GE_RE_IM o rand o rand o snd) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  SIMP_TAC[RE_ADD; RE_CX; RE_VSUM; ZETA_ZERO_ORDINATES_FINITE; RE_MUL_CX;
           RE_CEXP; RE_MUL_II; IM_MUL_II; IM_CX; REAL_NEG_0; REAL_EXP_0;
           REAL_MUL_LID]);;

prioritize_real();;
prioritize_num();;
