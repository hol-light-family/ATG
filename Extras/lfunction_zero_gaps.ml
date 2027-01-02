(* ========================================================================= *)
(* The zeros of Dirichlet L-functions after Littlewood: the number N(T, chi) *)
(* of the zeros of the L-function of a primitive character chi modulo        *)
(* q > 1 in the critical strip with |Im z| <= T, counted with their orders,  *)
(* is (T / pi) log(q T / (2 pi e)) + O(log(q T) / log log(q T)), and the     *)
(* same for the zeros 1/2 + i t on the critical line; the zeros in short     *)
(* intervals with that remainder; a zero 1/2 + i t with                      *)
(* T < |t| <= T + C / log log(q T); and the order of a zero. One constant    *)
(* serves all moduli, all characters and all heights.                        *)
(*                                                                           *)
(*   GRH_LFUNCTION_ZERO_COUNT_LITTLEWOOD                                     *)
(*     |- ?C. !q c T.                                                        *)
(*            primitive_character q c /\ ~(c = chi_0 q) /\ &2 <= T           *)
(*            ==> abs(sum {z | dirichlet_lfunction q c z = Cx(&0) /\         *)
(*                             &0 < Re z /\ Re z < &1 /\ abs(Im z) <= T}     *)
(*                        (\z. &(minimal k.                                  *)
(*                                 ~(higher_complex_derivative k             *)
(*                                     (dirichlet_lfunction q c) z =         *)
(*                                   Cx(&0)))) -                             *)
(*                    T / pi * log(&q * T / (&2 * pi * exp(&1))))            *)
(*                <= C * log(&q * T) / log(log(&q * T))                      *)
(*   GRH_LFUNCTION_ZERO_LINE_LITTLEWOOD                                      *)
(*     |- ?C. !q c T.                                                        *)
(*            primitive_character q c /\ ~(c = chi_0 q) /\ &2 <= T           *)
(*            ==> abs(sum {t | abs t <= T /\                                 *)
(*                             dirichlet_lfunction q c                       *)
(*                               (Cx(&1 / &2) + ii * Cx t) = Cx(&0)}         *)
(*                        (\t. &(minimal k.                                  *)
(*                                 ~(higher_complex_derivative k             *)
(*                                     (dirichlet_lfunction q c)             *)
(*                                     (Cx(&1 / &2) + ii * Cx t) =           *)
(*                                   Cx(&0)))) -                             *)
(*                    T / pi * log(&q * T / (&2 * pi * exp(&1))))            *)
(*                <= C * log(&q * T) / log(log(&q * T))                      *)
(*   GRH_LFUNCTION_ZEROS_SHORT_INTERVAL                                      *)
(*     |- ?C. !q c T h.                                                      *)
(*            primitive_character q c /\ ~(c = chi_0 q) /\ &2 <= T /\        *)
(*            &0 <= h /\ h <= &1                                             *)
(*            ==> abs(sum {t | T < abs t /\ abs t <= T + h /\                *)
(*                             dirichlet_lfunction q c                       *)
(*                               (Cx(&1 / &2) + ii * Cx t) = Cx(&0)}         *)
(*                        (\t. &(minimal k.                                  *)
(*                                 ~(higher_complex_derivative k             *)
(*                                     (dirichlet_lfunction q c)             *)
(*                                     (Cx(&1 / &2) + ii * Cx t) =           *)
(*                                   Cx(&0)))) -                             *)
(*                    h / pi * log(&q * T))                                  *)
(*                <= C * log(&q * T) / log(log(&q * T))                      *)
(*   GRH_LFUNCTION_ZERO_GAP_LITTLEWOOD                                       *)
(*     |- ?C. !q c T.                                                        *)
(*            primitive_character q c /\ ~(c = chi_0 q) /\ C <= T            *)
(*            ==> ?t. T < abs t /\ abs t <= T + C / log(log(&q * T)) /\      *)
(*                    dirichlet_lfunction q c                                *)
(*                      (Cx(&1 / &2) + ii * Cx t) = Cx(&0)                   *)
(*   GRH_LFUNCTION_ZERO_ORDER_LITTLEWOOD                                     *)
(*     |- ?C. !q c t.                                                        *)
(*            dirichlet_character q c /\ ~(c = chi_0 q)                      *)
(*            ==> &(minimal k.                                               *)
(*                    ~(higher_complex_derivative k                          *)
(*                        (dirichlet_lfunction q c)                          *)
(*                        (Cx(&1 / &2) + ii * Cx t) = Cx(&0)))               *)
(*                <= C * log(&q * (abs t + &2)) /                            *)
(*                   log(log(&q * (abs t + &2)))                             *)
(*                                                                           *)
(* In the usual notation. Let chi be a primitive character modulo q > 1. As  *)
(* in Extras/lfunction_zero_ordinates.ml, the real numbers t with            *)
(* L(1/2 + i t, chi) = 0 are called ordinates, and the order of L(s, chi) at *)
(* a point is written out in the statements as the least k such that the     *)
(* k-th derivative of L(s, chi) there is not 0: at a zero it is the order of *)
(* the zero, and it is 0 at every other point. Let N(T, chi) be the number   *)
(* of the zeros rho of L(s, chi) with 0 < Re rho < 1 and |Im rho| <= T, a    *)
(* zero of order m counted m times; it is also the number of the ordinates t *)
(* with |t| <= T, counted in the same way. There are constants C, the same   *)
(* for all moduli q, all primitive characters chi modulo q and all heights,  *)
(* such that                                                                 *)
(*   N(T, chi) differs from (T / pi) log(q T / 2 pi) - T / pi by at most     *)
(*     C log(q T) / log log(q T), for T >= 2;                                *)
(*   the number of the ordinates t with T < |t| <= T + h, counted in the     *)
(*     same way, differs from (h / pi) log(q T) by at most                   *)
(*     C log(q T) / log log(q T), for T >= 2 and 0 <= h <= 1;                *)
(*   for every T >= C there is an ordinate t with                            *)
(*     T < |t| <= T + C / log log(q T) (one constant C serves as the         *)
(*     threshold and in the length);                                         *)
(*   the order of L(s, chi) at 1/2 + i t is at most                          *)
(*     C log(q (|t| + 2)) / log log(q (|t| + 2)), for every real t.          *)
(* The last statement holds for every character chi modulo q other than the  *)
(* principal one, primitive or not, and it bounds the order of every zero on *)
(* the critical line, also of those near the real axis. The ordinates are    *)
(* taken on both sides of the real axis, as GRH_LFUNCTION_ZERO_COUNT_LINE of *)
(* Extras/lfunction_zero_counting.ml counts them: the statement on the gaps  *)
(* gives an ordinate in (T, T + h] or in [-T - h, -T), h = C / log log(q T), *)
(* and does not say in which of the two. For a character that is not real    *)
(* the zeros of L(s, chi) need not lie symmetrically to the real axis.       *)
(*                                                                           *)
(* For the zeta function these are the theorems of J. E. Littlewood, "On the *)
(* zeros of the Riemann zeta-function", Proceedings of the Cambridge         *)
(* Philosophical Society 22 (1924), 295-318, and their classical             *)
(* consequences, which Extras/zero_counting_littlewood.ml and                *)
(* Extras/zero_gaps.ml prove from the Riemann hypothesis; the forms for      *)
(* L(s, chi) with the modulus in the bounds are the classical extension: see *)
(* H. L. Montgomery and R. C. Vaughan, Multiplicative number theory I,       *)
(* chapter 13. The remainder O(log(q T)), which the classical proofs give    *)
(* without a hypothesis, is in Extras/lfunction_zero_counting.ml and         *)
(* Extras/lfunction_zero_ordinates.ml. The constants C are only said to      *)
(* exist: no value is proved for any of them. And nothing is proved here on  *)
(* the mean S_1 of the remainder of the count.                               *)
(*                                                                           *)
(* The statements have no hypothesis. They are consequences of the           *)
(* generalized Riemann hypothesis for Dirichlet L-functions, which is a      *)
(* theorem of this repository (ERH_GRH_DIRICHLET_L_ZEROS of RH/grh_lfun.ml). *)
(* It is used in the form GRH_LFUNCTION_ZERO_HALF of                         *)
(* Extras/grh_character_sums.ml: a zero of the L-function of a character     *)
(* other than chi_0 q in the half-plane Re s > 0 has the real part 1/2. It   *)
(* enters                                                                    *)
(* - in the count: the general theorem RVM_COUNT_LITTLEWOOD_GENERAL of       *)
(*   Extras/zero_counting_littlewood.ml is stated for two functions whose    *)
(*   zeros in the half-plane Re s > 0 lie on the line Re s = 1/2, here       *)
(*   L(s, chi) and the L-function of the conjugate character                 *)
(*   (LZC_LFUNCTION_HYPOTHESES of Extras/lfunction_zero_counting.ml);        *)
(* - in the sums of the statements: the zeros of the count are the zeros of  *)
(*   the strip, and these are the points 1/2 + i t (LZC_STRIP_SUM,           *)
(*   LZC_LINE_SUM of the same file), so that the counts of the second, the   *)
(*   third and the fourth statement, which are for the zeros on the critical *)
(*   line, are counts of all the zeros of the strip; the sets of ordinates   *)
(*   are finite by it (GRH_LFUNCTION_ZERO_ORDINATES_FINITE of                *)
(*   Extras/lfunction_zero_ordinates.ml, on which                            *)
(*   GRH_LFUNCTION_ZERO_COUNT_WINDOW of that file rests);                    *)
(* - in the order of a zero: the local formula LWC_LOCAL_NEAR_LINE of        *)
(*   Extras/zero_counting_littlewood.ml is stated for a function whose zeros *)
(*   lie on the line.                                                        *)
(* In the statements:                                                        *)
(*                                                                           *)
(* - primitive_character q c (Sieve/characters.ml of HOL Light) says that    *)
(*   c:num->complex is a Dirichlet character modulo q that is induced by no  *)
(*   character of a smaller modulus, dirichlet_character q c                 *)
(*   (100/dirichlet.ml) that c is a Dirichlet character modulo q, and        *)
(*   chi_0 q is the principal character: for a primitive character c,        *)
(*   ~(c = chi_0 q) says q > 1. dirichlet_lfunction q c                      *)
(*   (Multivariate/zeta.ml) is the L-function of c, which is entire for a    *)
(*   character c other than chi_0 q. The head of                             *)
(*   Extras/lfunction_zero_counting.ml says more on these.                   *)
(* - Cx embeds the real numbers in the complex numbers, ii is the imaginary  *)
(*   unit and & embeds the natural numbers in the real numbers;              *)
(*   minimal k. P k is the least natural number k with P k, and              *)
(*   higher_complex_derivative k f z is the k-th derivative of f at z. No    *)
(*   constant is defined in this file.                                       *)
(* - The sets of the first three statements are finite (LZC_ZEROS_FINITE of  *)
(*   Extras/lfunction_zero_counting.ml, GRH_LFUNCTION_ZERO_ORDINATES_FINITE  *)
(*   of Extras/lfunction_zero_ordinates.ml), so that the sums are sums over  *)
(*   the zeros.                                                              *)
(* - log is the natural logarithm. A character other than the principal one  *)
(*   has a modulus q >= 2, so that q T >= 4 for T >= 2 and                   *)
(*   q (|t| + 2) >= 4 for every real t: there log log is positive            *)
(*   (log log 4 is about 0.33), and log(q T) / log log(q T) >= 1. The fourth *)
(*   statement can hold only with a constant C > 0 for which                 *)
(*   log log(q T) > 0 for all T >= C; the constant of the proof is at least  *)
(*   64, so that log log(q T) >= 1 there.                                    *)
(* - The main term of the first two statements is that of                    *)
(*   GRH_LFUNCTION_ZERO_COUNT, one logarithm, (T / pi) log(q T / (2 pi e))   *)
(*   = (T / pi) log(q T / 2 pi) - T / pi (LZC_MAIN_TERM).                    *)
(*                                                                           *)
(* The proofs, in the order of the file. Write phi(x) = log x / log log x.   *)
(*                                                                           *)
(* The logarithms (LZG_LOG_LOG, LZG_LOG_SCALE). For a character modulo q     *)
(* other than the principal one and t >= 2: q >= 2, q t >= 3, log(q t) > 1,  *)
(* log log(q t) > 0 and phi(q t) >= 1. For y >= 3 and w >= 0:                *)
(* 0 <= log(11 y) <= 5 log y, and log log y <= log(3 log(11 y) + w).         *)
(*                                                                           *)
(* The count. By LZC_LFUNCTION_HYPOTHESES the general theorem                *)
(* RVM_COUNT_LITTLEWOOD_GENERAL applies to f = L(s, chi) and                 *)
(* g = L(s, conjugate chi) with m = 2, K = 11 q, Q = q and an absolute B:    *)
(* for T >= 2 the orders of the zeros of L(s, chi) with Re z > 0 and         *)
(* |Im z| <= T add up to (T / pi) log(q T / 2 pi) - T / pi, with an error of *)
(* at most                                                                   *)
(*   C0 ((l + log q) / log(l + 2) + B + 1),   l = 3 log(11 q T).             *)
(* With x = log(q T): l <= 15 x and log q <= x, log(l + 2) >= log x > 0, and *)
(* 1 <= phi(q T) = x / log x. So the error is at most                        *)
(* |C0| (17 + B) phi(q T). The modulus enters by K = 11 q and Q = q alone,   *)
(* and the general theorem has one constant for all K and Q: so the constant *)
(* does not depend on q or on chi. The sum is that of the statement by       *)
(* LZC_STRIP_SUM and LZC_MAIN_TERM, and that of the second statement by      *)
(* LZC_LINE_SUM.                                                             *)
(*                                                                           *)
(* The window (LZG_WINDOW_BOUNDS). Let                                       *)
(* M(T) = (T / pi) log(q T / 2 pi) - T / pi, and let 2 <= a <= b <= 2 a. The *)
(* sum of the orders over the ordinates t with a < |t| <= b is               *)
(* N(b, chi) - N(a, chi) (GRH_LFUNCTION_ZERO_COUNT_WINDOW), where N(a, chi)  *)
(* and N(b, chi) differ from M(a) and M(b) by at most A phi(q a) and         *)
(* A phi(q b), with a constant A of the second statement. This is the        *)
(* situation of ZETA_ZERO_WINDOW_GENERAL of Extras/zero_gaps.ml with p = pi  *)
(* and Q = q: with B = 3 |A|,                                                *)
(*   ((b - a) / pi) (log(q a) - log 2 pi) - B phi(q a)                       *)
(*     <= N(b, chi) - N(a, chi) <= ((b - a) / pi) log(q a) + B phi(q a).     *)
(*                                                                           *)
(* The short interval. For a = T and b = T + h with 0 <= h <= 1 the two      *)
(* bounds of the window differ from (h / pi) log(q T) by at most             *)
(* (h / pi) log 2 pi + B phi(q T) <= 2 + B phi(q T), as log 2 pi < 2 pi; and *)
(* 1 <= phi(q T). So C = B + 2 serves.                                       *)
(*                                                                           *)
(* The gap. Let C = 8 B + 64, T >= C and h = C / log log(q T). Then          *)
(* q T >= 64, log log(q T) >= 1, so that 0 < h <= C <= T, and for the window *)
(* with a = T and b = T + h                                                  *)
(*   N(T + h, chi) - N(T, chi)                                               *)
(*     >= (h / pi) (log(q T) - log 2 pi) - B phi(q T).                       *)
(* As q T >= 64, 2 log 2 pi <= log(q T) (ZETA_ZERO_GAP_LOG_BOUNDS of         *)
(* Extras/zero_ordinates.ml), and pi <= 4. So                                *)
(*   (h / pi) (log(q T) - log 2 pi) >= (h / 4) log(q T) / 2                  *)
(*                                   = (C / 8) phi(q T)                      *)
(* and N(T + h, chi) - N(T, chi) >= (C / 8 - B) phi(q T) = 8 phi(q T) > 0,   *)
(* while a sum over an empty set of ordinates is 0.                          *)
(*                                                                           *)
(* The order (LZG_ORDER_GENERAL). The count does not give it: it is for the  *)
(* zeros on both sides of the real axis together and for T >= 2, so that for *)
(* a zero 1/2 + i t with |t| < 2 it bounds the order by N(2, chi) only,      *)
(* which is of the size log q. The bound is local. Let f be admissible in    *)
(* the sense of Extras/von_koch_zeta.ml with the exponent m and the constant *)
(* K, with its zeros in the half-plane Re s > 0 on the line Re s = 1/2 and   *)
(* with a Dirichlet series for its logarithmic derivative (the hypotheses of *)
(* LWC_LOCAL_NEAR_LINE), let t be real,                                      *)
(* L >= (m + 1) log(K (|t| + 2)) + 2 and d = 2 / log L <= 1/2. That lemma    *)
(* gives a list rho_1, ..., rho_n of zeros of f on the line such that the    *)
(* order of f at a point p near 2 + i t is the number of the i with          *)
(* rho_i = p, and                                                            *)
(*   the sum of the Re(1 / (s1 - rho_i)) <= C L   at s1 = 1/2 + d + i t.     *)
(* Every term is d / (d^2 + (t - Im rho_i)^2) >= 0, and a term with          *)
(* rho_i = 1/2 + i t is 1 / d. So the order of f at 1/2 + i t is at most     *)
(* C L d = 2 C L / log L. For the L-function of a character chi modulo q     *)
(* other than the principal one the hypotheses hold with m = 2 and K = 11 q  *)
(* (GRH_LFUNCTION_ADMISSIBLE, GCS_LFUNCTION_HYPOTHESES of                    *)
(* Extras/grh_character_sums.ml). Take L = 3 log(11 q (|t| + 2)) + 256, so   *)
(* that log L >= 8 log 2 >= 4. With x = log(q (|t| + 2)): L - 256 <= 15 x,   *)
(* log L >= log x > 0 and 1 <= x / log x, so that                            *)
(* L / log L <= 15 x / log x + 64 <= 79 x / log x. The order of f at a point *)
(* is the least k such that the k-th derivative is not 0 there               *)
(* (RVM_ORDER_ENTIRE of Extras/zero_counting.ml).                            *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   LZG_LOG_LOG          the modulus and the logarithms of q t              *)
(*   LZG_LOG_SCALE        log(11 y) and log(3 log(11 y) + w) against log y   *)
(*   LZG_WINDOW_BOUNDS    the zeros with an ordinate t, a < |t| <= b, for    *)
(*                        2 <= a <= b <= 2 a                                 *)
(*   LZG_ORDER_GENERAL    the order at 1/2 + i t of a function of the class  *)
(*                                                                           *)
(* Needs: Extras/lfunction_zero_counting.ml (LZC_LFUNCTION_HYPOTHESES,       *)
(* LZC_STRIP_SUM, LZC_LINE_SUM, LZC_MAIN_TERM),                              *)
(* Extras/lfunction_zero_ordinates.ml (GRH_LFUNCTION_ZERO_COUNT_WINDOW),     *)
(* Extras/zero_counting_littlewood.ml (RVM_COUNT_LITTLEWOOD_GENERAL,         *)
(* LWC_LOCAL_NEAR_LINE), Extras/zero_gaps.ml (ZETA_ZERO_WINDOW_GENERAL,      *)
(* ZETA_ZERO_LOG_LOG_BOUNDS), Extras/zero_ordinates.ml                       *)
(* (ZETA_ZERO_GAP_LOG_BOUNDS), Extras/grh_character_sums.ml                  *)
(* (GRH_LFUNCTION_ADMISSIBLE, GCS_LFUNCTION_HYPOTHESES, GCS_LOG_SCALE),      *)
(* which loads RH/grh_lfun.ml, the generalized Riemann hypothesis for        *)
(* Dirichlet L-functions, Extras/littlewood_critical_line.ml (LWC_HEIGHT),   *)
(* Extras/zero_counting.ml (RVM_ORDER_ENTIRE) and Extras/von_koch_zeta.ml    *)
(* (vk_admissible, vk_order). Of HOL Light, all in that load:                *)
(* 100/dirichlet.ml (dirichlet_character, chi_0,                             *)
(* DIRICHLET_CHARACTER_NONPRINCIPAL_NONTRIVIAL), Sieve/characters.ml         *)
(* (primitive_character, PRIMITIVE_CHARACTER_IMP_NZ), Multivariate/zeta.ml   *)
(* (dirichlet_lfunction), Sieve/dseries.ml (dseries), Examples/mangoldt.ml   *)
(* (mangoldt, LOG_2_BOUNDS), ANT/algmisc.ml (REAL_LE_LMUL_ABS),              *)
(* Multivariate/transcendentals.ml (log with LOG_MONO_LE_IMP, LOG_POS,       *)
(* LOG_POW and LOG_LT_X; PI_APPROX_32), Multivariate/complex_algebra.ml      *)
(* (RE_COMPLEX_INV_GE_0, CX_INV) and the core (SUM_SUBSET_SIMPLE, SUM_CONST, *)
(* SUM_EQ, SUM_CLAUSES, FINITE_RESTRICT, REAL_LE_MUL2, REAL_LE_INV2).        *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/lfunction_zero_counting.ml";;
type_invention_error := false;;
needs "Extras/lfunction_zero_ordinates.ml";;
type_invention_error := false;;
needs "Extras/zero_counting_littlewood.ml";;
type_invention_error := false;;
needs "Extras/zero_gaps.ml";;
type_invention_error := false;;
needs "Extras/zero_ordinates.ml";;
type_invention_error := false;;
needs "Extras/grh_character_sums.ml";;
type_invention_error := false;;
needs "Extras/littlewood_critical_line.ml";;
type_invention_error := false;;
needs "Extras/zero_counting.ml";;
type_invention_error := false;;
needs "Extras/von_koch_zeta.ml";;
type_invention_error := false;;
needs "100/dirichlet.ml";;
type_invention_error := false;;
needs "ANT/algmisc.ml";;
type_invention_error := false;;
needs "Examples/mangoldt.ml";;
type_invention_error := false;;
needs "Multivariate/complex_algebra.ml";;
type_invention_error := false;;
needs "Multivariate/transcendentals.ml";;
type_invention_error := false;;
needs "Multivariate/zeta.ml";;
type_invention_error := false;;
needs "Sieve/characters.ml";;
type_invention_error := false;;
needs "Sieve/dseries.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The modulus and the logarithms. A character c modulo q other than chi_0 q *)
(* has q >= 2 (DIRICHLET_CHARACTER_NONPRINCIPAL_NONTRIVIAL of                *)
(* 100/dirichlet.ml: q is neither 0 nor 1). So for t >= 2 the product q t is *)
(* at least 4, and ZETA_ZERO_LOG_LOG_BOUNDS of Extras/zero_gaps.ml, which is *)
(* for a real number that is at least 3, gives log(q t) > 1,                 *)
(* log log(q t) > 0 and log(q t) / log log(q t) >= 1.                        *)
(* ------------------------------------------------------------------------- *)

let LZG_LOG_LOG = prove
 (`!q c t.
        dirichlet_character q c /\ ~(c = chi_0 q) /\ &2 <= t
        ==> &2 <= &q /\ &3 <= &q * t /\ &1 < log(&q * t) /\
            &0 < log(log(&q * t)) /\
            &1 <= log(&q * t) / log(log(&q * t))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`q:num`; `c:num->complex`]
    DIRICHLET_CHARACTER_NONPRINCIPAL_NONTRIVIAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&2 <= &q` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&3 <= &q * t` ASSUME_TAC THENL
   [MP_TAC(SPECL [`&2`; `&q`; `&2`; `t:real`] REAL_LE_MUL2) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `&q * t` ZETA_ZERO_LOG_LOG_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The logarithms of the remainders, for a real number y >= 3 and w >= 0:    *)
(* 0 <= log(11 y) <= 5 log y (GCS_LOG_SCALE of Extras/grh_character_sums.ml, *)
(* as 11 <= 2^4), and log log y <= log(3 log(11 y) + w), because             *)
(* 0 < log y <= log(11 y) <= 3 log(11 y) + w. In the count y = q T and       *)
(* w = 2, in the bound for the order y = q (|t| + 2) and w = 256.            *)
(* ------------------------------------------------------------------------- *)

let LZG_LOG_SCALE = prove
 (`!y w. &3 <= y /\ &0 <= w
         ==> &0 <= log(&11 * y) /\ log(&11 * y) <= &5 * log y /\
             log(log y) <= log((&2 + &1) * log(&11 * y) + w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`4`; `&11`; `y:real`] GCS_LOG_SCALE) THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN
  MP_TAC(SPEC `y:real` ZETA_ZERO_LOG_LOG_BOUNDS) THEN
  MP_TAC(SPECL [`y:real`; `&11 * y`] LOG_MONO_LE_IMP) THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The Riemann-von Mangoldt formula for the L-function of a primitive        *)
(* character c modulo q > 1 with Littlewood's remainder: the number of its   *)
(* zeros in the critical strip with |Im z| <= T, each counted with its       *)
(* order, is (T / pi) log(q T / (2 pi e)) + O(log(q T) / log log(q T)).      *)
(*                                                                           *)
(* Let C0 be a constant of RVM_COUNT_LITTLEWOOD_GENERAL of                   *)
(* Extras/zero_counting_littlewood.ml and B that of LZC_LFUNCTION_HYPOTHESES *)
(* of Extras/lfunction_zero_counting.ml, which has the hypotheses of the     *)
(* general theorem for f = L(s, c), g = L(s, cnj c), m = 2, K = 11 q and     *)
(* Q = q; the bound for the imaginary part of A is there on every line       *)
(* Re s = x with 0 < x <= 1, and it is asked for 9/20 <= x <= 11/20. The     *)
(* theorem gives the formula for the zeros in the half-plane Re s > 0, which *)
(* are the zeros of the strip (LZC_STRIP_SUM), with the main term            *)
(* (T / pi) log(q T / 2 pi) - T / pi (LZC_MAIN_TERM) and the error           *)
(*   C0 ((l + log q) / log(l + 2) + B + 1),   l = 3 log(11 q T).             *)
(* Let x = log(q T) > 1 (LZG_LOG_LOG). Then l <= 15 x and                    *)
(* log(l + 2) >= log x > 0 (LZG_LOG_SCALE), and 0 <= log q <= x, so that     *)
(* (l + log q) / log(l + 2) <= 16 x / log x; and B + 1 <= (B + 1) x / log x, *)
(* as x / log x >= 1. So the error is at most |C0| (17 + B) x / log x        *)
(* (REAL_LE_LMUL_ABS of ANT/algmisc.ml).                                     *)
(* ------------------------------------------------------------------------- *)

let GRH_LFUNCTION_ZERO_COUNT_LITTLEWOOD = prove
 (`?C. !q c T.
        primitive_character q c /\ ~(c = chi_0 q) /\ &2 <= T
        ==> abs(sum {z | dirichlet_lfunction q c z = Cx(&0) /\ &0 < Re z /\
                         Re z < &1 /\ abs(Im z) <= T}
                    (\z. &(minimal k. ~(higher_complex_derivative k
                                         (dirichlet_lfunction q c) z =
                                        Cx(&0)))) -
                T / pi * log(&q * T / (&2 * pi * exp(&1))))
            <= C * log(&q * T) / log(log(&q * T))`,
  X_CHOOSE_THEN `C0:real` (LABEL_TAC "G") RVM_COUNT_LITTLEWOOD_GENERAL THEN
  X_CHOOSE_THEN `B:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "H"))
    LZC_LFUNCTION_HYPOTHESES THEN
  EXISTS_TAC `abs C0 * (&17 + B)` THEN
  MAP_EVERY X_GEN_TAC [`q:num`; `c:num->complex`; `b:real`] THEN STRIP_TAC THEN
  REMOVE_THEN "H" (MP_TAC o SPECL [`q:num`; `c:num->complex`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `w:complex`
    STRIP_ASSUME_TAC)) THEN
  REMOVE_THEN "G" (MP_TAC o SPECL
   [`2`; `&11 * &q`; `dirichlet_lfunction q c`;
    `dirichlet_lfunction q (\n. cnj(c n))`;
    `&0`; `\n:num. cnj(c n) * Cx(mangoldt n)`;
    `&0`; `\n:num. c n * Cx(mangoldt n)`;
    `\s. (s + Cx(&a)) / Cx(&2) * Cx(log(&q / pi)) +
         lgamma((s + Cx(&a)) / Cx(&2))`;
    `w:complex`; `&q`; `B:real`]) THEN
  ASM_REWRITE_TAC[REAL_ABS_NUM; REAL_POS] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; REPEAT STRIP_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    DISCH_THEN(MP_TAC o SPEC `b:real`)] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [primitive_character]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIMITIVE_CHARACTER_IMP_NZ) THEN
  MP_TAC(SPECL [`q:num`; `c:num->complex`; `b:real`] LZG_LOG_LOG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LZC_STRIP_SUM; LZC_MAIN_TERM; LE_1;
               REAL_ARITH `&2 <= b ==> &0 < b`] THEN
  MATCH_MP_TAC(REAL_ARITH `x <= y ==> a <= x ==> a <= y`) THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL_ABS THEN
  MP_TAC(SPECL [`&q * b`; `&2`] LZG_LOG_SCALE) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  ABBREV_TAC `x = log(&q * b)` THEN
  ABBREV_TAC `u = (&2 + &1) * log(&11 * &q * b)` THEN
  SUBGOAL_THEN `&0 <= log(&q) /\ log(&q) <= x` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC; EXPAND_TAC "x"] THEN
    MATCH_MP_TAC LOG_MONO_LE_IMP THEN
    MP_TAC(SPECL [`&q`; `&1`; `b:real`] REAL_LE_LMUL) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`u + log(&q)`; `&16 * x`; `inv(log(u + &2))`; `inv(log x)`]
    REAL_LE_MUL2) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_LE_INV_EQ] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[GSYM real_div] THEN DISCH_TAC] THEN
  MP_TAC(SPECL [`B + &1`; `x / log x - &1`] REAL_LE_MUL) THEN
  MP_TAC(SPECL [`u + log(&q)`; `log(u + &2)`] REAL_LE_DIV) THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The same for the zeros 1/2 + i t on the critical line, |t| <= T: the sum  *)
(* is that of the first theorem (LZC_LINE_SUM of                             *)
(* Extras/lfunction_zero_counting.ml).                                       *)
(* ------------------------------------------------------------------------- *)

let GRH_LFUNCTION_ZERO_LINE_LITTLEWOOD = prove
 (`?C. !q c T.
        primitive_character q c /\ ~(c = chi_0 q) /\ &2 <= T
        ==> abs(sum {t | abs t <= T /\
                         dirichlet_lfunction q c (Cx(&1 / &2) + ii * Cx t) =
                         Cx(&0)}
                    (\t. &(minimal k. ~(higher_complex_derivative k
                                         (dirichlet_lfunction q c)
                                         (Cx(&1 / &2) + ii * Cx t) =
                                        Cx(&0)))) -
                T / pi * log(&q * T / (&2 * pi * exp(&1))))
            <= C * log(&q * T) / log(log(&q * T))`,
  MP_TAC GRH_LFUNCTION_ZERO_COUNT_LITTLEWOOD THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `C:real` THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`q:num`; `c:num->complex`; `b:real`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`q:num`; `c:num->complex`; `b:real`]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [primitive_character]) THEN
  ASM_SIMP_TAC[LZC_LINE_SUM]);;

(* ------------------------------------------------------------------------- *)
(* The zeros 1/2 + i t of the L-function of a primitive character c modulo   *)
(* q > 1 with a < |t| <= b, counted with their orders, for                   *)
(* 2 <= a <= b <= 2 a. Let A be a constant of                                *)
(* GRH_LFUNCTION_ZERO_LINE_LITTLEWOOD,                                       *)
(*   M(T) = (T / pi) log(q T / 2 pi) - T / pi,                               *)
(* the main term of that theorem (LZC_MAIN_TERM; the modulus of a primitive  *)
(* character is not 0: PRIMITIVE_CHARACTER_IMP_NZ), and                      *)
(* phi(x) = log x / log log x. The sum is N(b) - N(a)                        *)
(* (GRH_LFUNCTION_ZERO_COUNT_WINDOW of Extras/lfunction_zero_ordinates.ml),  *)
(* where |N(a) - M(a)| <= A phi(q a) and |N(b) - M(b)| <= A phi(q b), and    *)
(* q a >= 3 (LZG_LOG_LOG): this is ZETA_ZERO_WINDOW_GENERAL of               *)
(* Extras/zero_gaps.ml with p = pi and Q = q. So B = 3 |A| serves.           *)
(* ------------------------------------------------------------------------- *)

let LZG_WINDOW_BOUNDS = prove
 (`?B. &0 <= B /\
       !q c a b.
          primitive_character q c /\ ~(c = chi_0 q) /\
          &2 <= a /\ a <= b /\ b <= &2 * a
          ==> (b - a) / pi * (log(&q * a) - log(&2 * pi)) -
              B * log(&q * a) / log(log(&q * a))
              <= sum {t | a < abs t /\ abs t <= b /\
                          dirichlet_lfunction q c
                            (Cx(&1 / &2) + ii * Cx t) = Cx(&0)}
                     (\t. &(minimal k. ~(higher_complex_derivative k
                                           (dirichlet_lfunction q c)
                                           (Cx(&1 / &2) + ii * Cx t) =
                                         Cx(&0)))) /\
              sum {t | a < abs t /\ abs t <= b /\
                       dirichlet_lfunction q c
                         (Cx(&1 / &2) + ii * Cx t) = Cx(&0)}
                  (\t. &(minimal k. ~(higher_complex_derivative k
                                        (dirichlet_lfunction q c)
                                        (Cx(&1 / &2) + ii * Cx t) =
                                      Cx(&0))))
              <= (b - a) / pi * log(&q * a) +
                 B * log(&q * a) / log(log(&q * a))`,
  X_CHOOSE_TAC `A:real` GRH_LFUNCTION_ZERO_LINE_LITTLEWOOD THEN
  EXISTS_TAC `&3 * abs A` THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`q:num`; `c:num->complex`; `a:real`; `b:real`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [primitive_character]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIMITIVE_CHARACTER_IMP_NZ) THEN
  MP_TAC(SPECL [`q:num`; `c:num->complex`; `a:real`] LZG_LOG_LOG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < a /\ &2 <= b /\ &0 < b` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[GRH_LFUNCTION_ZERO_COUNT_WINDOW] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC(SPECL [`pi`; `&q`] ZETA_ZERO_WINDOW_GENERAL) THEN
  ASM_REWRITE_TAC[PI_POS] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`q:num`; `c:num->complex`; `a:real`]);
    FIRST_X_ASSUM(MP_TAC o SPECL [`q:num`; `c:num->complex`; `b:real`])] THEN
  ASM_SIMP_TAC[LZC_MAIN_TERM; LE_1]);;

(* ------------------------------------------------------------------------- *)
(* The zeros 1/2 + i t with T < |t| <= T + h, for T >= 2 and 0 <= h <= 1.    *)
(* Let B be a constant of LZG_WINDOW_BOUNDS. At a = T and b = T + h <= 2 T   *)
(* the sum lies between (h / pi) (log(q T) - log 2 pi) - B phi(q T) and      *)
(* (h / pi) log(q T) + B phi(q T), where phi(x) = log x / log log x. Here    *)
(* (h / pi) log 2 pi <= (h / pi) 2 pi = 2 h <= 2 (LOG_LT_X), and             *)
(* 1 <= phi(q T) (LZG_LOG_LOG). So C = B + 2 serves.                         *)
(* ------------------------------------------------------------------------- *)

let GRH_LFUNCTION_ZEROS_SHORT_INTERVAL = prove
 (`?C. !q c T h.
        primitive_character q c /\ ~(c = chi_0 q) /\ &2 <= T /\
        &0 <= h /\ h <= &1
        ==> abs(sum {t | T < abs t /\ abs t <= T + h /\
                         dirichlet_lfunction q c (Cx(&1 / &2) + ii * Cx t) =
                         Cx(&0)}
                    (\t. &(minimal k. ~(higher_complex_derivative k
                                         (dirichlet_lfunction q c)
                                         (Cx(&1 / &2) + ii * Cx t) =
                                        Cx(&0)))) -
                h / pi * log(&q * T))
            <= C * log(&q * T) / log(log(&q * T))`,
  X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC LZG_WINDOW_BOUNDS THEN
  EXISTS_TAC `B + &2` THEN
  MAP_EVERY X_GEN_TAC [`q:num`; `c:num->complex`; `b:real`; `h:real`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`q:num`; `c:num->complex`; `b:real`; `b + h`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; REWRITE_TAC[REAL_ADD_SUB]] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [primitive_character]) THEN
  MP_TAC(SPECL [`q:num`; `c:num->complex`; `b:real`] LZG_LOG_LOG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
  SUBGOAL_THEN `h / pi * log(&2 * pi) <= &2` MP_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `h / pi * &2 * pi` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_DIV THEN MP_TAC PI_POS THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LT_IMP_LE THEN MATCH_MP_TAC LOG_LT_X THEN
        MP_TAC PI_POS THEN REAL_ARITH_TAC];
      SUBGOAL_THEN `h / pi * &2 * pi = &2 * h` SUBST1_TAC THENL
       [MP_TAC PI_POS THEN CONV_TAC REAL_FIELD; ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  REWRITE_TAC[real_div] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A zero 1/2 + i t with T < |t| <= T + C / log log(q T), for every T >= C,  *)
(* with one constant C for all q and c. Let B be a constant of               *)
(* LZG_WINDOW_BOUNDS, C = 8 B + 64, T >= C and h = C / log log(q T). As      *)
(* q >= 2 (LZG_LOG_LOG) and T >= 64, q T >= 64, so that log log(q T) >= 1    *)
(* (ZETA_ZERO_LOG_LOG_BOUNDS of Extras/zero_gaps.ml) and 0 < h <= C <= T,    *)
(* and the lemma applies at a = T and b = T + h: the sum of the orders over  *)
(* the ordinates t with T < |t| <= T + h is at least                         *)
(* (h / pi) (log(q T) - log 2 pi) - B phi(q T), where                        *)
(* phi(q T) = log(q T) / log log(q T) >= 1. As q T >= 64,                    *)
(* log(q T) - log 2 pi >= log(q T) / 2 (ZETA_ZERO_GAP_LOG_BOUNDS of          *)
(* Extras/zero_ordinates.ml), and h / pi >= h / 4. So                        *)
(*   (h / pi) (log(q T) - log 2 pi) >= (h / 4) log(q T) / 2                  *)
(*                                   = (C / 8) phi(q T)                      *)
(* and the sum is at least (C / 8 - B) phi(q T) = 8 phi(q T) > 0. It would   *)
(* be 0 if there were no such ordinate.                                      *)
(* ------------------------------------------------------------------------- *)

let GRH_LFUNCTION_ZERO_GAP_LITTLEWOOD = prove
 (`?C. !q c T.
        primitive_character q c /\ ~(c = chi_0 q) /\ C <= T
        ==> ?t. T < abs t /\ abs t <= T + C / log(log(&q * T)) /\
                dirichlet_lfunction q c (Cx(&1 / &2) + ii * Cx t) = Cx(&0)`,
  X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC LZG_WINDOW_BOUNDS THEN
  EXISTS_TAC `&8 * B + &64` THEN
  MAP_EVERY X_GEN_TAC [`q:num`; `c:num->complex`; `b:real`] THEN STRIP_TAC THEN
  ABBREV_TAC `k = &8 * B + &64` THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [primitive_character]) THEN
  MP_TAC(SPECL [`q:num`; `c:num->complex`; `b:real`] LZG_LOG_LOG) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `&64 <= &q * b` ASSUME_TAC THENL
   [MP_TAC(SPECL [`&1`; `&q`; `&64`; `b:real`] REAL_LE_MUL2) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `&q * b` ZETA_ZERO_LOG_LOG_BOUNDS) THEN
  ANTS_TAC THENL
   [ASM_REAL_ARITH_TAC; DISCH_THEN(MP_TAC o last o CONJUNCTS)] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN
   `&0 < k / log(log(&q * b)) /\ k / log(log(&q * b)) <= b`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
      MP_TAC(SPECL [`b:real`; `&1`; `log(log(&q * b))`] REAL_LE_LMUL) THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `h = k / log(log(&q * b))` THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`q:num`; `c:num->complex`; `b:real`; `b + h`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; REWRITE_TAC[REAL_ADD_SUB]] THEN
  ASM_CASES_TAC
   `{t | b < abs t /\ abs t <= b + h /\
         dirichlet_lfunction q c (Cx(&1 / &2) + ii * Cx t) = Cx(&0)} = {}`
  THENL
   [ALL_TAC;
    DISCH_THEN(K ALL_TAC) THEN POP_ASSUM MP_TAC THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM]] THEN
  ASM_REWRITE_TAC[SUM_CLAUSES] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  MATCH_MP_TAC(TAUT `~p ==> p ==> q`) THEN REWRITE_TAC[REAL_NOT_LE] THEN
  SUBGOAL_THEN `&0 < pi /\ pi <= &4` STRIP_ASSUME_TAC THENL
   [MP_TAC PI_APPROX_32 THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`&q * b`; `&0`] ZETA_ZERO_GAP_LOG_BOUNDS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`h / &4`; `h / pi`; `log(&q * b) / &2`;
                `log(&q * b) - log(&2 * pi)`] REAL_LE_MUL2) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC];
      ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  UNDISCH_TAC `&1 <= log(&q * b) / log(log(&q * b))` THEN
  MAP_EVERY EXPAND_TAC ["h"; "k"] THEN REWRITE_TAC[real_div] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The order at a point of the critical line, for a function of the class of *)
(* Extras/zero_counting_littlewood.ml: let f be admissible with the exponent *)
(* m and the constant K, with its zeros in the half-plane Re s > 0 on the    *)
(* line Re s = 1/2 and with a Dirichlet series for its logarithmic           *)
(* derivative, let t be real, L >= (m + 1) log(K (|t| + 2)) + 2 and          *)
(* d = 2 / log L <= 1/2. Then the order of f at p = 1/2 + i t is at most     *)
(* 2 C L / log L, where C is a constant of LWC_LOCAL_NEAR_LINE of that file, *)
(* which has these hypotheses.                                               *)
(*                                                                           *)
(* That lemma gives a list rho_1, ..., rho_n of zeros of f with the real     *)
(* part 1/2 such that the order of f at p is the number of the i with        *)
(* rho_i = p (p is at the distance 3/2 <= 33/20 from 2 + i t), and such that *)
(* the sum of the Re(1 / (s1 - rho_i)) over the list is at most C L, where   *)
(* s1 = 1/2 + d + i t. Here log L > 0 (LWC_HEIGHT of                         *)
(* Extras/littlewood_critical_line.ml), so that d > 0. Every term of the sum *)
(* is at least 0, as Re(s1 - rho_i) = d (RE_COMPLEX_INV_GE_0), and for       *)
(* rho_i = p the term is 1 / d, as s1 - p = d. So the order times 1 / d is   *)
(* at most the sum (SUM_CONST, SUM_SUBSET_SIMPLE), and the order is at most  *)
(* C L d.                                                                    *)
(* ------------------------------------------------------------------------- *)

let LZG_ORDER_GENERAL = prove
 (`?C. !m K f e a t L.
        vk_admissible m K f /\
        (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\
        abs e <= &1 /\
        (!n. 1 <= n ==> norm(a n) <= mangoldt n) /\
        (!s. &1 < Re s
             ==> Cx e / (s - Cx(&1)) - complex_derivative f s / f s =
                 dseries a s) /\
        (&m + &1) * log(K * (abs t + &2)) + &2 <= L /\
        &2 / log L <= &1 / &2
        ==> &(vk_order f (Cx(&1 / &2) + ii * Cx t)) <= C * L / log L`,
  X_CHOOSE_THEN `C:real` (LABEL_TAC "loc") LWC_LOCAL_NEAR_LINE THEN
  EXISTS_TAC `&2 * C` THEN REPEAT GEN_TAC THEN
  INTRO_TAC "adm zh e an ds L d" THEN
  MP_TAC(SPECL [`m:num`; `K:real`; `t:real`; `L:real`] LWC_HEIGHT) THEN
  USE_THEN "adm" (fun th ->
    ASM_REWRITE_TAC[REWRITE_RULE[vk_admissible] th]) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  REMOVE_THEN "loc" (MP_TAC o SPECL
   [`m:num`; `K:real`; `f:complex->complex`; `e:real`; `a:num->complex`;
    `t:real`; `L:real`]) THEN
  ASM_REWRITE_TAC[] THEN ABBREV_TAC `d = &2 / log L` THEN
  SUBGOAL_THEN `&0 < d` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN MATCH_MP_TAC REAL_LT_DIV THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `rho:num->complex`
   (CONJUNCTS_THEN2 (LABEL_TAC "r1") (MP_TAC o CONJUNCT2 o CONJUNCT2)))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC `Cx(&1 / &2) + ii * Cx t`)
   (LABEL_TAC "sum" o CONJUNCT2)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[COMPLEX_RING `(a + b) - (c + b):complex = a - c`;
                GSYM CX_SUB; COMPLEX_NORM_CX] THEN
    REAL_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `{i | 1 <= i /\ i <= n /\ rho i = Cx(&1 / &2) + ii * Cx t} =
    {i | i IN 1..n /\ (rho:num->complex) i = Cx(&1 / &2) + ii * Cx t}`
  SUBST1_TAC THENL [REWRITE_TAC[IN_NUMSEG; CONJ_ASSOC]; ALL_TAC] THEN
  ABBREV_TAC
   `u = {i | i IN 1..n /\ (rho:num->complex) i = Cx(&1 / &2) + ii * Cx t}` THEN
  SUBGOAL_THEN `FINITE(u:num->bool) /\ u SUBSET 1..n` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN
    SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG; SUBSET_RESTRICT];
    ALL_TAC] THEN
  SUBGOAL_THEN `&(CARD(u:num->bool)) * inv d <= C * L` MP_TAC THENL
   [REMOVE_THEN "sum" MP_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `x <= y ==> y <= c ==> x <= c`) THEN
    TRANS_TAC REAL_LE_TRANS
     `sum u (\i. Re(inv((Cx(&1 / &2 + d) + ii * Cx t) -
                        (rho:num->complex) i)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_EQ_IMP_LE THEN ASM_SIMP_TAC[GSYM SUM_CONST] THEN
      MATCH_MP_TAC SUM_EQ THEN EXPAND_TAC "u" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `i:num` THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
      REWRITE_TAC[COMPLEX_RING `(a + b) - (c + b):complex = a - c`;
                  GSYM CX_SUB; REAL_ADD_SUB; GSYM CX_INV; RE_CX];
      MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG; IN_DIFF; IN_NUMSEG] THEN
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      REMOVE_THEN "r1" (MP_TAC o SPEC `i:num`) THEN
      ASM_REWRITE_TAC[RE_COMPLEX_INV_GE_0; RE_SUB; RE_ADD; RE_CX;
                      RE_MUL_II; IM_CX] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] REAL_LE_RMUL)) THEN
  DISCH_THEN(MP_TAC o SPEC `d:real`) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; GSYM REAL_MUL_ASSOC; REAL_MUL_LINV;
               REAL_LT_IMP_NZ; REAL_MUL_RID] THEN
  EXPAND_TAC "d" THEN REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The order of the L-function of a character c modulo q other than chi_0 q  *)
(* at 1/2 + i t, for every real t: it is at most                             *)
(* C log(q (|t| + 2)) / log log(q (|t| + 2)). The L-function is admissible   *)
(* with m = 2 and K = 11 q (GRH_LFUNCTION_ADMISSIBLE of                      *)
(* Extras/grh_character_sums.ml), its zeros in the half-plane Re s > 0 have  *)
(* the real part 1/2, and its logarithmic derivative is minus the Dirichlet  *)
(* series of c(n) Lambda(n) for Re s > 1 (GCS_LFUNCTION_HYPOTHESES): so      *)
(* LZG_ORDER_GENERAL applies, with a constant C0, and the order is the least *)
(* k such that the k-th derivative is not 0 (RVM_ORDER_ENTIRE of             *)
(* Extras/zero_counting.ml). Let x = log(q (|t| + 2)) and                    *)
(* L = 3 log(11 q (|t| + 2)) + 256. Then x > 1 and x / log x >= 1            *)
(* (LZG_LOG_LOG at |t| + 2), L - 256 is between 0 and 15 x and               *)
(* log L >= log x > 0 (LZG_LOG_SCALE), and log L >= log 2^8 = 8 log 2 >= 4   *)
(* (LOG_POW; LOG_2_BOUNDS of Examples/mangoldt.ml), so that                  *)
(* 2 / log L <= 1/2. Hence                                                   *)
(*   L / log L <= 15 x / log x + 256 / 4 <= 79 x / log x,                    *)
(* and C = 79 |C0| serves (REAL_LE_LMUL_ABS of ANT/algmisc.ml).              *)
(* ------------------------------------------------------------------------- *)

let GRH_LFUNCTION_ZERO_ORDER_LITTLEWOOD = prove
 (`?C. !q c t.
        dirichlet_character q c /\ ~(c = chi_0 q)
        ==> &(minimal k. ~(higher_complex_derivative k
                            (dirichlet_lfunction q c)
                            (Cx(&1 / &2) + ii * Cx t) = Cx(&0)))
            <= C * log(&q * (abs t + &2)) / log(log(&q * (abs t + &2)))`,
  X_CHOOSE_THEN `C0:real` (LABEL_TAC "G") LZG_ORDER_GENERAL THEN
  EXISTS_TAC `abs C0 * &79` THEN
  MAP_EVERY X_GEN_TAC [`q:num`; `c:num->complex`; `t:real`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`q:num`; `c:num->complex`] GCS_LFUNCTION_HYPOTHESES) THEN
  MP_TAC(SPECL [`q:num`; `c:num->complex`] GRH_LFUNCTION_ADMISSIBLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`q:num`; `c:num->complex`; `abs t + &2`] LZG_LOG_LOG) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [REAL_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`&q * (abs t + &2)`; `&256`] LZG_LOG_SCALE) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  ABBREV_TAC `x = log(&q * (abs t + &2))` THEN
  ABBREV_TAC `L = (&2 + &1) * log(&11 * &q * (abs t + &2)) + &256` THEN
  SUBGOAL_THEN `&4 <= log L /\ &0 <= L` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `log(&2 pow 8)` THEN CONJ_TAC THENL
     [SIMP_TAC[LOG_POW; REAL_ARITH `&0 < &2`] THEN
      MP_TAC LOG_2_BOUNDS THEN REAL_ARITH_TAC;
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REMOVE_THEN "G" (MP_TAC o SPECL
   [`2`; `&11 * &q`; `dirichlet_lfunction q c`; `&0`;
    `\n:num. c n * Cx(mangoldt n)`; `t:real`; `L:real`]) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RVM_ORDER_ENTIRE th]) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "L" THEN REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
      REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&4 <= y ==> &0 < y`] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `x <= y ==> a <= x ==> a <= y`) THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL_ABS THEN
  MP_TAC(SPECL [`L - &256`; `&15 * x`; `inv(log L)`; `inv(log x)`]
    REAL_LE_MUL2) THEN
  MP_TAC(SPECL [`&4`; `log L`] REAL_LE_INV2) THEN
  MP_TAC(SPECL [`log x`; `log L`] REAL_LE_INV2) THEN
  MP_TAC(SPECL [`L:real`; `log L`] REAL_LE_DIV) THEN
  ASM_REWRITE_TAC[REAL_LE_INV_EQ] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  UNDISCH_TAC `&1 <= x / log x` THEN REWRITE_TAC[real_div] THEN
  ASM_REAL_ARITH_TAC);;

prioritize_real();;
prioritize_num();;
