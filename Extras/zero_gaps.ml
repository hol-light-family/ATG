(* ========================================================================= *)
(* The gaps between the zeros of the Riemann zeta function, after            *)
(* Littlewood: the zeros in short intervals with the remainder               *)
(* O(log T / log log T), a zero in every interval (T, T + C / log log T],    *)
(* and the order of a zero.                                                  *)
(*                                                                           *)
(*   ZETA_ZEROS_SHORT_INTERVAL                                               *)
(*     |- ?C. !T h. &3 <= T /\ &0 <= h /\ h <= &1                            *)
(*                  ==> abs(sum {t | T < t /\ t <= T + h /\                  *)
(*                                   riemann_zeta(Cx(&1 / &2) + ii * Cx t) = *)
(*                                   Cx(&0)}                                 *)
(*                              (\t. &(minimal k.                            *)
(*                                       ~(higher_complex_derivative k       *)
(*                                           riemann_zeta                    *)
(*                                           (Cx(&1 / &2) + ii * Cx t) =     *)
(*                                         Cx(&0)))) -                       *)
(*                          h / (&2 * pi) * log T)                           *)
(*                      <= C * log T / log(log T)                            *)
(*   ZETA_ZERO_GAP_LITTLEWOOD                                                *)
(*     |- ?C. &3 <= C /\                                                     *)
(*            !T. C <= T                                                     *)
(*                ==> ?t. T < t /\ t <= T + C / log(log T) /\                *)
(*                        riemann_zeta(Cx(&1 / &2) + ii * Cx t) = Cx(&0)     *)
(*   ZETA_ZERO_ORDER_LITTLEWOOD                                              *)
(*     |- ?C. !t. &3 <= t                                                    *)
(*                ==> &(minimal k.                                           *)
(*                        ~(higher_complex_derivative k riemann_zeta         *)
(*                            (Cx(&1 / &2) + ii * Cx t) = Cx(&0)))           *)
(*                    <= C * log t / log(log t)                              *)
(*                                                                           *)
(* In the usual notation. As in Extras/zero_ordinates.ml, the real numbers t *)
(* with zeta(1/2 + i t) = 0 are called ordinates, and the order of zeta at   *)
(* 1/2 + i t is written out in the statements as the least k such that the   *)
(* k-th derivative of zeta at 1/2 + i t is not 0: at an ordinate it is the   *)
(* order of the zero, and it is 0 for every other t. There are constants C   *)
(* such that                                                                 *)
(*   the number of the zeros with ordinate in (T, T + h], a zero of order m  *)
(*     counted m times, differs from (h / 2 pi) log T by at most             *)
(*     C log T / log log T, for T >= 3 and 0 <= h <= 1;                      *)
(*   every interval (T, T + C / log log T] with T >= C contains an ordinate  *)
(*     (one constant C serves as the threshold and in the length);           *)
(*   the order of zeta at 1/2 + i t is at most C log t / log log t, for      *)
(*     t >= 3.                                                               *)
(* The second statement says that the gaps between consecutive ordinates     *)
(* tend to 0: after an ordinate gamma >= C the next ordinate is at most      *)
(* gamma + C / log log gamma. The third bounds the order of every zero       *)
(* 1/2 + i t with t >= 3.                                                    *)
(*                                                                           *)
(* The remainder O(log T / log log T) in the formula of Riemann and von      *)
(* Mangoldt is a theorem of J. E. Littlewood under the Riemann hypothesis    *)
(* ("On the zeros of the Riemann zeta-function", Proceedings of the          *)
(* Cambridge Philosophical Society 22, 1924), and the three statements are   *)
(* its classical consequences: see E. C. Titchmarsh, The theory of the       *)
(* Riemann zeta-function, chapter XIV, and H. L. Montgomery and R. C.        *)
(* Vaughan, Multiplicative number theory I, chapter 13. The constants C are  *)
(* only said to exist. Without the hypothesis Littlewood proved that the     *)
(* gaps tend to 0, with log log log T in the place of log log T (Titchmarsh, *)
(* chapter IX); that theorem is not proved here. The three statements for    *)
(* the zeros of the L-functions of the Dirichlet characters are in           *)
(* Extras/lfunction_zero_gaps.ml.                                            *)
(*                                                                           *)
(* The Riemann hypothesis is a theorem of this repository                    *)
(* (RH_MAIN_RIEMANN_HYPOTHESIS, RH/riemann_hypothesis.ml), so the statements *)
(* have no hypothesis. They are about the zeros on the critical line, which  *)
(* by that theorem are all the zeros of zeta in the critical strip, and      *)
(* they are derived from the formula for these zeros with Littlewood's       *)
(* remainder, RIEMANN_VON_MANGOLDT_LITTLEWOOD_LINE of                        *)
(* Extras/zero_counting_littlewood.ml. In the statements:                    *)
(*                                                                           *)
(* - riemann_zeta is the zeta function of HOL Light (Multivariate/zeta.ml),  *)
(*   Cx embeds the real numbers in the complex numbers and ii is the         *)
(*   imaginary unit; minimal k. P k is the least natural number k with P k,  *)
(*   and higher_complex_derivative k f z is the k-th derivative of f at z.   *)
(* - The set of the first statement is finite (ZETA_ZERO_ORDINATES_FINITE    *)
(*   of Extras/zero_ordinates.ml), so that the sum is the sum of the orders  *)
(*   over the ordinates in (T, T + h].                                       *)
(* - log is the natural logarithm. The condition T >= 3 makes log log T      *)
(*   positive (log log 3 is about 0.094), and in the second statement the    *)
(*   conjunct 3 <= C says that log log T is positive for all T >= C.         *)
(*                                                                           *)
(* The proofs, in the order of the file. All of them are real analysis on    *)
(* RIEMANN_VON_MANGOLDT_LITTLEWOOD_LINE. Let N(T) be the sum of the orders   *)
(* over the ordinates in (0, T],                                             *)
(*   F(T) = (T / 2 pi) log(T / 2 pi) - T / 2 pi   and                        *)
(*   phi(T) = log T / log log T.                                             *)
(* Then |N(T) - F(T)| <= A phi(T) for T >= 3, with a constant A.             *)
(*                                                                           *)
(* The logarithms. Let t >= 3. Then log t > 1 and log log t > 0              *)
(* (LWC_ZETA_HEIGHT of Extras/littlewood_critical_line.ml); phi(t) >= 1, as  *)
(* log u < u; log t >= 2 log 3 >= 2 if t >= 9, as log 3 > 1 (LOG_3_LOWER of  *)
(* Sieve/nt.ml of HOL Light); and log log t >= 1 if t >= 27, as then         *)
(* log t >= 3 log 3 >= 3 (ZETA_ZERO_LOG_LOG_BOUNDS). Let                     *)
(* 3 <= a <= b <= 2 a. Then phi(b) <= 2 phi(a), as log b <= 2 log a (for     *)
(* b <= a^2) and log log a <= log log b; and if a >= 9, then                 *)
(* phi(a) <= 2 phi(b), as log a >= 2, so that log b <= 2 log a <= (log a)^2  *)
(* and log log b <= 2 log log a (ZETA_ZERO_LOG_LOG_COMPARE; a logarithm is   *)
(* bounded by twice another one by VK_LOG_LE of                              *)
(* Extras/von_koch_contour.ml, both times).                                  *)
(*                                                                           *)
(* The window. This step is real analysis on two values of a count with a    *)
(* remainder, and it is made for a main term with two parameters             *)
(* (ZETA_ZERO_WINDOW_GENERAL), so that it serves the zeros of the Dirichlet  *)
(* L-functions as well (Extras/lfunction_zero_gaps.ml). Let p > 0, Q > 0,    *)
(*   M(T) = (T / p) log(Q T / 2 pi) - T / p,                                 *)
(* and let Q a >= 3 and a <= b <= 2 a. If two numbers na and nb differ from  *)
(* M(a) and M(b) by at most A phi(Q a) and A phi(Q b), then nb - na differs  *)
(* from M(b) - M(a) by at most |A| (phi(Q a) + phi(Q b)) <= 3 |A| phi(Q a).  *)
(* The function x log x - x lies above its tangents                          *)
(* (ZETA_ZERO_MAIN_TERM_STEP of Extras/zero_ordinates.ml), here at the       *)
(* points a and b:                                                           *)
(*   ((b - a) / p) log(Q a / 2 pi) <= M(b) - M(a)                            *)
(*                                 <= ((b - a) / p) log(Q b / 2 pi),         *)
(* and log(Q b / 2 pi) <= log(Q a), as b <= 2 a <= 2 pi a. So                *)
(*   ((b - a) / p) (log(Q a) - log 2 pi) - 3 |A| phi(Q a)                    *)
(*     <= nb - na <= ((b - a) / p) log(Q a) + 3 |A| phi(Q a).                *)
(* For zeta, p = 2 pi and Q = 1: then M = F, and for 3 <= a <= b <= 2 a the  *)
(* sum of the orders over the ordinates in (a, b] is N(b) - N(a)             *)
(* (ZETA_ZERO_COUNT_WINDOW of Extras/zero_ordinates.ml). So with B = 3 |A|   *)
(*   ((b - a) / 2 pi) (log a - log 2 pi) - B phi(a)                          *)
(*     <= N(b) - N(a) <= ((b - a) / 2 pi) log a + B phi(a)                   *)
(* (ZETA_ZERO_WINDOW_BOUNDS).                                                *)
(*                                                                           *)
(* The short interval. For a = T and b = T + h with 0 <= h <= 1 the two      *)
(* bounds of the window differ from (h / 2 pi) log T by at most              *)
(* (h / 2 pi) log 2 pi + B phi(T) <= 1 + B phi(T), as log 2 pi < 2 pi; and   *)
(* 1 <= phi(T). So C = B + 1 serves.                                         *)
(*                                                                           *)
(* The gap. Let C = 16 B + 64, T >= C and h = C / log log T. Then            *)
(* log log T >= 1, so that 0 < h <= C <= T, and for the window (T, T + h]    *)
(*   N(T + h) - N(T) >= (h / 2 pi) (log T - log 2 pi) - B phi(T).            *)
(* As T >= 64, 2 log 2 pi <= log T (ZETA_ZERO_GAP_LOG_BOUNDS of              *)
(* Extras/zero_ordinates.ml), and 2 pi <= 8. So                              *)
(*   (h / 2 pi) (log T - log 2 pi) >= (h / 8) (log T) / 2 = (C / 16) phi(T)  *)
(* and N(T + h) - N(T) >= (C / 16 - B) phi(T) = 4 phi(T) > 0, while a sum    *)
(* over an empty set of ordinates is 0.                                      *)
(*                                                                           *)
(* The order. Where zeta(1/2 + i t) is not 0, the order written out is 0     *)
(* (MINIMAL_UBOUND). Let t >= 3 be an ordinate. For 0 <= a < t the order of  *)
(* the zero is one of the terms of the sum over the ordinates in (a, t],     *)
(* and no term is negative: so it is at most that sum                        *)
(* (ZETA_ZERO_COUNT_TERM, stated for an arbitrary summand without negative   *)
(* values; SUM_POS_BOUND). If t <= 10, take a = 0: the order is at most      *)
(* N(t) <= F(t) + |A| phi(t), and F(t) <= 0, because x = t / 2 pi <= 2 and   *)
(* so log x <= x - 1 <= 1. If t > 10, take a = t - 1 / log t: then           *)
(* 9 <= a < t <= 2 a, and by the window the order is at most                 *)
(*   ((t - a) / 2 pi) log a + B phi(a) <= 1 / (2 pi) + 2 B phi(t),           *)
(* as (t - a) log a <= (1 / log t) log t = 1. So C = |A| + 2 B + 1 serves,   *)
(* as phi(t) >= 1.                                                           *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   ZETA_ZERO_LOG_LOG_BOUNDS      for t >= 3: log t > 1, log log t > 0 and  *)
(*                                 log t / log log t >= 1; log t >= 2 for    *)
(*                                 t >= 9; log log t >= 1 for t >= 27        *)
(*   ZETA_ZERO_LOG_LOG_COMPARE     log t / log log t at two heights a and b  *)
(*                                 with 3 <= a <= b <= 2 a                   *)
(*   ZETA_ZERO_WINDOW_GENERAL      two values of a count with the remainder  *)
(*                                 A log(Q T) / log log(Q T), at a and b     *)
(*                                 with Q a >= 3 and a <= b <= 2 a           *)
(*   ZETA_ZERO_WINDOW_BOUNDS       the zeros with ordinate in (a, b], for    *)
(*                                 3 <= a <= b <= 2 a                        *)
(*   ZETA_ZERO_COUNT_TERM          a term of a sum over the ordinates in     *)
(*                                 (a, b] of a function without negative     *)
(*                                 values is at most the sum                 *)
(*                                                                           *)
(* Needs: Extras/zero_counting_littlewood.ml                                 *)
(* (RIEMANN_VON_MANGOLDT_LITTLEWOOD_LINE),                                   *)
(* Extras/littlewood_critical_line.ml (LWC_ZETA_HEIGHT),                     *)
(* Extras/zero_ordinates.ml (ZETA_ZERO_ORDINATES_FINITE,                     *)
(* ZETA_ZERO_COUNT_WINDOW, ZETA_ZERO_MAIN_TERM_STEP,                         *)
(* ZETA_ZERO_GAP_LOG_BOUNDS) and Extras/von_koch_contour.ml (VK_LOG_LE). Of  *)
(* HOL Light, all in that load: ANT/algmisc.ml (REAL_LE_LMUL_ABS),           *)
(* Sieve/nt.ml (LOG_3_LOWER), Multivariate/transcendentals.ml (log with      *)
(* LOG_MONO_LE_IMP, LOG_LT_X, LOG_LE_STRONG, LOG_POW, LOG_MUL and LOG_DIV;   *)
(* PI_APPROX_32) and the core (SUM_POS_BOUND, SUM_CLAUSES, MINIMAL_UBOUND,   *)
(* RAT_LEMMA4, REAL_LE_MUL2).                                                *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/zero_counting_littlewood.ml";;
type_invention_error := false;;
needs "Extras/littlewood_critical_line.ml";;
type_invention_error := false;;
needs "Extras/zero_ordinates.ml";;
type_invention_error := false;;
needs "Extras/von_koch_contour.ml";;
type_invention_error := false;;
needs "ANT/algmisc.ml";;
type_invention_error := false;;
needs "Sieve/nt.ml";;
type_invention_error := false;;
needs "Multivariate/transcendentals.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The logarithms of a height t >= 3. That log t > 1 and log log t > 0 is    *)
(* LWC_ZETA_HEIGHT of Extras/littlewood_critical_line.ml, where the height   *)
(* is |t|. As log log t < log t (LOG_LT_X), log t / log log t >= 1. If       *)
(* t >= 9 = 3^2, then log t >= 2 log 3 >= 2 (LOG_POW; LOG_3_LOWER of         *)
(* Sieve/nt.ml: log 3 > 1); and if t >= 27 = 3^3, then                       *)
(* log t >= 3 log 3 >= 3 and log log t >= log 3 >= 1.                        *)
(* ------------------------------------------------------------------------- *)

let ZETA_ZERO_LOG_LOG_BOUNDS = prove
 (`!t. &3 <= t
       ==> &1 < log t /\ &0 < log(log t) /\ &1 <= log t / log(log t) /\
           (&9 <= t ==> &2 <= log t) /\ (&27 <= t ==> &1 <= log(log t))`,
  GEN_TAC THEN DISCH_TAC THEN MP_TAC(SPEC `t:real` LWC_ZETA_HEIGHT) THEN
  ASM_SIMP_TAC[REAL_ARITH `&3 <= t ==> abs t = t`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LOG_LT_X; REAL_LE_RDIV_EQ; REAL_MUL_LID; REAL_LT_IMP_LE;
               REAL_ARITH `&1 < x ==> &0 < x`] THEN
  CONJ_TAC THEN DISCH_TAC THENL
   [MP_TAC(SPECL [`&3 pow 2`; `t:real`] LOG_MONO_LE_IMP);
    MP_TAC(SPECL [`&3 pow 3`; `t:real`] LOG_MONO_LE_IMP)] THEN
  SIMP_TAC[LOG_POW; REAL_ARITH `&0 < &3`] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  MP_TAC(SPECL [`&3`; `log t`] LOG_MONO_LE_IMP) THEN MP_TAC LOG_3_LOWER THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The quotient log t / log log t at two heights 3 <= a <= b <= 2 a. First,  *)
(* log a <= log b <= 2 log a, as b <= 2 a <= a^2 (VK_LOG_LE of               *)
(* Extras/von_koch_contour.ml with the exponent 2), and                      *)
(* 0 < log log a <= log log b: so, with the denominators multiplied out      *)
(* (RAT_LEMMA4), log b / log log b <= 2 log a / log log a. Second, let       *)
(* a >= 9. Then log a >= 2 (ZETA_ZERO_LOG_LOG_BOUNDS), so that               *)
(* log b <= 2 log a <= (log a)^2 and log log b <= 2 log log a (VK_LOG_LE     *)
(* again), and log a / log log a <= 2 log b / log log b. (This second        *)
(* inequality is the case of LOG_POW_RATIO_MONO of Sieve/bilinear.ml of HOL  *)
(* Light with the exponent 1, at x = log a and y = log b, and                *)
(* X_DIV_LOG_MONO of Sieve/chen_sb.ml says that u / log u increases for      *)
(* u >= e. The load of this file reads neither of these files, and the       *)
(* step is made here: it is one use of REAL_LE_MUL2.)                        *)
(* ------------------------------------------------------------------------- *)

let ZETA_ZERO_LOG_LOG_COMPARE = prove
 (`!a b. &3 <= a /\ a <= b /\ b <= &2 * a
         ==> log b / log(log b) <= &2 * log a / log(log a) /\
             (&9 <= a ==> log a / log(log a) <= &2 * log b / log(log b))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `&1 < log a /\ &0 < log(log a) /\ &0 < log(log b) /\
    log a <= log b /\ log(log a) <= log(log b) /\
    (&9 <= a ==> &2 <= log a)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ZETA_ZERO_LOG_LOG_BOUNDS; LOG_MONO_LE_IMP]; ALL_TAC] THEN
  MP_TAC(SPECL [`2`; `a:real`; `b:real`] VK_LOG_LE) THEN ANTS_TAC THENL
   [REWRITE_TAC[REAL_POW_2] THEN
    MP_TAC(SPECL [`a - &2`; `a:real`] REAL_LE_MUL) THEN ASM_REAL_ARITH_TAC;
    DISCH_TAC] THEN
  REWRITE_TAC[REAL_ARITH `&2 * x / y = (&2 * x) / y`] THEN
  ASM_SIMP_TAC[RAT_LEMMA4] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(SPECL [`2`; `log a`; `log b`] VK_LOG_LE) THEN ANTS_TAC THENL
   [REWRITE_TAC[REAL_POW_2] THEN
    MP_TAC(SPECL [`log a - &2`; `log a`] REAL_LE_MUL) THEN
    ASM_REAL_ARITH_TAC;
    DISCH_TAC] THEN
  MP_TAC(SPECL [`log a`; `log b`; `log(log b)`; `&2 * log(log a)`]
    REAL_LE_MUL2) THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Two values of a count with a remainder, for a main term with two          *)
(* parameters: let p > 0, Q > 0,                                             *)
(*   M(T) = (T / p) log(Q T / 2 pi) - T / p   and                            *)
(*   phi(T) = log T / log log T,                                             *)
(* and let Q a >= 3 and a <= b <= 2 a. If the numbers na and nb differ from  *)
(* M(a) and M(b) by at most A phi(Q a) and A phi(Q b), then                  *)
(*   ((b - a) / p) (log(Q a) - log 2 pi) - 3 |A| phi(Q a) <= nb - na         *)
(*     <= ((b - a) / p) log(Q a) + 3 |A| phi(Q a).                           *)
(* For zeta, p = 2 pi and Q = 1; the zeros of the L-function of a character  *)
(* modulo q are counted with p = pi and Q = q                                *)
(* (Extras/lfunction_zero_gaps.ml).                                          *)
(*                                                                           *)
(* The two remainders are together at most 3 |A| phi(Q a), as                *)
(* phi(Q b) <= 2 phi(Q a) (ZETA_ZERO_LOG_LOG_COMPARE; REAL_LE_LMUL_ABS of    *)
(* ANT/algmisc.ml). With log(Q T / 2 pi) = log Q + log T - log 2 pi          *)
(* (LOG_MUL, LOG_DIV),                                                       *)
(*   p (M(b) - M(a)) = (b log b - b) - (a log a - a)                         *)
(*                     + (b - a) (log Q - log 2 pi).                         *)
(* By ZETA_ZERO_MAIN_TERM_STEP of Extras/zero_ordinates.ml at x = a and      *)
(* y = b, and with x and y exchanged,                                        *)
(*   (b - a) log a <= (b log b - b) - (a log a - a) <= (b - a) log b,        *)
(* and log b <= log a + log 2 pi, because b <= 2 a <= 2 pi a.                *)
(* ------------------------------------------------------------------------- *)

let ZETA_ZERO_WINDOW_GENERAL = prove
 (`!p Q A a b na nb.
        &0 < p /\ &0 < Q /\ &3 <= Q * a /\ a <= b /\ b <= &2 * a /\
        abs(na - (a / p * log(Q * a / (&2 * pi)) - a / p))
        <= A * log(Q * a) / log(log(Q * a)) /\
        abs(nb - (b / p * log(Q * b / (&2 * pi)) - b / p))
        <= A * log(Q * b) / log(log(Q * b))
        ==> (b - a) / p * (log(Q * a) - log(&2 * pi)) -
            &3 * abs A * log(Q * a) / log(log(Q * a)) <= nb - na /\
            nb - na
            <= (b - a) / p * log(Q * a) +
               &3 * abs A * log(Q * a) / log(log(Q * a))`,
  REWRITE_TAC[IMP_CONJ] THEN REPEAT GEN_TAC THEN REPLICATE_TAC 5 DISCH_TAC THEN
  SUBGOAL_THEN `&0 < a /\ &0 < b` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`Q:real`; `--a`] REAL_LE_MUL) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Q * a <= Q * b /\ Q * b <= &2 * Q * a /\ &3 <= Q * b`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`Q:real`; `a:real`; `b:real`] REAL_LE_LMUL) THEN
    MP_TAC(SPECL [`Q:real`; `b:real`; `&2 * a`] REAL_LE_LMUL) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= log(Q * a) / log(log(Q * a)) /\
    &0 <= log(Q * b) / log(log(Q * b)) /\
    log(Q * b) / log(log(Q * b)) <= &2 * log(Q * a) / log(log(Q * a))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`Q * a`; `Q * b`] ZETA_ZERO_LOG_LOG_COMPARE) THEN
    MP_TAC(SPEC `Q * a` ZETA_ZERO_LOG_LOG_BOUNDS) THEN
    MP_TAC(SPEC `Q * b` ZETA_ZERO_LOG_LOG_BOUNDS) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `fa = log(Q * a) / log(log(Q * a))` THEN
  ABBREV_TAC `fb = log(Q * b) / log(log(Q * b))` THEN
  SUBGOAL_THEN `&0 < &2 * pi /\ &2 <= &2 * pi` STRIP_ASSUME_TAC THENL
   [MP_TAC PI_APPROX_32 THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `r = &2 * pi` THEN
  SUBGOAL_THEN
   `log(Q * a / r) = log Q + log a - log r /\
    log(Q * b / r) = log Q + log b - log r /\
    log(Q * a) = log Q + log a`
  (REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_SIMP_TAC[LOG_MUL; LOG_DIV; REAL_LT_DIV]; ALL_TAC] THEN
  SUBGOAL_THEN `log b - log r <= log a` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_LE_SUB_RADD] THEN ASM_SIMP_TAC[GSYM LOG_MUL] THEN
    MATCH_MP_TAC LOG_MONO_LE_IMP THEN
    MP_TAC(SPECL [`a:real`; `&2`; `r:real`] REAL_LE_LMUL) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`(b - a) * inv p`; `log b - log r`; `log a`] REAL_LE_LMUL) THEN
  MP_TAC(SPECL [`inv p`; `(b - a) * log a`;
                `(b * log b - b) - (a * log a - a)`] REAL_LE_LMUL) THEN
  MP_TAC(SPECL [`inv p`; `(a - b) * log b`;
                `(a * log a - a) - (b * log b - b)`] REAL_LE_LMUL) THEN
  MP_TAC(SPECL [`A:real`; `fa:real`; `fa:real`] REAL_LE_LMUL_ABS) THEN
  MP_TAC(SPECL [`A:real`; `fb:real`; `&2 * fa`] REAL_LE_LMUL_ABS) THEN
  ASM_SIMP_TAC[ZETA_ZERO_MAIN_TERM_STEP; REAL_LE_INV_EQ; REAL_LT_IMP_LE;
               REAL_LE_MUL; REAL_SUB_LE; REAL_LE_REFL] THEN
  REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The zeros with ordinate in (a, b], counted with their orders, for         *)
(* 3 <= a <= b <= 2 a. Let A be a constant of                                *)
(* RIEMANN_VON_MANGOLDT_LITTLEWOOD_LINE,                                     *)
(* F(T) = (T / 2 pi) log(T / 2 pi) - T / 2 pi and                            *)
(* phi(T) = log T / log log T. The sum is N(b) - N(a)                        *)
(* (ZETA_ZERO_COUNT_WINDOW), where |N(a) - F(a)| <= A phi(a) and             *)
(* |N(b) - F(b)| <= A phi(b): this is ZETA_ZERO_WINDOW_GENERAL with          *)
(* p = 2 pi and Q = 1. So B = 3 |A| serves.                                  *)
(* ------------------------------------------------------------------------- *)

let ZETA_ZERO_WINDOW_BOUNDS = prove
 (`?B. &0 <= B /\
       !a b. &3 <= a /\ a <= b /\ b <= &2 * a
             ==> (b - a) / (&2 * pi) * (log a - log(&2 * pi)) -
                 B * log a / log(log a)
                 <= sum {t | a < t /\ t <= b /\
                             riemann_zeta(Cx(&1 / &2) + ii * Cx t) = Cx(&0)}
                        (\t. &(minimal k. ~(higher_complex_derivative k
                                              riemann_zeta
                                              (Cx(&1 / &2) + ii * Cx t) =
                                            Cx(&0)))) /\
                 sum {t | a < t /\ t <= b /\
                          riemann_zeta(Cx(&1 / &2) + ii * Cx t) = Cx(&0)}
                     (\t. &(minimal k. ~(higher_complex_derivative k
                                           riemann_zeta
                                           (Cx(&1 / &2) + ii * Cx t) =
                                         Cx(&0))))
                 <= (b - a) / (&2 * pi) * log a + B * log a / log(log a)`,
  X_CHOOSE_TAC `A:real` RIEMANN_VON_MANGOLDT_LITTLEWOOD_LINE THEN
  EXISTS_TAC `&3 * abs A` THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:real`; `b:real`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\t. &(minimal k. ~(higher_complex_derivative k riemann_zeta
                          (Cx(&1 / &2) + ii * Cx t) = Cx(&0)))`;
    `a:real`; `b:real`] ZETA_ZERO_COUNT_WINDOW) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC(REWRITE_RULE[REAL_MUL_LID]
   (SPECL [`&2 * pi`; `&1`] ZETA_ZERO_WINDOW_GENERAL)) THEN
  ASM_REWRITE_TAC[REAL_LT_01] THEN
  CONJ_TAC THENL [MP_TAC PI_POS THEN REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The zeros with ordinate in (T, T + h] for T >= 3 and 0 <= h <= 1. Let B   *)
(* be a constant of ZETA_ZERO_WINDOW_BOUNDS. At a = T and b = T + h <= 2 T   *)
(* the sum lies between (h / 2 pi) (log T - log 2 pi) - B phi(T) and         *)
(* (h / 2 pi) log T + B phi(T), where phi(T) = log T / log log T. Here       *)
(* (h / 2 pi) log 2 pi <= (h / 2 pi) 2 pi = h <= 1 (LOG_LT_X), and           *)
(* 1 <= phi(T) (ZETA_ZERO_LOG_LOG_BOUNDS). So C = B + 1 serves.              *)
(* ------------------------------------------------------------------------- *)

let ZETA_ZEROS_SHORT_INTERVAL = prove
 (`?C. !T h. &3 <= T /\ &0 <= h /\ h <= &1
             ==> abs(sum {t | T < t /\ t <= T + h /\
                              riemann_zeta(Cx(&1 / &2) + ii * Cx t) = Cx(&0)}
                         (\t. &(minimal k.
                                  ~(higher_complex_derivative k riemann_zeta
                                      (Cx(&1 / &2) + ii * Cx t) = Cx(&0)))) -
                     h / (&2 * pi) * log T)
                 <= C * log T / log(log T)`,
  X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC ZETA_ZERO_WINDOW_BOUNDS THEN
  EXISTS_TAC `B + &1` THEN MAP_EVERY X_GEN_TAC [`b:real`; `h:real`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`b:real`; `b + h`]) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REWRITE_TAC[REAL_ADD_SUB]] THEN
  SUBGOAL_THEN `&0 < &2 * pi` ASSUME_TAC THENL
   [MP_TAC PI_POS THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `h / (&2 * pi) * log(&2 * pi) <= h` MP_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `h / (&2 * pi) * &2 * pi` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE; LOG_LT_X];
      ASM_SIMP_TAC[REAL_DIV_RMUL; REAL_LT_IMP_NZ; REAL_LE_REFL]];
    ALL_TAC] THEN
  MP_TAC(SPEC `b:real` ZETA_ZERO_LOG_LOG_BOUNDS) THEN
  ASM_REWRITE_TAC[real_div] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A zero in every interval (T, T + C / log log T] with T >= C. Let B be a   *)
(* constant of ZETA_ZERO_WINDOW_BOUNDS, C = 16 B + 64, T >= C and            *)
(* h = C / log log T. As T >= 27, log log T >= 1                             *)
(* (ZETA_ZERO_LOG_LOG_BOUNDS), so that 0 < h <= C <= T, and the lemma        *)
(* applies at a = T and b = T + h: the sum of the orders over the ordinates  *)
(* in (T, T + h] is at least (h / 2 pi) (log T - log 2 pi) - B phi(T),       *)
(* where phi(T) = log T / log log T >= 1. As T >= 64,                        *)
(* log T - log 2 pi >= (log T) / 2 (ZETA_ZERO_GAP_LOG_BOUNDS of              *)
(* Extras/zero_ordinates.ml), and h / 2 pi >= h / 8. So                      *)
(*   (h / 2 pi) (log T - log 2 pi) >= (h / 8) (log T) / 2 = (C / 16) phi(T)  *)
(* and the sum is at least (C / 16 - B) phi(T) = 4 phi(T) > 0. It would be   *)
(* 0 if there were no ordinate in the interval.                              *)
(* ------------------------------------------------------------------------- *)

let ZETA_ZERO_GAP_LITTLEWOOD = prove
 (`?C. &3 <= C /\
       !T. C <= T
           ==> ?t. T < t /\ t <= T + C / log(log T) /\
                   riemann_zeta(Cx(&1 / &2) + ii * Cx t) = Cx(&0)`,
  X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC ZETA_ZERO_WINDOW_BOUNDS THEN
  EXISTS_TAC `&16 * B + &64` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `b:real` THEN DISCH_TAC THEN
  ABBREV_TAC `c = &16 * B + &64` THEN
  MP_TAC(SPEC `b:real` ZETA_ZERO_LOG_LOG_BOUNDS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `&1 <= log(log b)` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < c / log(log b) /\ c / log(log b) <= b`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
      MP_TAC(SPECL [`b:real`; `&1`; `log(log b)`] REAL_LE_LMUL) THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `h = c / log(log b)` THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`b:real`; `b + h`]) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REWRITE_TAC[REAL_ADD_SUB]] THEN
  ASM_CASES_TAC
   `{t | b < t /\ t <= b + h /\
         riemann_zeta(Cx(&1 / &2) + ii * Cx t) = Cx(&0)} = {}`
  THENL
   [ALL_TAC;
    DISCH_THEN(K ALL_TAC) THEN POP_ASSUM MP_TAC THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM]] THEN
  ASM_REWRITE_TAC[SUM_CLAUSES] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  MATCH_MP_TAC(TAUT `~p ==> p ==> q`) THEN REWRITE_TAC[REAL_NOT_LE] THEN
  SUBGOAL_THEN `&0 < pi /\ pi <= &4` STRIP_ASSUME_TAC THENL
   [MP_TAC PI_APPROX_32 THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`b:real`; `&0`] ZETA_ZERO_GAP_LOG_BOUNDS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`h / &8`; `h / (&2 * pi)`; `log b / &2`;
                `log b - log(&2 * pi)`] REAL_LE_MUL2) THEN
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
  UNDISCH_TAC `&1 <= log b / log(log b)` THEN
  MAP_EVERY EXPAND_TAC ["h"; "c"] THEN REWRITE_TAC[real_div] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A term of a sum over the ordinates, for an arbitrary summand f without    *)
(* negative values: if b is an ordinate and 0 <= a < b, then f(b) is at      *)
(* most the sum of f over the ordinates in (a, b]. For these are finitely    *)
(* many (ZETA_ZERO_ORDINATES_FINITE: they lie in (0, b]), b is one of them,  *)
(* and a term of a finite sum of numbers that are not negative is at most    *)
(* the sum (SUM_POS_BOUND).                                                  *)
(* ------------------------------------------------------------------------- *)

let ZETA_ZERO_COUNT_TERM = prove
 (`!f a b. (!t. &0 <= f t) /\ &0 <= a /\ a < b /\
           riemann_zeta(Cx(&1 / &2) + ii * Cx b) = Cx(&0)
           ==> f b <= sum {t | a < t /\ t <= b /\
                               riemann_zeta(Cx(&1 / &2) + ii * Cx t) =
                               Cx(&0)}
                          f`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(MESON[SUM_POS_BOUND; REAL_LE_REFL]
   `FINITE s /\ (!x:real. x IN s ==> &0 <= f x) /\ x IN s
    ==> f x <= sum s f`) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; REAL_LE_REFL] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{t | &0 < t /\ t <= b /\
         riemann_zeta(Cx(&1 / &2) + ii * Cx t) = Cx(&0)}` THEN
  REWRITE_TAC[ZETA_ZERO_ORDINATES_FINITE; SUBSET; IN_ELIM_THM] THEN
  GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The order of zeta at 1/2 + i t is at most C log t / log log t, for        *)
(* t >= 3. Let A be a constant of RIEMANN_VON_MANGOLDT_LITTLEWOOD_LINE, B    *)
(* one of ZETA_ZERO_WINDOW_BOUNDS, C = |A| + 2 B + 1, and                    *)
(* phi(t) = log t / log log t >= 1. If zeta(1/2 + i t) is not 0, the least   *)
(* k such that the k-th derivative is not 0 is 0 (MINIMAL_UBOUND). Let t be  *)
(* an ordinate: its order is at most the sum of the orders over the          *)
(* ordinates in (a, t], for every a with 0 <= a < t (ZETA_ZERO_COUNT_TERM).  *)
(* If t <= 10, take a = 0: the sum is N(t) <= F(t) + |A| phi(t) with         *)
(* F(t) = x log x - x at x = t / 2 pi; and x <= 2, so that                   *)
(* log x <= x - 1 <= 1 (LOG_LE_STRONG) and F(t) <= 0. If t > 10, take        *)
(* a = t - h with h = 1 / log t, 0 < h < 1: then 9 <= a < t <= 2 a, the sum  *)
(* is at most (h / 2 pi) log a + B phi(a) (ZETA_ZERO_WINDOW_BOUNDS), where   *)
(* (h / 2 pi) log a <= (h / 2 pi) log t = 1 / (2 pi) <= 1 and                *)
(* phi(a) <= 2 phi(t) (ZETA_ZERO_LOG_LOG_COMPARE).                           *)
(* ------------------------------------------------------------------------- *)

let ZETA_ZERO_ORDER_LITTLEWOOD = prove
 (`?C. !t. &3 <= t
           ==> &(minimal k.
                   ~(higher_complex_derivative k riemann_zeta
                       (Cx(&1 / &2) + ii * Cx t) = Cx(&0)))
               <= C * log t / log(log t)`,
  X_CHOOSE_THEN `A:real` (LABEL_TAC "rvm")
    RIEMANN_VON_MANGOLDT_LITTLEWOOD_LINE THEN
  X_CHOOSE_THEN `B:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "win"))
    ZETA_ZERO_WINDOW_BOUNDS THEN
  EXISTS_TAC `abs A + &2 * B + &1` THEN X_GEN_TAC `b:real` THEN DISCH_TAC THEN
  MP_TAC(SPEC `b:real` ZETA_ZERO_LOG_LOG_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`abs A`; `log b / log(log b)`] REAL_LE_MUL) THEN
  MP_TAC(SPECL [`B:real`; `log b / log(log b)`] REAL_LE_MUL) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  ASM_CASES_TAC `riemann_zeta(Cx(&1 / &2) + ii * Cx b) = Cx(&0)` THENL
   [ALL_TAC;
    SUBGOAL_THEN
     `(minimal k. ~(higher_complex_derivative k riemann_zeta
                      (Cx(&1 / &2) + ii * Cx b) = Cx(&0))) = 0`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(ARITH_RULE `n <= 0 ==> n = 0`) THEN
      MATCH_MP_TAC MINIMAL_UBOUND THEN
      ASM_REWRITE_TAC[higher_complex_derivative];
      ASM_REAL_ARITH_TAC]] THEN
  MP_TAC(ISPEC
   `\t. &(minimal k. ~(higher_complex_derivative k riemann_zeta
                         (Cx(&1 / &2) + ii * Cx t) = Cx(&0)))`
   ZETA_ZERO_COUNT_TERM) THEN
  REWRITE_TAC[REAL_POS] THEN DISCH_THEN(LABEL_TAC "term") THEN
  SUBGOAL_THEN `&0 < &2 * pi /\ &6 <= &2 * pi` STRIP_ASSUME_TAC THENL
   [MP_TAC PI_APPROX_32 THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `b <= &10` THENL
   [REMOVE_THEN "term" (MP_TAC o SPECL [`&0`; `b:real`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REMOVE_THEN "rvm" (MP_TAC o SPEC `b:real`) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`A:real`; `log b / log(log b)`; `log b / log(log b)`]
      REAL_LE_LMUL_ABS) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`b / (&2 * pi)`; `log(b / (&2 * pi))`; `&1`]
      REAL_LE_LMUL) THEN
    ANTS_TAC THENL
     [SUBGOAL_THEN `&0 < b / (&2 * pi) /\ b / (&2 * pi) <= &2`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LT_DIV; ALL_TAC] THEN
        ASM_REAL_ARITH_TAC;
        MP_TAC(SPEC `b / (&2 * pi) - &1` LOG_LE_STRONG) THEN
        REWRITE_TAC[REAL_ARITH `&1 + (x - &1) = x`] THEN
        ASM_REAL_ARITH_TAC];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `h = inv(log b)` THEN
  SUBGOAL_THEN `&0 < h /\ h < &1` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN ASM_SIMP_TAC[REAL_INV_LT_1; REAL_LT_INV_EQ] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "term" (MP_TAC o SPECL [`b - h`; `b:real`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REMOVE_THEN "win" (MP_TAC o SPECL [`b - h`; `b:real`]) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REWRITE_TAC[REAL_SUB_SUB2]] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MP_TAC(SPECL [`b - h`; `b:real`] ZETA_ZERO_LOG_LOG_COMPARE) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(SPECL [`B:real`; `log(b - h) / log(log(b - h))`;
                `&2 * log b / log(log b)`] REAL_LE_LMUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `h / (&2 * pi) * log(b - h) <= &1` MP_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `h / (&2 * pi) * log b` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC];
      SUBGOAL_THEN `h / (&2 * pi) * log b = inv(&2 * pi)` SUBST1_TAC THENL
       [EXPAND_TAC "h" THEN UNDISCH_TAC `&1 < log b` THEN
        UNDISCH_TAC `&0 < &2 * pi` THEN CONV_TAC REAL_FIELD;
        MATCH_MP_TAC REAL_INV_LE_1 THEN ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

prioritize_real();;
prioritize_num();;
