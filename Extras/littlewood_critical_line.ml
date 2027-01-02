(* ========================================================================= *)
(* Littlewood's bounds near the critical line: by the Riemann hypothesis,    *)
(* log |zeta(s)| is O(log |t| / log log |t|) and zeta'/zeta(s) is O(log |t|) *)
(* for Re s >= 1/2 + 2 / log log |t|, and                                    *)
(* |zeta(s)| <= exp(C log |t| / log log |t|) on the critical line and in the *)
(* closed half-plane Re s >= 1/2.                                            *)
(*                                                                           *)
(*   LITTLEWOOD_ZETA_NEAR_LINE                                               *)
(*     |- ?C. !s. &3 <= abs(Im s) /\                                         *)
(*                &1 / &2 + &2 / log(log(abs(Im s))) <= Re s                 *)
(*                ==> exp(--(C * log(abs(Im s)) / log(log(abs(Im s)))))      *)
(*                    <= norm(riemann_zeta s) /\                             *)
(*                    norm(riemann_zeta s)                                   *)
(*                    <= exp(C * log(abs(Im s)) / log(log(abs(Im s))))       *)
(*   LITTLEWOOD_ZETA_LOGDERIV_NEAR_LINE                                      *)
(*     |- ?C. !s. &3 <= abs(Im s) /\                                         *)
(*                &1 / &2 + &2 / log(log(abs(Im s))) <= Re s                 *)
(*                ==> norm(complex_derivative riemann_zeta s /               *)
(*                         riemann_zeta s)                                   *)
(*                    <= C * log(abs(Im s))                                  *)
(*   LITTLEWOOD_ZETA_CRITICAL_LINE                                           *)
(*     |- ?C. !t. &3 <= abs t                                                *)
(*                ==> norm(riemann_zeta(Cx(&1 / &2) + ii * Cx t))            *)
(*                    <= exp(C * log(abs t) / log(log(abs t)))               *)
(*   LITTLEWOOD_ZETA_HALFPLANE                                               *)
(*     |- ?C. !s. &1 / &2 <= Re s /\ &3 <= abs(Im s)                         *)
(*                ==> norm(riemann_zeta s)                                   *)
(*                    <= exp(C * log(abs(Im s)) / log(log(abs(Im s))))       *)
(*                                                                           *)
(* In the usual notation, s = sigma + i t: there is a constant C such that   *)
(* for all real t with |t| >= 3 and all sigma >= 1/2 + 2 / log log |t|       *)
(*   exp(-C log |t| / log log |t|) <= |zeta(sigma + i t)|                    *)
(*                                 <= exp(C log |t| / log log |t|),          *)
(*   |zeta'/zeta(sigma + i t)| <= C log |t|,                                 *)
(* and there is a constant C such that for |t| >= 3 and all sigma >= 1/2     *)
(*   |zeta(sigma + i t)| <= exp(C log |t| / log log |t|),                    *)
(* in particular on the critical line. These are theorems of J. E.           *)
(* Littlewood under the Riemann hypothesis ("On the zeros of the Riemann     *)
(* zeta-function", Proceedings of the Cambridge Philosophical Society 22,    *)
(* 1924); see E. C. Titchmarsh, The theory of the Riemann zeta-function,     *)
(* chapter XIV, and H. L. Montgomery and R. C. Vaughan, Multiplicative       *)
(* number theory I, chapter 13. The Riemann hypothesis is a theorem of this  *)
(* repository (RH_MAIN_RIEMANN_HYPOTHESIS, RH/riemann_hypothesis.ml), so the *)
(* statements have no hypothesis: they are consequences of it. In them:      *)
(*                                                                           *)
(* - riemann_zeta is the zeta function of HOL Light (Multivariate/zeta.ml),  *)
(*   a function on the whole plane; t is a real number, Cx embeds the real   *)
(*   numbers in the complex numbers, ii is the imaginary unit, and           *)
(*   complex_derivative riemann_zeta s is zeta'(s).                          *)
(* - The condition |t| >= 3 makes log log |t| positive (log log 3 is about   *)
(*   0.094) and keeps s away from the pole of zeta at 1. The constants C     *)
(*   depend on nothing; they are only said to exist.                         *)
(* - The first two statements have no upper bound for Re s. Their condition  *)
(*   on Re s reaches into the critical strip only when log log |t| > 4, that *)
(*   is for |t| > exp(exp 4), which is about 5 10^23; for smaller |t| it     *)
(*   asks for Re s > 1. The first says that log |zeta(s)| is                 *)
(*   O(log |t| / log log |t|) there, without a logarithm of zeta in the      *)
(*   statement, and its lower bound says in particular that zeta has no zero *)
(*   there. (The imaginary part of the logarithm, the argument of zeta, is   *)
(*   the matter of Extras/zero_counting_littlewood.ml.)                      *)
(* - The last two sharpen LINDELOF_HYPOTHESIS and                            *)
(*   LINDELOF_HYPOTHESIS_HALFPLANE of Extras/lindelof_hypothesis.ml (|t|^e   *)
(*   for every e > 0), and the second sharpens RH_ZETA_LOGDERIV_BOUND of     *)
(*   that file (a constant of the size 1/d for sigma >= 1/2 + d) in the      *)
(*   range near the line.                                                    *)
(* - What the classical theorems have beyond these is not proved here: the   *)
(*   exponent 2 - 2 sigma of log |t| in the bounds for zeta'/zeta and        *)
(*   log zeta inside the strip (the lemma below has 3/2 - sigma), and values *)
(*   of the constants. The same bounds for the L-functions of the Dirichlet  *)
(*   characters are in Extras/littlewood_critical_lfunctions.ml (the lemmas  *)
(*   below are stated for a class of functions that has them).               *)
(*                                                                           *)
(* All four are the case of the function Z(s) = (s - 1) zeta(s), which is    *)
(* rh_zeta_continuation of RH/rh_rational.ml, of four lemmas for the         *)
(* admissible functions of Extras/von_koch_zeta.ml, as in                    *)
(* Extras/littlewood_line_one.ml. vk_admissible m K f says that f is entire, *)
(* that K >= 1 and |f(s)| <= K (|s| + 1)^m for Re s >= 1/10, and that        *)
(* |f(2 + i t)| >= 1/4 for all real t. Let f be such a function whose zeros  *)
(* in Re s > 0 lie on the line Re s = 1/2, and let, for Re s > 1,            *)
(*     e / (s - 1) - f'/f(s) = the sum of the a(n) n^(-s) over n >= 1        *)
(* with a real number e, |e| <= 1, and with |a(n)| <= Lambda(n) for n >= 1,  *)
(* where Lambda is the function of von Mangoldt (the sum is dseries a s of   *)
(* Sieve/dseries.ml of HOL Light). The function Z is the case m = 2, K = 12, *)
(* e = 1, a = Lambda (VK_XI_ADMISSIBLE, VK_XI_ZERO_HALF, VK_XI_LD_DSERIES).  *)
(* In the four lemmas the constant C is chosen before m, K, f, e and a, and  *)
(* L is any real number with                                                 *)
(*     (m + 1) log(K (|t| + 2)) + 2 <= L,                                    *)
(* where t is the height: one L serves a range of heights. The hypotheses on *)
(* f, e and a are the same in the four lemmas and are written out in the     *)
(* first:                                                                    *)
(*                                                                           *)
(*   LWC_LOGDERIV_NEAR_LINE                                                  *)
(*     |- ?C. !m K f e a s L.                                                *)
(*            vk_admissible m K f /\                                         *)
(*            (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\          *)
(*            abs e <= &1 /\                                                 *)
(*            (!n. 1 <= n ==> norm(a n) <= mangoldt n) /\                    *)
(*            (!s. &1 < Re s                                                 *)
(*                 ==> Cx e / (s - Cx(&1)) -                                 *)
(*                     complex_derivative f s / f s =                        *)
(*                     dseries a s) /\                                       *)
(*            (&m + &1) * log(K * (abs(Im s) + &2)) + &2 <= L /\             *)
(*            &1 / &2 + &2 / log L <= Re s /\ Re s <= &1                     *)
(*            ==> norm(complex_derivative f s / f s)                         *)
(*                <= C * L rpow (&3 / &2 - Re s)                             *)
(*   LWC_LOG_SEGMENT                                                         *)
(*     |- ?C. !m K f e a t sg L.                                             *)
(*            ... /\ (e = &0 \/ &1 <= abs t) /\                              *)
(*            (&m + &1) * log(K * (abs t + &2)) + &2 <= L /\                 *)
(*            &1 / &2 + &2 / log L <= sg /\ sg <= &2                         *)
(*            ==> norm(path_integral                                         *)
(*                      (linepath(Cx sg + ii * Cx t,Cx(&2) + ii * Cx t))     *)
(*                      (\s. complex_derivative f s / f s))                  *)
(*                <= C * L / log L                                           *)
(*   LWC_MODULUS_NEAR_LINE                                                   *)
(*     |- ?C. !m K f e a t sg L.                                             *)
(*            ... /\ (e = &0 \/ &1 <= abs t) /\                              *)
(*            (&m + &1) * log(K * (abs t + &2)) + &2 <= L /\                 *)
(*            &1 / &2 + &2 / log L <= sg /\ sg <= &2                         *)
(*            ==> norm(f(Cx sg + ii * Cx t))                                 *)
(*                <= exp(C * L / log L) * norm(f(Cx(&2) + ii * Cx t)) /\     *)
(*                norm(f(Cx(&2) + ii * Cx t))                                *)
(*                <= exp(C * L / log L) * norm(f(Cx sg + ii * Cx t))         *)
(*   LWC_CRITICAL_LINE_GENERAL                                               *)
(*     |- ?C. !m K f e a t sg L.                                             *)
(*            ... /\ (e = &0 \/ &1 <= abs t) /\                              *)
(*            (&m + &1) * log(K * (abs t + &2)) + &2 <= L /\                 *)
(*            &1 / &2 <= sg /\ sg <= &2                                      *)
(*            ==> norm(f(Cx sg + ii * Cx t))                                 *)
(*                <= exp(C * L / log L) * norm(f(Cx(&2) + ii * Cx t))        *)
(*                                                                           *)
(* With s = sigma + i t: |f'/f(s)| <= C L^(3/2 - sigma) for                  *)
(* 1/2 + 2 / log L <= sigma <= 1; the integral of f'/f over the segment from *)
(* sigma + i t to 2 + i t is at most C L / log L in absolute value for       *)
(* 1/2 + 2 / log L <= sigma <= 2, so that each of |f(sigma + i t)| and       *)
(* |f(2 + i t)| is at most exp(C L / log L) times the other; and             *)
(* |f(sigma + i t)| <= exp(C L / log L) |f(2 + i t)| for 1/2 <= sigma <= 2.  *)
(* If e is not 0, then |t| >= 1 is asked in the last three, as in            *)
(* Extras/littlewood_line_one.ml. The imaginary part of the integral is the  *)
(* change of the argument of f along the segment, which                      *)
(* Extras/zero_counting_littlewood.ml uses.                                  *)
(*                                                                           *)
(* The route, for such m, K, f, e, a, t and L. It follows Montgomery and     *)
(* Vaughan (chapter 13) and rests on the inequality of                       *)
(* Extras/littlewood_selberg.ml, which is of the kind of A. Selberg's ("On   *)
(* the remainder in the formula for N(T), the number of zeros of zeta(s) in  *)
(* the strip 0 < t < T", Avh. Norske Vid. Akad. Oslo, 1944).                 *)
(* - The inequality (LWK_SELBERG of Extras/littlewood_selberg.ml). Let g be  *)
(*   admissible with m and K', with its zeros in Re s > 0 on the line        *)
(*   Re s = 1/2, and let 1/2 < sigma <= 1, x >= 1, y > 1, 0 < eta <= 1 and   *)
(*   |g'/g| <= M on the line Re w = 1 + eta. If                              *)
(*   4 x^(1/2 - sigma) <= (sigma - 1/2) log y, then                          *)
(*       |g'/g(sigma)| <= 2 M (x y)^(1 + eta - sigma) /                      *)
(*                        ((1 + eta - sigma) log y) +                        *)
(*                        C x^(1/2 - sigma) / ((sigma - 1/2) log y) *        *)
(*                        (log K' + m + 1).                                  *)
(* - The logarithmic derivative (LWC_LOGDERIV_NEAR_LINE). The function       *)
(*   g(w) = f(w + i t) is admissible with m and K' = K (|t| + 1)^m, its      *)
(*   zeros lie on the line, g'/g(w) = f'/f(w + i t) (LW_SHIFT_ADMISSIBLE,    *)
(*   LW_SHIFT_ZEROS, LW_SHIFT_DERIVATIVE of Extras/littlewood_cesaro.ml),    *)
(*   and log K' + m + 1 <= 3 L (LWC_HEIGHT). Let d = sigma - 1/2, so that    *)
(*   d <= 1/2 and d log L >= 2. The inequality is used with x = y = L,       *)
(*   eta = d / 2 and M = 4 / d + B, where |f'/f(s)| <= 2 / (Re s - 1) + B    *)
(*   for 1 < Re s <= 2 (LW_DSERIES_RIGHT of Extras/littlewood_line_one.ml).  *)
(*   Its condition holds, as 4 L^(-d) = 4 exp(-d log L) <= 4/3 <= d log L.   *)
(*   Then (x y)^(1 + eta - sigma) = L^(1 - d) and                            *)
(*   1 + eta - sigma = (1 - d) / 2, so that the first term is                *)
(*       4 (4 + B d) L^(1 - d) / ((1 - d) d log L) <= (16 + 2 B) L^(1 - d),  *)
(*   and the second is at most |C| (L^(-d) / 2) 3 L (LWC_NEAR_LINE_ARITH).   *)
(*   The exponent is 1 - d = 3/2 - sigma.                                    *)
(* - A logarithm (LWC_LOG_INTEGRAL). In the half-plane Re s > 1/2,           *)
(*   f = exp(h) with a holomorphic h, and h' = f'/f (LH_LOG, LH_LOG_DERIV of *)
(*   Extras/lindelof_hypothesis.ml). So the integral I of f'/f over a        *)
(*   segment from a to b in the half-plane is h(b) - h(a), and               *)
(*   |f(b)| = exp(Re I) |f(a)|.                                              *)
(* - The segment (LWC_LOG_SEGMENT). At the point u + i t of the segment,     *)
(*   |f'/f| <= |C1| L^(3/2 - u) if u <= 1 (LWC_LOGDERIV_NEAR_LINE), and      *)
(*   |f'/f| <= |C2| log L + 1 if u >= 1 (LW_LOGDERIV_GENERAL and             *)
(*   LW_POLE_TERM of Extras/littlewood_line_one.ml; this is where e = 0 or   *)
(*   |t| >= 1 is used). The sum of the two bounds has the primitive          *)
(*   -|C1| L^(3/2 - u) / log L + (|C2| log L + 1) u (VK_LINE_INTEGRAL_BOUND  *)
(*   of Extras/von_koch_contour.ml), so that the integral is at most         *)
(*       |C1| L^(3/2 - sigma) / log L + (3/2) (|C2| log L + 1)               *)
(*       <= (|C1| + 6 |C2| + 2) L / log L,                                   *)
(*   as L^(3/2 - sigma) <= L, (log L)^2 <= 4 L and log L <= L.               *)
(* - The modulus (LWC_MODULUS_NEAR_LINE): |Re I| <= |I| for the integral I   *)
(*   of the segment.                                                         *)
(* - To the critical line (LWC_CRITICAL_LINE_GENERAL). By LH_MONOTONE of     *)
(*   Extras/lindelof_hypothesis.ml,                                          *)
(*   |f(a + i t)| <= |f(b + i t)| (K (|t| + 2))^(C (m + 1) (b - a)) for      *)
(*   1/2 <= a <= b <= 2, and the factor is at most exp(C (b - a) L). Let     *)
(*   a = sigma, and let b = sigma if sigma >= 1/2 + 2 / log L,               *)
(*   b = 1/2 + 2 / log L if sigma < 1/2 + 2 / log L <= 2, and b = 2          *)
(*   otherwise. Then b - sigma <= 2 / log L, the factor is at most           *)
(*   exp(2 C L / log L), and                                                 *)
(*   |f(b + i t)| <= exp(|C1| L / log L) |f(2 + i t)| by                     *)
(*   LWC_MODULUS_NEAR_LINE, or trivially if b = 2.                           *)
(* - The zeta function. For Z and |t| >= 3 the number                        *)
(*   L = 3 log(12 (|t| + 2)) + 2 lies between log |t| and 32 log |t|         *)
(*   (LWC_ZETA_HEIGHT), so that 2 / log L <= 2 / log log |t| and             *)
(*       16 exp(C L / log L) <= exp((32 |C| + log 16) log |t| / log log |t|) *)
(*   (LWC_ZETA_EXP). In the strip 0 <= Re s <= 2,                            *)
(*   |t| |zeta(s)| <= |Z(s)| <= 2 |t| |zeta(s)| (LWC_ZETA_STRIP), and        *)
(*   |t|/8 <= |Z(2 + i t)| <= 3 |t| (LW_XI_LINE_2 of                         *)
(*   Extras/littlewood_line_one.ml); with these the two inequalities of      *)
(*   LWC_MODULUS_NEAR_LINE give 1 / (16 E) <= |zeta(s)| <= 16 E for          *)
(*   E = exp(C L / log L) (LW_SANDWICH of Extras/littlewood_line_one.ml),    *)
(*   and LWC_CRITICAL_LINE_GENERAL gives |zeta(s)| <= 3 E. For Re s >= 2,    *)
(*   1/16 <= |zeta(s)| <= 16 (LWC_ZETA_RIGHT, from ZH_XI_OVER_S_RIGHT of     *)
(*   Extras/zeta_halfplane.ml).                                              *)
(* - zeta'/zeta. At a point s other than the pole and the zeros,             *)
(*   zeta'/zeta(s) = Z'/Z(s) - 1 / (s - 1) (LH_ZETA_LOGDERIV). For Re s <= 1 *)
(*   the first term is at most C L^(3/2 - sigma) <= C L <= 32 C log |t|; for *)
(*   Re s >= 1, zeta'/zeta(s) is O(log log |t|) by LITTLEWOOD_ZETA_LOGDERIV  *)
(*   of Extras/littlewood_line_one.ml.                                       *)
(* The four lemmas are proved from their hypotheses: of the zeros of f they  *)
(* use the condition that is written in them. The Riemann hypothesis enters  *)
(* as that condition for Z (VK_XI_ZERO_HALF), in the four theorems on zeta.  *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   LWC_HEIGHT             what L >= (m + 1) log(K (|t| + 2)) + 2 gives     *)
(*   LWC_NEAR_LINE_ARITH    the two terms of the inequality for x = y = L    *)
(*   LWC_LOG_INTEGRAL       |f(b)| = exp(Re I) |f(a)|, I the integral of     *)
(*                          f'/f over a segment in Re s > 1/2                *)
(*   LWC_ZETA_HEIGHT        log |t| <= L <= 32 log |t| for Z, |t| >= 3       *)
(*   LWC_ZETA_EXP           exp(C L / log L) against                         *)
(*                          exp(C' log |t| / log log |t|)                    *)
(*   LWC_ZETA_STRIP         |t| |zeta(s)| <= |Z(s)| <= 2 |t| |zeta(s)|       *)
(*   LWC_ZETA_RIGHT         1/16 <= |zeta(s)| <= 16 for Re s >= 2            *)
(*                                                                           *)
(* Needs: Extras/littlewood_selberg.ml (LWK_SELBERG),                        *)
(* Extras/littlewood_line_one.ml (LW_DSERIES_RIGHT, LW_LOGDERIV_GENERAL,     *)
(* LW_POLE_TERM, LW_LOG_BOUNDS, LW_SANDWICH, LW_XI_LINE_2,                   *)
(* LITTLEWOOD_ZETA_LOGDERIV), Extras/littlewood_cesaro.ml                    *)
(* (LW_SHIFT_ADMISSIBLE, LW_SHIFT_ZEROS, LW_SHIFT_DERIVATIVE,                *)
(* LW_TWIST_LOG_BOUND), Extras/lindelof_hypothesis.ml (LH_LOG, LH_LOG_DERIV, *)
(* LH_MONOTONE, LH_ZETA_LOGDERIV), Extras/zeta_halfplane.ml (ZH_XI_NONZERO,  *)
(* ZH_XI_OVER_S_RIGHT), Extras/von_koch_zeta.ml (vk_admissible,              *)
(* VK_XI_ADMISSIBLE, VK_XI_ZERO_HALF, VK_LOG_12), Extras/von_koch_contour.ml *)
(* (VK_LINE_INTEGRAL_BOUND, VK_XI_LD_DSERIES), RH/rh_rational.ml             *)
(* (rh_zeta_continuation) and RH/rh_primes_zeta.ml (RH_PRIMES_ZETA_XI_EQ,    *)
(* RH_PRIMES_ZETA_XI_ZERO). Of HOL Light: Examples/mangoldt.ml               *)
(* (LOG_2_BOUNDS, MANGOLDT_POS_LE), Sieve/nt.ml (LOG_3_LOWER),               *)
(* Sieve/dseries.ml (dseries) and Multivariate/cauchy.ml with the files      *)
(* below it: PATH_INTEGRAL_PRIMITIVE, PATH_INTEGRAL_UNIQUE and               *)
(* HAS_PATH_INTEGRAL_INTEGRABLE (cauchy.ml), CONVEX_CONTAINS_SEGMENT_IMP     *)
(* (convex.ml), CONVEX_HALFSPACE_RE_GT, OPEN_HALFSPACE_RE_GT and             *)
(* HAS_COMPLEX_DERIVATIVE_AT_WITHIN (canal.ml), REAL_DIFF_TAC with           *)
(* HAS_REAL_DERIVATIVE_RPOW_RIGHT (realanalysis.ml), and the logarithms and  *)
(* powers with LOG_MUL, LOG_MONO_LE_IMP, LOG_LT_X, EXP_LOG, RPOW_ADD,        *)
(* RPOW_MONO_LE and RPOW_LE_EXP (transcendentals.ml). The files of           *)
(* Multivariate/ are all read by the load of RH/riemann_hypothesis.ml, which *)
(* the first file needed here reads.                                         *)
(* Priority: complex.                                                        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/littlewood_selberg.ml";;
type_invention_error := false;;
needs "Extras/littlewood_line_one.ml";;
type_invention_error := false;;
needs "Extras/littlewood_cesaro.ml";;
type_invention_error := false;;
needs "Extras/lindelof_hypothesis.ml";;
type_invention_error := false;;
needs "Extras/zeta_halfplane.ml";;
type_invention_error := false;;
needs "Extras/von_koch_zeta.ml";;
type_invention_error := false;;
needs "Extras/von_koch_contour.ml";;
type_invention_error := false;;
needs "RH/rh_rational.ml";;
type_invention_error := false;;
needs "RH/rh_primes_zeta.ml";;
type_invention_error := false;;
needs "Multivariate/cauchy.ml";;
type_invention_error := false;;
needs "Examples/mangoldt.ml";;
type_invention_error := false;;
needs "Sieve/nt.ml";;
type_invention_error := false;;
needs "Sieve/dseries.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The height. Let K >= 1 and L >= (m + 1) log(K (|t| + 2)) + 2. As          *)
(* K (|t| + 2) >= 2 and log 2 >= 1/2 (LOG_2_BOUNDS of Examples/mangoldt.ml), *)
(* L > 2 and log L > 0. Let X = log K + (m + 1) log(|t| + 2), which is at    *)
(* most (m + 1) log(K (|t| + 2)). Then log(X + 2) <= log L; the left side is *)
(* the logarithm in LW_LOGDERIV_GENERAL of Extras/littlewood_line_one.ml.    *)
(* And by LW_TWIST_LOG_BOUND of Extras/littlewood_cesaro.ml,                 *)
(* log(K (|t| + 1)^m) <= 2 X - (m + 1) log 2, so that                        *)
(*     0 <= log(K (|t| + 1)^m) + m + 1 <= 2 X + (m + 1) / 2 <= 3 X <= 3 L,   *)
(* as (m + 1) / 2 <= X. (K (|t| + 1)^m is the constant of the shifted        *)
(* function in LW_SHIFT_ADMISSIBLE.)                                         *)
(* ------------------------------------------------------------------------- *)

let LWC_HEIGHT = prove
 (`!m K t L.
         &1 <= K /\ (&m + &1) * log(K * (abs t + &2)) + &2 <= L
         ==> &2 < L /\ &0 < log L /\
             &0 <= (&m + &1) * log(K * (abs t + &2)) /\
             log(log K + (&m + &1) * log(abs t + &2) + &2) <= log L /\
             &0 <= log(K * (abs t + &1) pow m) + &m + &1 /\
             log(K * (abs t + &1) pow m) + &m + &1 <= &3 * L`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  MP_TAC(SPECL [`K:real`; `abs t + &2`] LOG_MUL) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL [`m:num`; `K:real`; `t:real`] LW_TWIST_LOG_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`&2`; `abs t + &2`] LOG_MONO_LE_IMP) THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `K:real` LOG_POS) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC LOG_2_BOUNDS THEN MP_TAC(SPEC `m:num` REAL_POS) THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`&m`; `log K`] REAL_LE_MUL) THEN
  MP_TAC(SPECL [`&m + &1`; `log(abs t + &2) - &1 / &2`] REAL_LE_MUL) THEN
  MP_TAC(SPECL [`&m + &1`; `log(&2) - &1 / &2`] REAL_LE_MUL) THEN
  MP_TAC(SPECL [`&m + &1`; `&1 - log(&2)`] REAL_LE_MUL) THEN
  REPEAT(ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC]) THEN
  MATCH_MP_TAC(TAUT
   `(a /\ c /\ e /\ g) /\ (a ==> b /\ d)
    ==> a /\ b /\ c /\ d /\ e /\ g`) THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN CONJ_TAC THENL
   [MATCH_MP_TAC LOG_POS_LT; MATCH_MP_TAC LOG_MONO_LE_IMP] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The arithmetic of the two terms of the inequality for x = y = L and       *)
(* eta = d / 2, where d = sg - 1/2. Here l stands for log L, P for           *)
(* L^(3/2 - sg), Q for L^(1/2 - sg) and W for log K' + m + 1; B >= 0,        *)
(* 0 < d <= 1/2, d l >= 2, Q L = P and 0 <= W <= 3 L. The first term is      *)
(*     2 (2 / (d / 2) + B) P / (((1 - d) / 2) l)                             *)
(*     = (16 + 4 B d) / ((1 - d) d l) P <= (16 + 2 B) P,                     *)
(* as (1 - d) d l >= 1 and B d <= B / 2; the second is at most               *)
(* |C| (Q / (d l)) W <= |C| (Q / 2) (3 L) = (3/2) |C| P.                     *)
(* ------------------------------------------------------------------------- *)

let LWC_NEAR_LINE_ARITH = prove
 (`!B C sg l P Q L W.
         &0 <= B /\ &1 / &2 < sg /\ sg <= &1 /\ &2 <= (sg - &1 / &2) * l /\
         &0 <= Q /\ Q * L = P /\ &0 <= W /\ W <= &3 * L
         ==> &2 * (&2 * inv((sg - &1 / &2) / &2) + B) * P /
             ((&1 + (sg - &1 / &2) / &2 - sg) * l) +
             C * Q / ((sg - &1 / &2) * l) * W
             <= (&16 + &2 * B + &2 * abs C) * P`,
  REPEAT GEN_TAC THEN ABBREV_TAC `d = sg - &1 / &2` THEN
  SUBGOAL_THEN `sg = d + &1 / &2` SUBST1_TAC THENL
   [EXPAND_TAC "d" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&0 < d /\ d <= &1 / &2` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < l` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_LCANCEL_IMP THEN EXISTS_TAC `d:real` THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= P` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&2 * (&2 * inv(d / &2) + B) * P /
    ((&1 + d / &2 - (d + &1 / &2)) * l) <= (&16 + &2 * B) * P`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `&2 * (&2 * inv(d / &2) + B) * P /
      ((&1 + d / &2 - (d + &1 / &2)) * l) =
      (&16 + &4 * B * d) / ((&1 - d) * d * l) * P`
    SUBST1_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`&0 < d`; `d <= &1 / &2`; `&0 < l`] THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&1 <= (&1 - d) * d * l` ASSUME_TAC THENL
     [MP_TAC(SPECL [`&1 / &2`; `&1 - d`; `&2`; `d * l:real`]
        REAL_LE_MUL2) THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&1 <= x ==> &0 < x`] THEN
    MP_TAC(SPECL [`&16 + &2 * B`; `&1`; `(&1 - d) * d * l`]
      REAL_LE_LMUL) THEN
    MP_TAC(SPECL [`B:real`; `d:real`; `&1 / &2`] REAL_LE_LMUL) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= Q / (d * l) * W /\ Q / (d * l) * W <= &3 / &2 * P`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= Q / (d * l) /\ Q / (d * l) <= Q / &2`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_DIV; REAL_LE_LDIV_EQ; REAL_LE_RDIV_EQ;
                   REAL_ARITH `&2 <= x ==> &0 < x`; REAL_MUL_LZERO] THEN
      MP_TAC(SPECL [`Q / &2`; `&2`; `d * l:real`] REAL_LE_LMUL) THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_MUL] THEN
    MP_TAC(SPECL [`Q / (d * l:real)`; `Q / &2`; `W:real`; `&3 * L`]
      REAL_LE_MUL2) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "P" THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`C:real`; `abs C`; `Q / (d * l) * W:real`] REAL_LE_RMUL) THEN
  MP_TAC(SPECL [`abs C`; `Q / (d * l) * W:real`; `&3 / &2 * P`]
    REAL_LE_LMUL) THEN
  MP_TAC(SPECL [`abs C`; `P:real`] REAL_LE_MUL) THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The logarithmic derivative near the critical line:                        *)
(* |f'/f(s)| <= C L^(3/2 - Re s) for 1/2 + 2 / log L <= Re s <= 1, where     *)
(* L >= (m + 1) log(K (|Im s| + 2)) + 2. Let t = Im s, d = Re s - 1/2 and    *)
(* g(w) = f(w + i t), so that g'/g(Re s) = f'/f(s). LWK_SELBERG of           *)
(* Extras/littlewood_selberg.ml is used for g with x = y = L, eta = d / 2    *)
(* and M = 2 / (d / 2) + B, B the constant of LW_DSERIES_RIGHT of            *)
(* Extras/littlewood_line_one.ml: on the line Re w = 1 + d / 2 the point     *)
(* w + i t has the real part 1 + d / 2, between 1 and 2. Its condition       *)
(* 4 L^(-d) <= d log L holds, as d log L >= 2 and                            *)
(* exp(-u) = 1 / exp(u) <= 1 / (1 + u) <= 1/3 for u >= 2. In its conclusion  *)
(* (L L)^(1 + d / 2 - Re s) = L^(3/2 - Re s) and                             *)
(* L^(1/2 - Re s) L = L^(3/2 - Re s), and LWC_NEAR_LINE_ARITH gives the      *)
(* constant 16 + 2 B + 2 |C|.                                                *)
(* ------------------------------------------------------------------------- *)

let LWC_LOGDERIV_NEAR_LINE = prove
 (`?C. !m K f e a s L.
         vk_admissible m K f /\
         (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\
         abs e <= &1 /\
         (!n. 1 <= n ==> norm(a n) <= mangoldt n) /\
         (!s. &1 < Re s
              ==> Cx e / (s - Cx(&1)) - complex_derivative f s / f s =
                  dseries a s) /\
         (&m + &1) * log(K * (abs(Im s) + &2)) + &2 <= L /\
         &1 / &2 + &2 / log L <= Re s /\ Re s <= &1
         ==> norm(complex_derivative f s / f s)
             <= C * L rpow (&3 / &2 - Re s)`,
  X_CHOOSE_THEN `C:real` (LABEL_TAC "sel") LWK_SELBERG THEN
  X_CHOOSE_THEN `B:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "right"))
    LW_DSERIES_RIGHT THEN
  EXISTS_TAC `&16 + &2 * B + &2 * abs C` THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `f holomorphic_on (:complex) /\ &1 <= K`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[vk_admissible]; ALL_TAC] THEN
  MP_TAC(SPECL [`m:num`; `K:real`; `Im s`; `L:real`] LWC_HEIGHT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < L` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&1 / &2 < Re s /\ &2 <= (Re s - &1 / &2) * log L`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`&2`; `log L`] REAL_LT_DIV) THEN
    ASM_SIMP_TAC[GSYM REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "sel" (MP_TAC o SPECL
   [`m:num`; `K * (abs(Im s) + &1) pow m`;
    `\w. (f:complex->complex)(w + ii * Cx(Im s))`;
    `Re s`; `L:real`; `L:real`; `(Re s - &1 / &2) / &2`;
    `&2 * inv((Re s - &1 / &2) / &2) + B`]) THEN
  ASM_SIMP_TAC[LW_SHIFT_ADMISSIBLE; LW_SHIFT_DERIVATIVE;
               GSYM COMPLEX_EXPAND] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LW_SHIFT_ZEROS THEN ASM_REWRITE_TAC[];
      ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC;
      X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      REMOVE_THEN "right" (MP_TAC o SPECL
       [`f:complex->complex`; `e:real`; `a:num->complex`;
        `w + ii * Cx(Im s)`]) THEN
      ASM_REWRITE_TAC[RE_ADD; RE_MUL_II; IM_CX; REAL_NEG_0; REAL_ADD_RID;
                      REAL_ARITH `(&1 + x) - &1 = x`] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      ASM_REWRITE_TAC[rpow; REAL_EXP_NEG; REAL_ARITH
       `(&1 / &2 - x) * l = --((x - &1 / &2) * l)`] THEN
      MP_TAC(SPEC `(Re s - &1 / &2) * log L` REAL_EXP_LE_X) THEN
      MP_TAC(SPECL [`&3`; `exp((Re s - &1 / &2) * log L)`]
        REAL_LE_INV2) THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `t <= c ==> n <= t ==> n <= c`) THEN
  SUBGOAL_THEN
   `(L * L) rpow (&1 + (Re s - &1 / &2) / &2 - Re s) =
    L rpow (&3 / &2 - Re s)`
  SUBST1_TAC THENL
   [REWRITE_TAC[RPOW_MUL] THEN ASM_SIMP_TAC[GSYM RPOW_ADD] THEN
    AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC LWC_NEAR_LINE_ARITH THEN EXISTS_TAC `L:real` THEN
  ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE] THEN
  SUBGOAL_THEN `&3 / &2 - Re s = (&1 / &2 - Re s) + &1` SUBST1_TAC THENL
   [REAL_ARITH_TAC;
    ASM_SIMP_TAC[RPOW_ADD; RPOW_POW; REAL_POW_1]]);;

(* ------------------------------------------------------------------------- *)
(* A logarithm of f and the integral of f'/f. Let f be entire with its zeros *)
(* in Re s > 0 on the line Re s = 1/2, and let a and b be points of the      *)
(* half-plane Re s > 1/2. There f = exp(h) with a holomorphic h, and         *)
(* h' = f'/f (LH_LOG, LH_LOG_DERIV of Extras/lindelof_hypothesis.ml); the    *)
(* half-plane is convex, so that the integral I of f'/f over the segment     *)
(* from a to b is h(b) - h(a) (PATH_INTEGRAL_PRIMITIVE), and                 *)
(*     |f(b)| = exp(Re h(b)) = exp(Re I) |f(a)|.                             *)
(* (Extras/zero_counting.ml has PATH_INTEGRAL_PRIMITIVE for a segment as     *)
(* RVM_PRIMITIVE_SEGMENT; that file is not read here.)                       *)
(* ------------------------------------------------------------------------- *)

let LWC_LOG_INTEGRAL = prove
 (`!f a b.
         f holomorphic_on (:complex) /\
         (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\
         &1 / &2 < Re a /\ &1 / &2 < Re b
         ==> (\s. complex_derivative f s / f s) path_integrable_on
             linepath(a,b) /\
             norm(f b) =
             exp(Re(path_integral (linepath(a,b))
                                  (\s. complex_derivative f s / f s))) *
             norm(f a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `f:complex->complex` LH_LOG) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:complex->complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`f:complex->complex`; `h:complex->complex`;
                `{s:complex | Re s > &1 / &2}`] LH_LOG_DERIV) THEN
  ASM_REWRITE_TAC[OPEN_HALFSPACE_RE_GT; IN_ELIM_THM] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[HOLOMORPHIC_ON_SUBSET; SUBSET_UNIV]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`h:complex->complex`;
    `\s. complex_derivative f s / (f:complex->complex) s`;
    `linepath(a:complex,b)`; `{s:complex | Re s > &1 / &2}`]
   PATH_INTEGRAL_PRIMITIVE) THEN
  REWRITE_TAC[PATHSTART_LINEPATH; PATHFINISH_LINEPATH; VALID_PATH_LINEPATH;
              PATH_IMAGE_LINEPATH] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[IN_ELIM_THM; HAS_COMPLEX_DERIVATIVE_AT_WITHIN] THEN
    SIMP_TAC[CONVEX_CONTAINS_SEGMENT_IMP; CONVEX_HALFSPACE_RE_GT] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; real_gt];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[MATCH_MP HAS_PATH_INTEGRAL_INTEGRABLE th;
                MATCH_MP PATH_INTEGRAL_UNIQUE th]) THEN
  ASM_SIMP_TAC[real_gt; NORM_CEXP; RE_SUB; GSYM REAL_EXP_ADD;
               REAL_SUB_ADD]);;

(* ------------------------------------------------------------------------- *)
(* The integral of f'/f over the segment from sg + i t to 2 + i t, for       *)
(* 1/2 + 2 / log L <= sg <= 2: it is at most C L / log L in absolute value.  *)
(* Let l = log L, C1 the constant of LWC_LOGDERIV_NEAR_LINE, C2 that of      *)
(* LW_LOGDERIV_GENERAL of Extras/littlewood_line_one.ml and D = |C2| l + 1.  *)
(* At a point p of the segment,                                              *)
(*     |f'/f(p)| <= |C1| L^(3/2 - Re p) + D:                                 *)
(* if Re p <= 1 by LWC_LOGDERIV_NEAR_LINE; if Re p >= 1, then                *)
(* |e / (p - 1) - f'/f(p)| <= C2 log(X + 2) with log(X + 2) <= l             *)
(* (LWC_HEIGHT) and |e / (p - 1)| <= 1 (LW_POLE_TERM). The point of          *)
(* parameter x is sg + x (2 - sg) + i t, the length of the segment is        *)
(* 2 - sg, and                                                               *)
(*     -|C1| L^(3/2 - (sg + x (2 - sg))) / l + D (2 - sg) x                  *)
(* has the derivative (|C1| L^(3/2 - (sg + x (2 - sg))) + D) (2 - sg) in x.  *)
(* By VK_LINE_INTEGRAL_BOUND of Extras/von_koch_contour.ml the integral is   *)
(* at most                                                                   *)
(*     |C1| L^(3/2 - sg) / l + D (2 - sg) <= |C1| L / l + (3/2) D,           *)
(* and D <= (4 |C2| + 1) L / l, as l^2 <= 4 L (RPOW_LE_EXP) and l <= L       *)
(* (LOG_LT_X). The integrand is integrable by LWC_LOG_INTEGRAL.              *)
(* ------------------------------------------------------------------------- *)

let LWC_LOG_SEGMENT = prove
 (`?C. !m K f e a t sg L.
         vk_admissible m K f /\
         (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\
         abs e <= &1 /\
         (!n. 1 <= n ==> norm(a n) <= mangoldt n) /\
         (!s. &1 < Re s
              ==> Cx e / (s - Cx(&1)) - complex_derivative f s / f s =
                  dseries a s) /\
         (e = &0 \/ &1 <= abs t) /\
         (&m + &1) * log(K * (abs t + &2)) + &2 <= L /\
         &1 / &2 + &2 / log L <= sg /\ sg <= &2
         ==> norm(path_integral
                   (linepath(Cx sg + ii * Cx t,Cx(&2) + ii * Cx t))
                   (\s. complex_derivative f s / f s))
             <= C * L / log L`,
  X_CHOOSE_THEN `C1:real` (LABEL_TAC "near") LWC_LOGDERIV_NEAR_LINE THEN
  X_CHOOSE_THEN `C2:real` (LABEL_TAC "gen") LW_LOGDERIV_GENERAL THEN
  EXISTS_TAC `abs C1 + &6 * abs C2 + &2` THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `f holomorphic_on (:complex) /\ &1 <= K`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[vk_admissible]; ALL_TAC] THEN
  MP_TAC(SPECL [`m:num`; `K:real`; `t:real`; `L:real`] LWC_HEIGHT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`m:num`; `K:real`; `t:real`] LW_LOG_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < L /\ &1 <= L` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `L:real` LOG_LT_X) THEN
  MP_TAC(SPECL [`&2`; `log L`] RPOW_LE_EXP) THEN
  MP_TAC(SPECL [`&2`; `log L`] REAL_LT_DIV) THEN
  ASM_SIMP_TAC[EXP_LOG; RPOW_POW; REAL_LT_IMP_LE; REAL_POS] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  ABBREV_TAC `l = log L` THEN REPEAT DISCH_TAC THEN
  ABBREV_TAC `D = abs C2 * l + &1` THEN
  SUBGOAL_THEN `&0 < D` ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN
    MP_TAC(SPECL [`abs C2`; `l:real`] REAL_LE_MUL) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. Im p = t /\ sg <= Re p /\ Re p <= &2
        ==> norm(complex_derivative f p / f p)
            <= abs C1 * L rpow (&3 / &2 - Re p) + D`
  (LABEL_TAC "pt") THENL
   [X_GEN_TAC `p:complex` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`L:real`; `&3 / &2 - Re p`] RPOW_POS_LT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_CASES_TAC `Re p <= &1` THENL
     [REMOVE_THEN "near" (MP_TAC o SPECL
       [`m:num`; `K:real`; `f:complex->complex`; `e:real`;
        `a:num->complex`; `p:complex`; `L:real`]) THEN
      ASM_REWRITE_TAC[] THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(SPECL [`C1:real`; `abs C1`; `L rpow (&3 / &2 - Re p)`]
        REAL_LE_RMUL) THEN
      ASM_REAL_ARITH_TAC;
      REMOVE_THEN "gen" (MP_TAC o SPECL
       [`m:num`; `K:real`; `f:complex->complex`; `e:real`;
        `a:num->complex`; `p:complex`]) THEN
      ASM_REWRITE_TAC[] THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(SPECL [`e:real`; `p:complex`] LW_POLE_TERM) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`Cx e / (p - Cx(&1))`;
        `complex_derivative f p / (f:complex->complex) p`]
       (NORM_ARITH `!p q:complex. norm q <= norm(p - q) + norm p`)) THEN
      MP_TAC(SPECL
       [`abs C2`; `log(log K + (&m + &1) * log(abs t + &2) + &2)`;
        `l:real`] REAL_LE_LMUL) THEN
      MP_TAC(SPECL
       [`C2:real`; `abs C2`;
        `log(log K + (&m + &1) * log(abs t + &2) + &2)`] REAL_LE_RMUL) THEN
      MP_TAC(SPECL [`abs C1`; `L rpow (&3 / &2 - Re p)`] REAL_LE_MUL) THEN
      EXPAND_TAC "D" THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 / &2 < sg` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\s. complex_derivative f s / (f:complex->complex) s`;
    `Cx sg + ii * Cx t`; `Cx(&2) + ii * Cx t`;
    `\x. (abs C1 * L rpow (&3 / &2 - (sg + x * (&2 - sg))) + D) *
         (&2 - sg)`;
    `\x. --(abs C1 * L rpow (&3 / &2 - (sg + x * (&2 - sg))) / l) +
         D * (&2 - sg) * x`]
   VK_LINE_INTEGRAL_BOUND) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPECL [`f:complex->complex`; `Cx sg + ii * Cx t`;
                    `Cx(&2) + ii * Cx t`] LWC_LOG_INTEGRAL) THEN
      ASM_REWRITE_TAC[RE_ADD; RE_CX; RE_MUL_II; IM_CX; REAL_NEG_0;
                      REAL_ADD_RID] THEN
      ANTS_TAC THENL [REAL_ARITH_TAC; SIMP_TAC[]];
      ALL_TAC] THEN
    X_GEN_TAC `x:real` THEN STRIP_TAC THEN CONJ_TAC THENL
     [REMOVE_THEN "pt" (MP_TAC o SPEC
       `linepath(Cx sg + ii * Cx t,Cx(&2) + ii * Cx t) (lift x)`) THEN
      SUBGOAL_THEN
       `Re(linepath(Cx sg + ii * Cx t,Cx(&2) + ii * Cx t) (lift x)) =
        sg + x * (&2 - sg) /\
        Im(linepath(Cx sg + ii * Cx t,Cx(&2) + ii * Cx t) (lift x)) = t /\
        norm((Cx(&2) + ii * Cx t) - (Cx sg + ii * Cx t)) = &2 - sg`
       (REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC)
      THENL
       [REWRITE_TAC[linepath; LIFT_DROP; RE_ADD; RE_CMUL; IM_ADD; IM_CMUL;
                    RE_CX; IM_CX; RE_MUL_II; IM_MUL_II; GSYM CX_SUB;
                    COMPLEX_NORM_CX;
                    COMPLEX_RING `(a + b) - (c + b):complex = a - c`] THEN
        ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      ANTS_TAC THENL
       [MP_TAC(SPECL [`x:real`; `&2 - sg`] REAL_LE_MUL) THEN
        MP_TAC(SPECL [`&1 - x`; `&2 - sg`] REAL_LE_MUL) THEN
        ASM_REAL_ARITH_TAC;
        DISCH_TAC THEN MATCH_MP_TAC REAL_LE_RMUL THEN
        ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
      REAL_DIFF_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `&0 < l` THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_ADD_RID; REAL_MUL_LID;
              REAL_MUL_RID] THEN
  MATCH_MP_TAC(REAL_ARITH `g <= c ==> n <= g ==> n <= c`) THEN
  SUBGOAL_THEN
   `L rpow (&3 / &2 - sg) / l <= L / l /\
    &0 <= L rpow (&3 / &2 - (sg + &2 - sg)) / l /\
    D <= (&4 * abs C2 + &1) * L / l /\ &0 <= L / l`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_DIV2_EQ; REAL_LE_DIV; RPOW_POS_LE; REAL_LT_IMP_LE;
                 REAL_ARITH `a * b / c:real = (a * b) / c`;
                 REAL_LE_RDIV_EQ] THEN
    CONJ_TAC THENL
     [MP_TAC(SPECL [`&3 / &2 - sg`; `&1`; `L:real`] RPOW_MONO_LE) THEN
      REWRITE_TAC[RPOW_POW; REAL_POW_1] THEN ASM_REAL_ARITH_TAC;
      EXPAND_TAC "D" THEN
      MP_TAC(SPECL [`abs C2`; `(l:real) pow 2`; `&4 * L`] REAL_LE_LMUL) THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`abs C1`; `L rpow (&3 / &2 - sg) / l`; `L / l:real`]
    REAL_LE_LMUL) THEN
  MP_TAC(SPECL [`abs C1`; `L rpow (&3 / &2 - (sg + &2 - sg)) / l`]
    REAL_LE_MUL) THEN
  MP_TAC(SPECL [`D:real`; `&2 - sg`; `&3 / &2`] REAL_LE_LMUL) THEN
  MP_TAC(SPECL [`abs C2`; `L / l:real`] REAL_LE_MUL) THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The modulus near the critical line: for 1/2 + 2 / log L <= sg <= 2 each   *)
(* of |f(sg + i t)| and |f(2 + i t)| is at most exp(C L / log L) times the   *)
(* other. For |f(2 + i t)| = exp(Re I) |f(sg + i t)| with the integral I of  *)
(* LWC_LOG_SEGMENT (LWC_LOG_INTEGRAL), and |Re I| <= |I| <= C L / log L.     *)
(* ------------------------------------------------------------------------- *)

let LWC_MODULUS_NEAR_LINE = prove
 (`?C. !m K f e a t sg L.
         vk_admissible m K f /\
         (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\
         abs e <= &1 /\
         (!n. 1 <= n ==> norm(a n) <= mangoldt n) /\
         (!s. &1 < Re s
              ==> Cx e / (s - Cx(&1)) - complex_derivative f s / f s =
                  dseries a s) /\
         (e = &0 \/ &1 <= abs t) /\
         (&m + &1) * log(K * (abs t + &2)) + &2 <= L /\
         &1 / &2 + &2 / log L <= sg /\ sg <= &2
         ==> norm(f(Cx sg + ii * Cx t))
             <= exp(C * L / log L) * norm(f(Cx(&2) + ii * Cx t)) /\
             norm(f(Cx(&2) + ii * Cx t))
             <= exp(C * L / log L) * norm(f(Cx sg + ii * Cx t))`,
  X_CHOOSE_THEN `C:real` (LABEL_TAC "seg") LWC_LOG_SEGMENT THEN
  EXISTS_TAC `C:real` THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC th THEN
    REMOVE_THEN "seg" (MP_TAC o C MATCH_MP th)) THEN
  SUBGOAL_THEN `f holomorphic_on (:complex) /\ &1 <= K`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[vk_admissible]; ALL_TAC] THEN
  MP_TAC(SPECL [`m:num`; `K:real`; `t:real`; `L:real`] LWC_HEIGHT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`f:complex->complex`; `Cx sg + ii * Cx t`;
                `Cx(&2) + ii * Cx t`] LWC_LOG_INTEGRAL) THEN
  ASM_REWRITE_TAC[RE_ADD; RE_CX; RE_MUL_II; IM_CX; REAL_NEG_0;
                  REAL_ADD_RID] THEN
  ANTS_TAC THENL
   [MP_TAC(SPECL [`&2`; `log L`] REAL_LT_DIV) THEN ASM_REAL_ARITH_TAC;
    DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  MP_TAC(SPEC
   `path_integral (linepath(Cx sg + ii * Cx t,Cx(&2) + ii * Cx t))
                  (\s. complex_derivative f s / f s)`
   COMPLEX_NORM_GE_RE_IM) THEN
  REWRITE_TAC[REAL_MUL_ASSOC; GSYM REAL_EXP_ADD] THEN REPEAT STRIP_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_EXP_0] THEN
    REWRITE_TAC[REAL_EXP_MONO_LE] THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_RMUL THEN
    REWRITE_TAC[NORM_POS_LE; REAL_EXP_MONO_LE] THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* To the critical line: |f(sg + i t)| <= exp(C L / log L) |f(2 + i t)| for  *)
(* 1/2 <= sg <= 2. Let l = log L, C1 the constant of LWC_MODULUS_NEAR_LINE   *)
(* and C2 >= 0 that of LH_MONOTONE of Extras/lindelof_hypothesis.ml. There   *)
(* is a b with sg <= b <= 2, b - sg <= 2 / l and                             *)
(* |f(b + i t)| <= exp(|C1| L / l) |f(2 + i t)|: b = sg if                   *)
(* 1/2 + 2 / l <= sg; b = 1/2 + 2 / l if sg < 1/2 + 2 / l <= 2; and b = 2    *)
(* otherwise, when 2 - sg <= 3/2 < 2 / l. By LH_MONOTONE                     *)
(*     |f(sg + i t)| <= |f(b + i t)| (K (|t| + 2))^(C2 (m + 1) (b - sg)),    *)
(* and the power is                                                          *)
(* exp(C2 (b - sg) (m + 1) log(K (|t| + 2))) <= exp(2 C2 L / l), as          *)
(* (m + 1) log(K (|t| + 2)) <= L.                                            *)
(* ------------------------------------------------------------------------- *)

let LWC_CRITICAL_LINE_GENERAL = prove
 (`?C. !m K f e a t sg L.
         vk_admissible m K f /\
         (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\
         abs e <= &1 /\
         (!n. 1 <= n ==> norm(a n) <= mangoldt n) /\
         (!s. &1 < Re s
              ==> Cx e / (s - Cx(&1)) - complex_derivative f s / f s =
                  dseries a s) /\
         (e = &0 \/ &1 <= abs t) /\
         (&m + &1) * log(K * (abs t + &2)) + &2 <= L /\
         &1 / &2 <= sg /\ sg <= &2
         ==> norm(f(Cx sg + ii * Cx t))
             <= exp(C * L / log L) * norm(f(Cx(&2) + ii * Cx t))`,
  X_CHOOSE_THEN `C1:real` (LABEL_TAC "mod") LWC_MODULUS_NEAR_LINE THEN
  X_CHOOSE_THEN `C2:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "mono"))
    LH_MONOTONE THEN
  EXISTS_TAC `abs C1 + &2 * C2` THEN REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `&1 <= K` ASSUME_TAC THENL
   [ASM_MESON_TAC[vk_admissible]; ALL_TAC] THEN
  MP_TAC(SPECL [`m:num`; `K:real`; `t:real`; `L:real`] LWC_HEIGHT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REMOVE_THEN "mod" (MP_TAC o SPECL
   [`m:num`; `K:real`; `f:complex->complex`; `e:real`; `a:num->complex`;
    `t:real`]) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`L:real`; `log L`] REAL_LT_DIV) THEN
  MP_TAC(SPECL [`&2`; `log L`] REAL_LT_DIV) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  ABBREV_TAC `l = log L` THEN ABBREV_TAC `R = L / l:real` THEN
  DISCH_THEN(LABEL_TAC "mod") THEN
  SUBGOAL_THEN
   `?b. sg <= b /\ b <= &2 /\ b - sg <= &2 / l /\
        norm(f(Cx b + ii * Cx t))
        <= exp(abs C1 * R) * norm((f:complex->complex)(Cx(&2) + ii * Cx t))`
  (X_CHOOSE_THEN `b:real` STRIP_ASSUME_TAC) THENL
   [SUBGOAL_THEN
     `!b. &1 / &2 + &2 / l <= b /\ b <= &2
          ==> norm(f(Cx b + ii * Cx t))
              <= exp(abs C1 * R) *
                 norm((f:complex->complex)(Cx(&2) + ii * Cx t))`
    (LABEL_TAC "at") THENL
     [X_GEN_TAC `b:real` THEN STRIP_TAC THEN
      REMOVE_THEN "mod" (MP_TAC o SPECL [`b:real`; `L:real`]) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      MATCH_MP_TAC(REAL_ARITH `x <= y ==> n <= x ==> n <= y`) THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN
      REWRITE_TAC[NORM_POS_LE; REAL_EXP_MONO_LE] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC `&1 / &2 + &2 / l <= sg` THENL
     [EXISTS_TAC `sg:real` THEN ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC `&1 / &2 + &2 / l <= &2` THENL
     [EXISTS_TAC `&1 / &2 + &2 / l` THEN ASM_SIMP_TAC[REAL_LE_REFL] THEN
      ASM_REAL_ARITH_TAC;
      EXISTS_TAC `&2` THEN
      REPEAT(CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_EXP_0] THEN
      REWRITE_TAC[REAL_EXP_MONO_LE] THEN MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REMOVE_THEN "mono" (MP_TAC o SPECL
   [`m:num`; `K:real`; `f:complex->complex`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`sg:real`; `b:real`; `t:real`]) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < K * (abs t + &2)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(K * (abs t + &2)) rpow (C2 * (&m + &1) * (b - sg))
    <= exp((&2 * C2) * R)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[rpow; REAL_EXP_MONO_LE] THEN
    MP_TAC(SPECL
     [`b - sg:real`; `&2 / l`; `(&m + &1) * log(K * (abs t + &2))`;
      `L:real`] REAL_LE_MUL2) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
    MP_TAC(SPECL
     [`C2:real`; `(b - sg) * (&m + &1) * log(K * (abs t + &2))`;
      `&2 / l * L`] REAL_LE_LMUL) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "R" THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `x <= y ==> n <= x ==> n <= y`) THEN
  TRANS_TAC REAL_LE_TRANS
   `(exp(abs C1 * R) * norm((f:complex->complex)(Cx(&2) + ii * Cx t))) *
    exp((&2 * C2) * R)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[NORM_POS_LE] THEN
    MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[REAL_ADD_RDISTRIB; REAL_EXP_ADD] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The case of Z, where m = 2 and K = 12. Let |t| >= 3 and                   *)
(* L = 3 log(12 (|t| + 2)) + 2. Then log |t| > 1, as log 3 > 1 (LOG_3_LOWER  *)
(* of Sieve/nt.ml), so that log log |t| > 0; L >= log |t|; and               *)
(* L <= 32 log |t|, as log(12 (|t| + 2)) <= 5 log(|t| + 2) (VK_LOG_12 of     *)
(* Extras/von_koch_zeta.ml) and log(|t| + 2) <= log(2 |t|) <= 1 + log |t|.   *)
(* ------------------------------------------------------------------------- *)

let LWC_ZETA_HEIGHT = prove
 (`!t. &3 <= abs t
       ==> &1 < log(abs t) /\ &0 < log(log(abs t)) /\
           log(abs t) <= (&2 + &1) * log(&12 * (abs t + &2)) + &2 /\
           (&2 + &1) * log(&12 * (abs t + &2)) + &2 <= &32 * log(abs t)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`&3`; `abs t`] LOG_MONO_LE_IMP) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `&1 < log(abs t)` ASSUME_TAC THENL
   [MP_TAC LOG_3_LOWER THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[LOG_POS_LT] THEN
  MP_TAC(SPEC `abs t + &2` VK_LOG_12) THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`abs t + &2`; `&2 * abs t`] LOG_MONO_LE_IMP) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`&2`; `abs t`] LOG_MUL) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL [`abs t`; `&12 * (abs t + &2)`] LOG_MONO_LE_IMP) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC LOG_2_BOUNDS THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The same L against log |t| / log log |t|. Let u = log |t|, v = log u and  *)
(* w = log L, so that 0 < v < u and v <= w (LWC_ZETA_HEIGHT, LOG_LT_X). Then *)
(* 0 < 2 / w <= 2 / v, u / v >= 1 and L / w <= 32 u / v, and for every C     *)
(*     16 <= exp((32 |C| + log 16) u / v),                                   *)
(*     16 exp(C L / w) <= exp((32 |C| + log 16) u / v):                      *)
(* the right side is exp(32 |C| u / v) exp(log 16 (u / v)), where the first  *)
(* factor is at least 1 and at least exp(C L / w), and the second is at      *)
(* least exp(log 16) = 16.                                                   *)
(* ------------------------------------------------------------------------- *)

let LWC_ZETA_EXP = prove
 (`!C t. &3 <= abs t
         ==> &0 < &2 / log((&2 + &1) * log(&12 * (abs t + &2)) + &2) /\
             &2 / log((&2 + &1) * log(&12 * (abs t + &2)) + &2)
             <= &2 / log(log(abs t)) /\
             &16 <= exp((&32 * abs C + log(&16)) *
                        log(abs t) / log(log(abs t))) /\
             &16 * exp(C * ((&2 + &1) * log(&12 * (abs t + &2)) + &2) /
                           log((&2 + &1) * log(&12 * (abs t + &2)) + &2))
             <= exp((&32 * abs C + log(&16)) *
                    log(abs t) / log(log(abs t)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LWC_ZETA_HEIGHT) THEN
  ABBREV_TAC `L = (&2 + &1) * log(&12 * (abs t + &2)) + &2` THEN
  ABBREV_TAC `u = log(abs t)` THEN
  MP_TAC(SPECL [`u:real`; `L:real`] LOG_MONO_LE_IMP) THEN
  MP_TAC(SPEC `u:real` LOG_LT_X) THEN
  ABBREV_TAC `v = log u` THEN ABBREV_TAC `w = log L` THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `inv w <= inv v` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= u / v /\ &0 <= L / w /\ L / w <= &32 * u / v`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN REWRITE_TAC[real_div] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_INV_EQ] THEN
      ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_REWRITE_TAC[REAL_LE_INV_EQ] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REWRITE_TAC[REAL_POS];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ADD_RDISTRIB; REAL_EXP_ADD] THEN
  SUBGOAL_THEN
   `&16 <= exp(log(&16) * u / v) /\
    &1 <= exp((&32 * abs C) * u / v) /\
    exp(C * L / w) <= exp((&32 * abs C) * u / v)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV
       [GSYM(MATCH_MP EXP_LOG (REAL_ARITH `&0 < &16`))] THEN
      REWRITE_TAC[REAL_EXP_MONO_LE] THEN
      MP_TAC(SPECL [`log(&16)`; `&1`; `u / v:real`] REAL_LE_LMUL) THEN
      ASM_SIMP_TAC[LOG_POS; REAL_ARITH `&1 <= &16`; REAL_MUL_RID];
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_EXP_0] THEN
      REWRITE_TAC[REAL_EXP_MONO_LE] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_EXP_MONO_LE] THEN
      MP_TAC(SPECL [`C:real`; `abs C`; `L / w:real`] REAL_LE_RMUL) THEN
      MP_TAC(SPECL [`abs C`; `L / w:real`; `&32 * u / v`] REAL_LE_LMUL) THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`&1`; `exp((&32 * abs C) * u / v)`; `&16`;
                  `exp(log(&16) * u / v)`] REAL_LE_MUL2) THEN
    ASM_REAL_ARITH_TAC;
    MP_TAC(SPECL [`exp(C * L / w)`; `exp((&32 * abs C) * u / v)`; `&16`;
                  `exp(log(&16) * u / v)`] REAL_LE_MUL2) THEN
    ASM_REWRITE_TAC[REAL_EXP_POS_LE] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Z against zeta in the strip. For 0 <= Re s <= 2 and |Im s| >= 1, with     *)
(* t = Im s: Z(s) = (s - 1) zeta(s) (RH_PRIMES_ZETA_XI_EQ of                 *)
(* RH/rh_primes_zeta.ml) and |t| <= |s - 1| <= 1 + |t| <= 2 |t|. (The proofs *)
(* of LH_ZETA_MONOTONE of Extras/lindelof_hypothesis.ml and of               *)
(* LITTLEWOOD_ZETA_LINE_1 of Extras/littlewood_line_one.ml have this step    *)
(* inside them, for their points.)                                           *)
(* ------------------------------------------------------------------------- *)

let LWC_ZETA_STRIP = prove
 (`!s. &0 <= Re s /\ Re s <= &2 /\ &1 <= abs(Im s)
       ==> abs(Im s) * norm(riemann_zeta s)
           <= norm(rh_zeta_continuation s) /\
           norm(rh_zeta_continuation s)
           <= &2 * abs(Im s) * norm(riemann_zeta s)`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(s = Cx(&1))` ASSUME_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `Im`) THEN REWRITE_TAC[IM_CX] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_PRIMES_ZETA_XI_EQ; COMPLEX_NORM_MUL; REAL_MUL_ASSOC] THEN
  CONJ_TAC THEN MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
  MP_TAC(SPEC `s - Cx(&1)` COMPLEX_NORM_GE_RE_IM) THEN
  MP_TAC(SPEC `s - Cx(&1)` COMPLEX_NORM_LE_RE_IM) THEN
  REWRITE_TAC[RE_SUB; IM_SUB; RE_CX; IM_CX] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* zeta in the half-plane Re s >= 2: 1/16 <= |zeta(s)| <= 16. There          *)
(* |s| >= 2, |s| <= 2 |s - 1| and |s - 1| <= 2 |s|, Z(s) = (s - 1) zeta(s),  *)
(* and |s|/8 <= |Z(s)| <= 7 |s|/4 (ZH_XI_OVER_S_RIGHT of                     *)
(* Extras/zeta_halfplane.ml).                                                *)
(* ------------------------------------------------------------------------- *)

let LWC_ZETA_RIGHT = prove
 (`!s. &2 <= Re s
       ==> &1 / &16 <= norm(riemann_zeta s) /\ norm(riemann_zeta s) <= &16`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(s = Cx(&1))` ASSUME_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN REWRITE_TAC[RE_CX] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&2 <= norm(s:complex) /\ norm s <= &2 * norm(s - Cx(&1)) /\
    norm(s - Cx(&1)) <= &2 * norm s`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `s:complex` COMPLEX_NORM_GE_RE_IM) THEN
    MP_TAC(SPEC `s - Cx(&1)` COMPLEX_NORM_GE_RE_IM) THEN
    MP_TAC(ISPECL [`s:complex`; `Cx(&1)`]
     (NORM_ARITH `!s a:complex. norm s <= norm(s - a) + norm a /\
                                norm(s - a) <= norm s + norm a`)) THEN
    REWRITE_TAC[RE_SUB; RE_CX; COMPLEX_NORM_CX] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `s:complex` ZH_XI_OVER_S_RIGHT) THEN
  ASM_SIMP_TAC[RH_PRIMES_ZETA_XI_EQ; COMPLEX_NORM_MUL; COMPLEX_NORM_DIV;
               REAL_LE_RDIV_EQ; REAL_LE_LDIV_EQ;
               REAL_ARITH `&2 <= x ==> &0 < x`] THEN
  MP_TAC(SPECL [`norm(s - Cx(&1))`; `&2 * norm(s:complex)`;
                `norm(riemann_zeta s)`] REAL_LE_RMUL) THEN
  ASM_REWRITE_TAC[NORM_POS_LE] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LCANCEL_IMP THEN
    EXISTS_TAC `&2 * norm(s:complex)` THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_LCANCEL_IMP THEN
    EXISTS_TAC `norm(s - Cx(&1))` THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* zeta near the critical line. Let t = Im s with |t| >= 3,                  *)
(* Re s >= 1/2 + 2 / log log |t|, L = 3 log(12 (|t| + 2)) + 2, C the         *)
(* constant of LWC_MODULUS_NEAR_LINE and                                     *)
(* E = exp((32 |C| + log 16) log |t| / log log |t|) >= 16 (LWC_ZETA_EXP). If *)
(* Re s > 2, then 1/16 <= |zeta(s)| <= 16 (LWC_ZETA_RIGHT). Otherwise        *)
(* 1/2 + 2 / log L <= Re s, and LWC_MODULUS_NEAR_LINE for Z (m = 2, K = 12,  *)
(* e = 1, a = Lambda) gives, with e' = exp(C L / log L),                     *)
(*     |t| |zeta(s)| <= |Z(s)| <= e' |Z(2 + i t)|,                           *)
(*     |Z(2 + i t)| <= e' |Z(s)| <= 2 e' |t| |zeta(s)|                       *)
(* (LWC_ZETA_STRIP). As |t|/8 <= |Z(2 + i t)| <= 3 |t| (LW_XI_LINE_2),       *)
(* LW_SANDWICH of Extras/littlewood_line_one.ml with p = 2 e' and            *)
(* r = E / 8 >= p gives 1 / E <= |zeta(s)| <= E.                             *)
(* ------------------------------------------------------------------------- *)

let LITTLEWOOD_ZETA_NEAR_LINE = prove
 (`?C. !s. &3 <= abs(Im s) /\
           &1 / &2 + &2 / log(log(abs(Im s))) <= Re s
           ==> exp(--(C * log(abs(Im s)) / log(log(abs(Im s)))))
               <= norm(riemann_zeta s) /\
               norm(riemann_zeta s)
               <= exp(C * log(abs(Im s)) / log(log(abs(Im s))))`,
  X_CHOOSE_THEN `C:real` (MP_TAC o SPECL
   [`2`; `&12`; `rh_zeta_continuation`; `&1`; `\n:num. Cx(mangoldt n)`])
   LWC_MODULUS_NEAR_LINE THEN
  REWRITE_TAC[VK_XI_ADMISSIBLE; VK_XI_ZERO_HALF; VK_XI_LD_DSERIES;
              COMPLEX_NORM_CX; REAL_ABS_NUM; REAL_LE_REFL;
              REAL_ARITH `abs x <= x <=> &0 <= x`; MANGOLDT_POS_LE;
              REAL_OF_NUM_EQ; ARITH] THEN
  DISCH_THEN(LABEL_TAC "mod") THEN
  EXISTS_TAC `&32 * abs C + log(&16)` THEN
  X_GEN_TAC `s:complex` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`C:real`; `Im s`] LWC_ZETA_EXP) THEN
  ASM_REWRITE_TAC[REAL_EXP_NEG] THEN
  ABBREV_TAC
   `E = exp((&32 * abs C + log(&16)) *
            log(abs(Im s)) / log(log(abs(Im s))))` THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `Re s <= &2` THENL
   [ALL_TAC;
    MP_TAC(SPEC `s:complex` LWC_ZETA_RIGHT) THEN
    MP_TAC(SPECL [`&16`; `E:real`] REAL_LE_INV2) THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_REAL_ARITH_TAC] THEN
  REMOVE_THEN "mod" (MP_TAC o SPECL
   [`Im s`; `Re s`; `(&2 + &1) * log(&12 * (abs(Im s) + &2)) + &2`]) THEN
  REWRITE_TAC[GSYM COMPLEX_EXPAND; REAL_LE_REFL] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPEC `s:complex` LWC_ZETA_STRIP) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LW_XI_LINE_2) THEN
  MP_TAC(SPECL
   [`abs(Im s)`; `norm(riemann_zeta s)`;
    `norm(rh_zeta_continuation(Cx(&2) + ii * Cx(Im s)))`;
    `&2 * exp(C * ((&2 + &1) * log(&12 * (abs(Im s) + &2)) + &2) /
                  log((&2 + &1) * log(&12 * (abs(Im s) + &2)) + &2))`;
    `E / &8`] LW_SANDWICH) THEN
  REWRITE_TAC[REAL_ARITH `&8 * E / &8 = E`] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `e = exp(C * ((&2 + &1) * log(&12 * (abs(Im s) + &2)) + &2) /
                log((&2 + &1) * log(&12 * (abs(Im s) + &2)) + &2))` THEN
  SUBGOAL_THEN `&0 < e` ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN REWRITE_TAC[REAL_EXP_POS_LT]; ALL_TAC] THEN
  MP_TAC(SPECL
   [`e:real`; `norm(rh_zeta_continuation(Cx(&2) + ii * Cx(Im s)))`]
   REAL_LE_MUL) THEN
  MP_TAC(SPECL
   [`e:real`; `norm(rh_zeta_continuation s)`;
    `&2 * abs(Im s) * norm(riemann_zeta s)`] REAL_LE_LMUL) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; NORM_POS_LE] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The logarithmic derivative of zeta near the critical line. Let t = Im s   *)
(* with |t| >= 3 and Re s >= 1/2 + 2 / log log |t|. If Re s >= 1, then       *)
(* |zeta'/zeta(s)| <= C2 log log |t| <= |C2| log |t|                         *)
(* (LITTLEWOOD_ZETA_LOGDERIV of Extras/littlewood_line_one.ml). Otherwise s  *)
(* is neither the pole nor a zero of zeta (ZH_XI_NONZERO of                  *)
(* Extras/zeta_halfplane.ml), zeta'/zeta(s) = Z'/Z(s) - 1 / (s - 1)          *)
(* (LH_ZETA_LOGDERIV of Extras/lindelof_hypothesis.ml), |1 / (s - 1)| <= 1   *)
(* (LW_POLE_TERM), and by LWC_LOGDERIV_NEAR_LINE for Z with                  *)
(* L = 3 log(12 (|t| + 2)) + 2                                               *)
(*     |Z'/Z(s)| <= C1 L^(3/2 - Re s) <= |C1| L <= 32 |C1| log |t|.          *)
(* ------------------------------------------------------------------------- *)

let LITTLEWOOD_ZETA_LOGDERIV_NEAR_LINE = prove
 (`?C. !s. &3 <= abs(Im s) /\
           &1 / &2 + &2 / log(log(abs(Im s))) <= Re s
           ==> norm(complex_derivative riemann_zeta s / riemann_zeta s)
               <= C * log(abs(Im s))`,
  X_CHOOSE_THEN `C1:real` (MP_TAC o SPECL
   [`2`; `&12`; `rh_zeta_continuation`; `&1`; `\n:num. Cx(mangoldt n)`])
   LWC_LOGDERIV_NEAR_LINE THEN
  REWRITE_TAC[VK_XI_ADMISSIBLE; VK_XI_ZERO_HALF; VK_XI_LD_DSERIES;
              COMPLEX_NORM_CX; REAL_ABS_NUM; REAL_LE_REFL;
              REAL_ARITH `abs x <= x <=> &0 <= x`; MANGOLDT_POS_LE] THEN
  DISCH_THEN(LABEL_TAC "near") THEN
  X_CHOOSE_THEN `C2:real` (LABEL_TAC "right") LITTLEWOOD_ZETA_LOGDERIV THEN
  EXISTS_TAC `&32 * abs C1 + abs C2 + &1` THEN
  X_GEN_TAC `s:complex` THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LWC_ZETA_HEIGHT) THEN
  MP_TAC(SPECL [`C1:real`; `Im s`] LWC_ZETA_EXP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(SPECL [`abs C1`; `log(abs(Im s))`] REAL_LE_MUL) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(SPECL [`abs C2`; `log(abs(Im s))`] REAL_LE_MUL) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  ASM_CASES_TAC `&1 <= Re s` THENL
   [REMOVE_THEN "right" (MP_TAC o SPEC `s:complex`) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `log(abs(Im s))` LOG_LT_X) THEN
    MP_TAC(SPECL [`C2:real`; `abs C2`; `log(log(abs(Im s)))`]
      REAL_LE_RMUL) THEN
    MP_TAC(SPECL [`abs C2`; `log(log(abs(Im s)))`; `log(abs(Im s))`]
      REAL_LE_LMUL) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "near" (MP_TAC o SPECL
   [`s:complex`; `(&2 + &1) * log(&12 * (abs(Im s) + &2)) + &2`]) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `L = (&2 + &1) * log(&12 * (abs(Im s) + &2)) + &2` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `~(s = Cx(&1))` ASSUME_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `Im`) THEN REWRITE_TAC[IM_CX] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 / &2 < Re s` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(riemann_zeta s = Cx(&0))` ASSUME_TAC THENL
   [ASM_MESON_TAC[RH_PRIMES_ZETA_XI_ZERO; ZH_XI_NONZERO]; ALL_TAC] THEN
  ASM_SIMP_TAC[LH_ZETA_LOGDERIV] THEN
  MP_TAC(SPECL [`&1`; `s:complex`] LW_POLE_TERM) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`&3 / &2 - Re s`; `&1`; `L:real`] RPOW_MONO_LE) THEN
  REWRITE_TAC[RPOW_POW; REAL_POW_1] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(SPECL [`L:real`; `&3 / &2 - Re s`] RPOW_POS_LE) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(SPECL [`C1:real`; `abs C1`; `L rpow (&3 / &2 - Re s)`]
    REAL_LE_RMUL) THEN
  MP_TAC(SPECL [`abs C1`; `L rpow (&3 / &2 - Re s)`; `&32 * log(abs(Im s))`]
    REAL_LE_LMUL) THEN
  MP_TAC(ISPECL
   [`complex_derivative rh_zeta_continuation s / rh_zeta_continuation s`;
    `Cx(&1) / (s - Cx(&1))`]
   (NORM_ARITH `!p q:complex. norm(p - q) <= norm p + norm q`)) THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* zeta in the closed half-plane Re s >= 1/2. Let t = Im s with |t| >= 3,    *)
(* L = 3 log(12 (|t| + 2)) + 2, C the constant of LWC_CRITICAL_LINE_GENERAL, *)
(* e' = exp(C L / log L) and                                                 *)
(* E = exp((32 |C| + log 16) log |t| / log log |t|), so that 16 e' <= E and  *)
(* 16 <= E (LWC_ZETA_EXP). If Re s > 2, then |zeta(s)| <= 16                 *)
(* (LWC_ZETA_RIGHT). Otherwise                                               *)
(*     |t| |zeta(s)| <= |Z(s)| <= e' |Z(2 + i t)| <= 3 e' |t|                *)
(* (LWC_ZETA_STRIP, LWC_CRITICAL_LINE_GENERAL for Z, LW_XI_LINE_2). The      *)
(* critical line is the case Re s = 1/2.                                     *)
(* ------------------------------------------------------------------------- *)

let LITTLEWOOD_ZETA_HALFPLANE = prove
 (`?C. !s. &1 / &2 <= Re s /\ &3 <= abs(Im s)
           ==> norm(riemann_zeta s)
               <= exp(C * log(abs(Im s)) / log(log(abs(Im s))))`,
  X_CHOOSE_THEN `C:real` (MP_TAC o SPECL
   [`2`; `&12`; `rh_zeta_continuation`; `&1`; `\n:num. Cx(mangoldt n)`])
   LWC_CRITICAL_LINE_GENERAL THEN
  REWRITE_TAC[VK_XI_ADMISSIBLE; VK_XI_ZERO_HALF; VK_XI_LD_DSERIES;
              COMPLEX_NORM_CX; REAL_ABS_NUM; REAL_LE_REFL;
              REAL_ARITH `abs x <= x <=> &0 <= x`; MANGOLDT_POS_LE;
              REAL_OF_NUM_EQ; ARITH] THEN
  DISCH_THEN(LABEL_TAC "crit") THEN
  EXISTS_TAC `&32 * abs C + log(&16)` THEN
  X_GEN_TAC `s:complex` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`C:real`; `Im s`] LWC_ZETA_EXP) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `E = exp((&32 * abs C + log(&16)) *
            log(abs(Im s)) / log(log(abs(Im s))))` THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `Re s <= &2` THENL
   [ALL_TAC;
    MP_TAC(SPEC `s:complex` LWC_ZETA_RIGHT) THEN ASM_REAL_ARITH_TAC] THEN
  REMOVE_THEN "crit" (MP_TAC o SPECL
   [`Im s`; `Re s`; `(&2 + &1) * log(&12 * (abs(Im s) + &2)) + &2`]) THEN
  REWRITE_TAC[GSYM COMPLEX_EXPAND; REAL_LE_REFL] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `e = exp(C * ((&2 + &1) * log(&12 * (abs(Im s) + &2)) + &2) /
                log((&2 + &1) * log(&12 * (abs(Im s) + &2)) + &2))` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `&0 < e` ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN REWRITE_TAC[REAL_EXP_POS_LT]; ALL_TAC] THEN
  MP_TAC(SPEC `s:complex` LWC_ZETA_STRIP) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LW_XI_LINE_2) THEN
  MATCH_MP_TAC REAL_LE_LCANCEL_IMP THEN EXISTS_TAC `abs(Im s)` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL
   [`e:real`; `norm(rh_zeta_continuation(Cx(&2) + ii * Cx(Im s)))`;
    `&3 * abs(Im s)`] REAL_LE_LMUL) THEN
  MP_TAC(SPECL [`abs(Im s)`; `&16 * e`; `E:real`] REAL_LE_LMUL) THEN
  MP_TAC(SPECL [`abs(Im s)`; `e:real`] REAL_LE_MUL) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC);;

let LITTLEWOOD_ZETA_CRITICAL_LINE = prove
 (`?C. !t. &3 <= abs t
           ==> norm(riemann_zeta(Cx(&1 / &2) + ii * Cx t))
               <= exp(C * log(abs t) / log(log(abs t)))`,
  X_CHOOSE_TAC `C:real` LITTLEWOOD_ZETA_HALFPLANE THEN
  EXISTS_TAC `C:real` THEN X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `Cx(&1 / &2) + ii * Cx t`) THEN
  ASM_REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II; IM_MUL_II;
                  REAL_NEG_0; REAL_ADD_RID; REAL_ADD_LID; REAL_LE_REFL]);;

prioritize_real();;
prioritize_num();;
