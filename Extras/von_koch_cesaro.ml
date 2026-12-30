(* ========================================================================= *)
(* Von Koch's theorem with the Cesaro weight 1 - n/x, for an entire function *)
(* of polynomial growth whose zeros in Re s > 0 lie on the critical line;    *)
(* and for the zeta function: the sum of Lambda(n) (x - n) over the n <= x   *)
(* is x^2 / 2 + O(x sqrt x).                                                 *)
(*                                                                           *)
(*   VON_KOCH_GENERAL_CESARO_SHARP                                           *)
(*     |- ?C. !f a e m K.                                                    *)
(*          f holomorphic_on (:complex) /\ &1 <= K /\                        *)
(*          (!s. &1 / &10 <= Re s                                            *)
(*               ==> norm(f s) <= K * (norm s + &1) pow m) /\                *)
(*          (!t. &1 / &4 <= norm(f(Cx(&2) + ii * Cx t))) /\                  *)
(*          (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\            *)
(*          abs e <= &1 /\                                                   *)
(*          (!n. 1 <= n ==> norm(a n) <= (&m + &1) * mangoldt n) /\          *)
(*          (!s. &1 < Re s                                                   *)
(*               ==> Cx e / (s - Cx(&1)) - complex_derivative f s / f s =    *)
(*                   dseries a s)                                            *)
(*          ==> !x. &1 <= x                                                  *)
(*                  ==> norm(vsum {n | 1 <= n /\ &n <= x}                    *)
(*                                (\n. a n * Cx(&1 - &n / x)) -              *)
(*                           Cx(e * x / &2))                                 *)
(*                      <= C * sqrt x * (log K + &m + &1)                    *)
(*   VON_KOCH_GENERAL_CESARO                                                 *)
(*     |- ?C. !f a e m K.                                                    *)
(*          f holomorphic_on (:complex) /\ &1 <= K /\                        *)
(*          (!s. &1 / &10 <= Re s                                            *)
(*               ==> norm(f s) <= K * (norm s + &1) pow m) /\                *)
(*          (!t. &1 / &4 <= norm(f(Cx(&2) + ii * Cx t))) /\                  *)
(*          (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\            *)
(*          abs e <= &1 /\                                                   *)
(*          (!n. 1 <= n ==> norm(a n) <= mangoldt n) /\                      *)
(*          (!s. &1 < Re s                                                   *)
(*               ==> Cx e / (s - Cx(&1)) - complex_derivative f s / f s =    *)
(*                   dseries a s)                                            *)
(*          ==> !x. &1 <= x                                                  *)
(*                  ==> norm(vsum {n | 1 <= n /\ &n <= x}                    *)
(*                                (\n. a n * Cx(&1 - &n / x)) -              *)
(*                           Cx(e * x / &2))                                 *)
(*                      <= C * sqrt x * (&m + &1) * log(&2 * K)              *)
(*   RH_PSI_CESARO                                                           *)
(*     |- ?C. !x. &1 <= x                                                    *)
(*                ==> abs(sum {n | 1 <= n /\ &n <= x}                        *)
(*                            (\n. mangoldt n * (x - &n)) -                  *)
(*                        x pow 2 / &2)                                      *)
(*                    <= C * x * sqrt x                                      *)
(*                                                                           *)
(* In the first theorem f is an admissible function in the sense of          *)
(* Extras/von_koch_zeta.ml (vk_admissible m K f, written out here), a is a   *)
(* sequence with |a(n)| <= (m + 1) Lambda(n) (mangoldt,                      *)
(* Examples/mangoldt.ml) and e a real number with |e| <= 1 such that         *)
(* e/(s - 1) - f'/f(s) is the Dirichlet series of a (dseries,                *)
(* Sieve/dseries.ml) for Re s > 1. Then the sum of the a(n) (1 - n/x) over   *)
(* the n <= x is e x / 2 with an error of at most C sqrt x (log K + m + 1),  *)
(* and C does not depend on f, a, e, m or K: the error is linear in log K    *)
(* and in m. The second theorem is the case |a(n)| <= Lambda(n), with the    *)
(* error written as C sqrt x (m + 1) log(2 K). The third is the case f = Z,  *)
(* Z(s) = (s - 1) zeta(s), a = Lambda, e = 1, m = 2, K = 12, multiplied by   *)
(* x: in the usual notation psi_1(x) = x^2 / 2 + O(x^(3/2)), where psi_1 is  *)
(* the integral of Chebyshev's function psi. For Z the hypothesis on the     *)
(* zeros is the Riemann hypothesis, the theorem RH_MAIN_RIEMANN_HYPOTHESIS   *)
(* of RH/riemann_hypothesis.ml (VK_XI_ZERO_HALF), and the statement has no   *)
(* hypothesis. For the L-function of a non-principal character modulo q,     *)
(* where e = 0 and K = 11 q, the second theorem gives the error              *)
(* sqrt x log q (Extras/grh_character_sums.ml). The first is for functions   *)
(* whose logarithmic derivative has larger coefficients, as the Dedekind     *)
(* zeta function of a number field, where they are as large as the degree    *)
(* times Lambda(n) (Extras/prime_ideal_theorem.ml).                          *)
(*                                                                           *)
(* The estimate is the one of VON_KOCH_GENERAL_SHARP of                      *)
(* Extras/von_koch_contour.ml with another weight, and it is sharper in one  *)
(* respect: the error has log K + m + 1 where that theorem has               *)
(* log x (log K + (m + 1) log x). This is what the bound C log(q)^2 for the  *)
(* least quadratic non-residue modulo q (N. C. Ankeny, The least quadratic   *)
(* non residue, Ann. of Math. 55, 1952) and the bound for the least prime in *)
(* an arithmetic progression need. The explicit formula with this weight is  *)
(* classical for the zeta function (A. E. Ingham, The distribution of prime  *)
(* numbers, 1932, chapter IV, for psi_1); for the estimates under the        *)
(* Riemann hypothesis see H. L. Montgomery and R. C. Vaughan, Multiplicative *)
(* number theory I, chapter 13. Here the contour stays in the half-plane     *)
(* Re s > 0, as in the other files of von Koch's theorem: no functional      *)
(* equation and no gamma function.                                           *)
(*                                                                           *)
(* Notation. E(s) = x^s / (s (s + 1)) is the kernel, written                 *)
(* cexp(s * Cx(log x)) / (s * (s + Cx(&1))) as Perron's formula writes it    *)
(* (PERRON_SERIES of Sieve/perron.ml); N(s) = e/(s - 1) - f'/f(s);           *)
(* m(rho) = vk_order f rho is the order of a zero rho of f; c = m + 1 and    *)
(* l = log K >= 0. The height of the rectangle is written Th.                *)
(*                                                                           *)
(* The route.                                                                *)
(* - The right side. Perron's formula on the line Re s = 2 (VK_PERRON of     *)
(*   Extras/von_koch_contour.ml) gives the integral of N E from 2 - i Th to  *)
(*   2 + i Th as 2 pi i W, W the sum of the a(n) (1 - n/x) over the n <= x,  *)
(*   with an error of at most 384 A x^2 / Th for Th >= 6 when                *)
(*   |a(n)| <= A Lambda(n) (VK_CESARO_RIGHT_EDGE). The weight 1 - n/x is the *)
(*   one of that formula: no difference of two sums is taken, as it is for   *)
(*   the sharp cut-off.                                                      *)
(* - The rectangle [9/20,2] x [-Th,Th]. The kernel is holomorphic in         *)
(*   Re s > 0, and VK_LD_EXPLICIT of Extras/von_koch_contour.ml is stated    *)
(*   for any such kernel: at a height Th >= 2 with no zero of f on the       *)
(*   horizontal sides, where |f'/f| <= B and |E| <= X on these sides, the    *)
(*   integral over the right side is 2 pi i (e E(1) - S), S the sum of the   *)
(*   m(rho) E(rho) over the zeros with |Im rho| < Th, up to 4 (B + 1) X and  *)
(*   the integral over the left side. Here E(1) = x / 2 (VKC_KERNEL_AT_1).   *)
(* - The kernel. In Re s > 0 we have |E(s)| <= x^(Re s) / |s|^2              *)
(*   (VKC_KERNEL_BOUND). So |E(rho)| <= sqrt x / |rho|^2 at a zero           *)
(*   (VKC_KERNEL_AT_HALF), |E| <= x^2 / Th^2 on the horizontal sides         *)
(*   (VKC_KERNEL_HORIZONTAL), and |E(9/20 + i t)| is at most                 *)
(*   81 x^(9/20) / (|t| + 2)^2 (VKC_KERNEL_LEFT).                            *)
(* - The left side. On Re s = 9/20 we have |N| <= C (l + c log(|t| + 2)),    *)
(*   and so the integral of N times a kernel over a piece of that line is at *)
(*   most C (H(Th) - H(Y)) when the kernel is at most b(u) at the height u   *)
(*   and H is a primitive of (l + c log(u + 2)) b(u) (VK_LD_LEFT_PIECE of    *)
(*   Extras/von_koch_contour.ml). Here b(u) = 81 x^(9/20) / (u + 2)^2 and    *)
(*   H(u) = -81 x^(9/20) (l + c (log(u + 2) + 1)) / (u + 2); so the integral *)
(*   over the left side, cut in the middle (VK_LD_LEFT_CUT of that file), is *)
(*   at most C x^(9/20) (l + c) for every height Th >= 0 (VKC_LEFT_HALF,     *)
(*   VK_CESARO_LEFT_EDGE).                                                   *)
(* - The zeros. The sum of the m(rho) / |rho|^2 over the zeros with          *)
(*   1 <= |Im rho| < Th is at most C (l + c log 3), whatever Th >= 1 is      *)
(*   (VK_LD_ZERO_TAIL of Extras/von_koch_contour.ml, from the height 1 on).  *)
(*   A zero with |Im rho| < 1 has |rho| >= 1/2, so that                      *)
(*   m(rho) / |rho|^2 <= 2 m(rho) / |rho|, and the sum of the m(rho) / |rho| *)
(*   over these zeros is at most C (l log 3 + c log(3)^2) (VK_LD_ZERO_HEAD   *)
(*   of that file, up to the height 1). Hence the sum of the                 *)
(*   m(rho) / |rho|^2 over all zeros with |Im rho| < Th is at most           *)
(*   C (l + c), for every Th (VK_CESARO_ZERO_SUM).                           *)
(* - The height. The left side and the zeros need no height, but the         *)
(*   rectangle must be closed: Th is a good height of VK_LD_GOOD_HEIGHT      *)
(*   (Extras/von_koch_zeta.ml) between T0 = 384 c K x^2 and T0 + 1. Then     *)
(*   384 c x^2 / Th <= 1, X = x^2 / Th^2 <= 1, and                           *)
(*   B = C1 (l + c log(T0 + 2))^2 has B X <= |C1| c, as                      *)
(*   l + c log(T0 + 2) <= c log(K (T0 + 2)) and log(y)^2 <= 4 y              *)
(*   (LOG_POW_LE_SQRT of Sieve/nt.ml). So by VK_COMBINE                      *)
(*     |W - e x / 2| <= 5 + 4 |C1| c + |C2| sqrt x (l + c)                   *)
(*                      + |C3| sqrt x (l + c),                               *)
(*   which is at most (5 + 4 |C1| + |C2| + |C3|) sqrt x (l + c)              *)
(*   (VON_KOCH_GENERAL_CESARO_SHARP).                                        *)
(* - The case |a(n)| <= Lambda(n). Then |a(n)| <= c Lambda(n), and           *)
(*   l + c <= 3 c log(2 K) as log 2 >= 1/2 (VON_KOCH_GENERAL_CESARO).        *)
(* - The zeta function. Z is admissible with m = 2 and K = 12                *)
(*   (VK_XI_ADMISSIBLE), its zeros in Re s > 0 have real part 1/2            *)
(*   (VK_XI_ZERO_HALF), and 1/(s - 1) - Z'/Z(s) is the Dirichlet series of   *)
(*   Lambda (VK_XI_LD_DSERIES). The theorem times x is RH_PSI_CESARO, with   *)
(*   the constant 3 C log 24.                                                *)
(*                                                                           *)
(* The file needs Extras/von_koch_zeta.ml (vk_admissible, vk_order,          *)
(* VK_LD_GOOD_HEIGHT, VK_XI_ADMISSIBLE, VK_XI_ZERO_HALF) and                 *)
(* Extras/von_koch_contour.ml (VK_PERRON, VK_MANGOLDT_BOUND,                 *)
(* VK_LAMBDA_SERIES, VK_VSUM_SCALE, VK_LD_ZEROS_FINITE, VK_LD_EXPLICIT,      *)
(* VK_LD_LEFT_PIECE, VK_LD_LEFT_CUT, VK_LD_ZERO_HEAD, VK_LD_ZERO_TAIL,       *)
(* VK_EXP_HALF_LOG, VK_COMBINE, VK_XI_LD_DSERIES). Of HOL Light it uses      *)
(* KERNEL_HOLOMORPHIC and SEGMENT_VERTICAL_LINE (Sieve/perron.ml),           *)
(* LOG_POW_LE_SQRT (Sieve/nt.ml), MANGOLDT_POS_LE and LOG_2_BOUNDS           *)
(* (Examples/mangoldt.ml), REAL_LE_LMUL_ABS (ANT/algmisc.ml),                *)
(* PATH_INTEGRAL_EQ (Multivariate/cauchy.ml) and REAL_DIFF_TAC               *)
(* (Multivariate/realanalysis.ml). All of these are read by the load of      *)
(* Extras/von_koch_contour.ml.                                               *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/riemann_hypothesis.ml";;
type_invention_error := false;;
needs "Examples/mangoldt.ml";;
needs "ANT/algmisc.ml";;
needs "Multivariate/cauchy.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Sieve/nt.ml";;
needs "Sieve/dseries.ml";;
needs "Sieve/perron.ml";;
type_invention_error := false;;
needs "RH/rh_rational.ml";;
needs "Extras/von_koch_zeta.ml";;
needs "Extras/von_koch_contour.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The kernel of the Cesaro weight, E(s) = x^s / (s (s + 1)), written as     *)
(* Perron's formula writes it. E(1) = x / 2. In the half-plane Re s > 0 the  *)
(* kernel is holomorphic and at most x^(Re s) / |s|^2 in absolute value, as  *)
(* |s + 1| >= |s| there. Hence the three bounds that are used below: on the  *)
(* line Re s = 9/20, where |s| >= (|t| + 2) / 9; on the horizontal sides of  *)
(* the rectangle, where x^(Re s) <= x^2 and |s| >= Th; and at a point of the *)
(* line Re s = 1/2, where x^(Re s) = sqrt x.                                 *)
(* ------------------------------------------------------------------------- *)

let VKC_KERNEL_AT_1 = prove
 (`!x. &0 < x
       ==> cexp(Cx(&1) * Cx(log x)) / (Cx(&1) * (Cx(&1) + Cx(&1))) =
           Cx(x / &2)`,
  SIMP_TAC[COMPLEX_MUL_LID; GSYM CX_EXP; EXP_LOG; GSYM CX_ADD;
           GSYM CX_DIV] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[]);;

let VKC_KERNEL_HOLOMORPHIC = prove
 (`!x. (\s. cexp(s * Cx(log x)) / (s * (s + Cx(&1)))) holomorphic_on
       {s | Re s > &0}`,
  GEN_TAC THEN MATCH_MP_TAC KERNEL_HOLOMORPHIC THEN
  REWRITE_TAC[IN_ELIM_THM; real_gt] THEN X_GEN_TAC `s:complex` THEN
  DISCH_TAC THEN CONJ_TAC THEN DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN
  REWRITE_TAC[RE_NEG; RE_CX] THEN ASM_REAL_ARITH_TAC);;

let VKC_KERNEL_BOUND = prove
 (`!x s. &0 < Re s
         ==> norm(cexp(s * Cx(log x)) / (s * (s + Cx(&1))))
             <= exp(Re s * log x) / norm s pow 2`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_DIV; NORM_CEXP; RE_MUL_CX; COMPLEX_NORM_MUL;
              REAL_POW_2; real_div] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
  MATCH_MP_TAC REAL_LE_INV2 THEN
  SUBGOAL_THEN
   `&0 < norm(s:complex) /\ norm(s:complex) <= norm(s + Cx(&1))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[COMPLEX_NORM_NZ] THEN DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN
      REWRITE_TAC[RE_CX] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `2` THEN
      REWRITE_TAC[COMPLEX_SQNORM; ARITH; NORM_POS_LE; RE_ADD; IM_ADD; RE_CX;
                  IM_CX; REAL_ADD_RID] THEN
      ASM_REAL_ARITH_TAC];
    ASM_SIMP_TAC[REAL_LT_MUL; REAL_LE_LMUL; REAL_LT_IMP_LE]]);;

let VKC_KERNEL_LEFT = prove
 (`!x t. norm(cexp((Cx(&9 / &20) + ii * Cx t) * Cx(log x)) /
              ((Cx(&9 / &20) + ii * Cx t) *
               ((Cx(&9 / &20) + ii * Cx t) + Cx(&1))))
         <= exp(&9 / &20 * log x) * &81 / (abs t + &2) pow 2`,
  REPEAT GEN_TAC THEN ABBREV_TAC `s = Cx(&9 / &20) + ii * Cx t` THEN
  SUBGOAL_THEN `Re s = &9 / &20 /\ Im s = t` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN
    REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II; IM_MUL_II] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`x:real`; `s:complex`] VKC_KERNEL_BOUND) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  MATCH_MP_TAC(REAL_ARITH `a <= b ==> n <= a ==> n <= b`) THEN
  REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  REWRITE_TAC[REAL_EXP_POS_LE] THEN
  SUBGOAL_THEN `&81 * inv((abs t + &2) pow 2) = inv(((abs t + &2) / &9) pow 2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[REAL_POW_DIV; REAL_INV_DIV] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[real_div] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_POW_LE2 THEN
    MP_TAC(SPEC `s:complex` COMPLEX_NORM_GE_RE_IM) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

let VKC_KERNEL_HORIZONTAL = prove
 (`!x Th s. &1 <= x /\ &0 < Th /\ &0 < Re s /\ Re s <= &2 /\ abs(Im s) = Th
            ==> norm(cexp(s * Cx(log x)) / (s * (s + Cx(&1))))
                <= x pow 2 / Th pow 2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`x:real`; `s:complex`] VKC_KERNEL_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `a <= b ==> n <= a ==> n <= b`) THEN
  REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
  REWRITE_TAC[REAL_EXP_POS_LE; REAL_LE_INV_EQ; REAL_LE_POW_2] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `x pow 2 = exp(&2 * log x)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[REAL_EXP_N; EXP_LOG; REAL_ARITH `&1 <= x ==> &0 < x`];
      REWRITE_TAC[REAL_EXP_MONO_LE] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_SIMP_TAC[LOG_POS]];
    MATCH_MP_TAC REAL_LE_INV2 THEN ASM_SIMP_TAC[REAL_POW_LT] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN
    MP_TAC(SPEC `s:complex` COMPLEX_NORM_GE_RE_IM) THEN
    ASM_REAL_ARITH_TAC]);;

let VKC_KERNEL_AT_HALF = prove
 (`!x z. &1 <= x /\ Re z = &1 / &2
         ==> norm(cexp(z * Cx(log x)) / (z * (z + Cx(&1))))
             <= sqrt x / norm z pow 2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`x:real`; `z:complex`] VKC_KERNEL_BOUND) THEN
  ASM_SIMP_TAC[VK_EXP_HALF_LOG; REAL_ARITH `&1 <= x ==> &0 < x`] THEN
  DISCH_THEN MATCH_MP_TAC THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The right side of the rectangle: Perron's formula on the line Re s = 2    *)
(* (VK_PERRON) for a sequence a with |a(n)| <= A Lambda(n), for which the    *)
(* sums of |a(n)| / n^2 are at most 12 A (VK_LAMBDA_SERIES). On that line    *)
(* the integrand is the Dirichlet series of a times the kernel.              *)
(* ------------------------------------------------------------------------- *)

let VK_CESARO_RIGHT_EDGE = prove
 (`!f a e A.
        &0 <= A /\ (!n. 1 <= n ==> norm(a n) <= A * mangoldt n) /\
        (!s. &1 < Re s
             ==> Cx e / (s - Cx(&1)) - complex_derivative f s / f s =
                 dseries a s)
        ==> !x Th. &1 <= x /\ &6 <= Th
                   ==> norm(path_integral
                             (linepath(Cx(&2) + ii * Cx(--Th),
                                       Cx(&2) + ii * Cx Th))
                             (\s. (Cx e / (s - Cx(&1)) -
                                   complex_derivative f s / f s) *
                                  cexp(s * Cx(log x)) / (s * (s + Cx(&1)))) -
                            Cx(&2) * Cx pi * ii *
                            vsum {n | 1 <= n /\ &n <= x}
                                 (\n. a n * Cx(&1 - &n / x)))
                       <= &384 * A * x pow 2 / Th`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`a:num->complex`; `A:real`; `1`; `&12 * A`; `x:real`; `Th:real`]
   VK_PERRON) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      TRANS_TAC REAL_LE_TRANS `A * mangoldt n` THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPEC `n:num` VK_MANGOLDT_BOUND) THEN
      ASM_REWRITE_TAC[COMPLEX_NORM_CX] THEN REAL_ARITH_TAC;
      X_GEN_TAC `N:num` THEN
      TRANS_TAC REAL_LE_TRANS
       `A * sum(1..N) (\n. norm(Cx(mangoldt n)) * &n rpow (-- &2))` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_LE_NUMSEG THEN
        X_GEN_TAC `n:num` THEN STRIP_TAC THEN
        REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
        SIMP_TAC[RPOW_POS_LE; REAL_POS; COMPLEX_NORM_CX] THEN
        TRANS_TAC REAL_LE_TRANS `A * mangoldt n` THEN ASM_SIMP_TAC[] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
        REAL_ARITH_TAC;
        GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[VK_LAMBDA_SERIES]];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THENL
   [AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[CX_NEG; COMPLEX_MUL_RNEG; GSYM complex_sub] THEN
    MATCH_MP_TAC PATH_INTEGRAL_EQ THEN REWRITE_TAC[PATH_IMAGE_LINEPATH] THEN
    X_GEN_TAC `s:complex` THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP SEGMENT_VERTICAL_LINE) THEN
    ASM_SIMP_TAC[REAL_ARITH `&1 < &2`];
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The left side of the rectangle, on the line Re s = 9/20, for every height *)
(* Th >= 0: the integral is bounded independently of Th.                     *)
(* VKC_LEFT_HALF: the integral from 9/20 to 9/20 + i d Th, d = 1 or -1, by   *)
(* VK_LD_LEFT_PIECE of Extras/von_koch_contour.ml. At the height u the       *)
(* kernel is at most b(u) = 81 x^(9/20) / (u + 2)^2, and                     *)
(* (log K + (m + 1) log(u + 2)) b(u) is the derivative of                    *)
(* H(u) = -81 x^(9/20) (log K + (m + 1) (log(u + 2) + 1)) / (u + 2). So the  *)
(* integral is at most C (H(Th) - H(0)), and H(Th) - H(0) is at most         *)
(* 81 x^(9/20) (log K + (m + 1) (log 2 + 1)) / 2, which is at most           *)
(* 81 x^(9/20) (log K + m + 1) as log 2 <= 1.                                *)
(* VK_CESARO_LEFT_EDGE: the side is cut in the middle (VK_LD_LEFT_CUT of the *)
(* same file).                                                               *)
(* ------------------------------------------------------------------------- *)

let VKC_LEFT_HALF = prove
 (`?C. &0 <= C /\
       !m K f e.
          vk_admissible m K f /\
          (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\ abs e <= &1
          ==> !x Th d.
                &1 <= x /\ &0 <= Th /\ abs d = &1
                ==> norm(path_integral
                          (linepath(Cx(&9 / &20),
                                    Cx(&9 / &20) + ii * Cx(d * Th)))
                          (\s. (Cx e / (s - Cx(&1)) -
                                complex_derivative f s / f s) *
                               cexp(s * Cx(log x)) / (s * (s + Cx(&1)))))
                    <= C * exp(&9 / &20 * log x) * (log K + &m + &1)`,
  X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC VK_LD_LEFT_PIECE THEN
  EXISTS_TAC `&81 * C` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [vk_admissible]) THEN
  SUBGOAL_THEN `&0 <= log K /\ log(&2) <= &1 /\ &1 <= &m + &1`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LOG_POS; LOG_2_BOUNDS] THEN
    MP_TAC(SPEC `m:num` REAL_POS) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`m:num`; `K:real`; `f:complex->complex`; `e:real`]) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `E = exp(&9 / &20 * log x)` THEN
  ABBREV_TAC `lK = log K` THEN ABBREV_TAC `c = &m + &1` THEN
  SUBGOAL_THEN `&0 <= E` ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN REWRITE_TAC[REAL_EXP_POS_LE]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`\s. cexp(s * Cx(log x)) / (s * (s + Cx(&1)))`;
    `\u. E * &81 / (u + &2) pow 2`;
    `\u. --(&81 * E * (lK + c * (log(u + &2) + &1)) / (u + &2))`;
    `&0`; `Th:real`; `d:real`]) THEN
  ASM_REWRITE_TAC[VKC_KERNEL_HOLOMORPHIC; REAL_LE_REFL; REAL_MUL_RZERO;
                  COMPLEX_MUL_RZERO; COMPLEX_ADD_RID; REAL_ADD_LID] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `u:real` THEN STRIP_TAC THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`x:real`; `(d:real) * u`] VKC_KERNEL_LEFT) THEN
      ASM_REWRITE_TAC[REAL_ABS_MUL; REAL_MUL_LID] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 <= u ==> abs u = u`];
      REAL_DIFF_TAC THEN CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC;
        SUBGOAL_THEN `~(u + &2 = &0)` MP_TAC THENL
         [ASM_REAL_ARITH_TAC; CONV_TAC REAL_FIELD]]];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `a <= b ==> n <= a ==> n <= b`) THEN
  REWRITE_TAC[REAL_ARITH `(&81 * C) * E * l = C * &81 * E * l`] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= u /\ v <= d ==> --u - --v <= d`) THEN
  CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_REWRITE_TAC[REAL_POS] THEN MATCH_MP_TAC REAL_LE_DIV THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    MATCH_MP_TAC REAL_LE_ADD THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN
    MP_TAC(SPEC `Th + &2` LOG_POS) THEN ASM_REAL_ARITH_TAC;
    REPEAT(MATCH_MP_TAC REAL_LE_LMUL THEN
           CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
    SUBGOAL_THEN `c * (log(&2) + &1) <= c * &2` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC]]);;

let VK_CESARO_LEFT_EDGE = prove
 (`?C. !m K f e.
          vk_admissible m K f /\
          (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\ abs e <= &1
          ==> !x Th.
                &1 <= x /\ &0 <= Th
                ==> norm(path_integral
                          (linepath(Cx(&9 / &20) + ii * Cx Th,
                                    Cx(&9 / &20) + ii * Cx(--Th)))
                          (\s. (Cx e / (s - Cx(&1)) -
                                complex_derivative f s / f s) *
                               cexp(s * Cx(log x)) / (s * (s + Cx(&1)))))
                    <= C * exp(&9 / &20 * log x) * (log K + &m + &1)`,
  X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC VKC_LEFT_HALF THEN
  EXISTS_TAC `&2 * C` THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`m:num`; `K:real`; `f:complex->complex`; `e:real`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPECL [`x:real`; `Th:real`; `&1`] th) THEN
    MP_TAC(SPECL [`x:real`; `Th:real`; `-- &1`] th)) THEN
  ASM_REWRITE_TAC[REAL_MUL_LID; REAL_MUL_LNEG; REAL_ABS_NEG; REAL_ABS_NUM] THEN
  MP_TAC(ISPECL
   [`m:num`; `K:real`; `f:complex->complex`; `e:real`;
    `\s. cexp(s * Cx(log x)) / (s * (s + Cx(&1)))`; `Th:real`]
   VK_LD_LEFT_CUT) THEN
  ASM_REWRITE_TAC[VKC_KERNEL_HOLOMORPHIC] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(NORM_ARITH
   `&2 * e <= d
    ==> norm b <= e ==> norm a <= e ==> norm(b - a:complex) <= d`) THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The sum of m(rho) / |rho|^2 over the zeros rho of f with |Im rho| < Th is *)
(* bounded independently of Th (VK_CESARO_ZERO_SUM). These zeros are among   *)
(* those with |Im rho| < 1 and those with 1 <= |Im rho| < max(Th,1). For the *)
(* first, |rho| >= 1/2, so that 1 / |rho|^2 <= 2 / |rho|, and the sum of the *)
(* m(rho) / |rho| over them is at most C1 (log K log 3 + (m + 1) log(3)^2)   *)
(* (VK_LD_ZERO_HEAD at N = 1). The sum over the second is at most            *)
(* C2 (log K + (m + 1) log 3) (VK_LD_ZERO_TAIL at N = 1). As                 *)
(* log 3 <= 2 log 2 <= 2, the two are at most 8 |C1| (log K + m + 1) and     *)
(* 2 |C2| (log K + m + 1).                                                   *)
(* ------------------------------------------------------------------------- *)

let VK_CESARO_ZERO_SUM = prove
 (`?C. !m K f.
          vk_admissible m K f /\
          (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2)
          ==> !Th. sum {z | f z = Cx(&0) /\ &0 < Re z /\ abs(Im z) < Th}
                       (\z. &(vk_order f z) / norm z pow 2)
                   <= C * (log K + &m + &1)`,
  X_CHOOSE_THEN `C1:real` (LABEL_TAC "head") VK_LD_ZERO_HEAD THEN
  X_CHOOSE_THEN `C2:real` (LABEL_TAC "tail") VK_LD_ZERO_TAIL THEN
  EXISTS_TAC `&8 * abs C1 + &2 * abs C2` THEN
  MAP_EVERY X_GEN_TAC [`m:num`; `K:real`; `f:complex->complex`] THEN
  DISCH_THEN(fun th ->
    REMOVE_THEN "head" (MP_TAC o SPEC `1` o C MATCH_MP th) THEN
    REMOVE_THEN "tail" (LABEL_TAC "tail" o SPEC `1` o C MATCH_MP th) THEN
    ASSUME_TAC(MATCH_MP VK_LD_ZEROS_FINITE th) THEN
    STRIP_ASSUME_TAC th) THEN
  DISCH_TAC THEN X_GEN_TAC `Th:real` THEN
  REMOVE_THEN "tail" (MP_TAC o SPEC `max Th (&1)`) THEN
  ANTS_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV THEN REAL_ARITH_TAC; DISCH_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [vk_admissible]) THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `&1`) THEN
  SUBGOAL_THEN
   `FINITE {z | (f:complex->complex) z = Cx(&0) /\ &0 < Re z /\
                &1 <= abs(Im z) /\ abs(Im z) < max Th (&1)}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{z | (f:complex->complex) z = Cx(&0) /\ &0 < Re z /\
           abs(Im z) < max Th (&1)}` THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `Z1 = {z | (f:complex->complex) z = Cx(&0) /\ &0 < Re z /\
              abs(Im z) < &1}` THEN
  ABBREV_TAC
   `Zt = {z | (f:complex->complex) z = Cx(&0) /\ &0 < Re z /\
              &1 <= abs(Im z) /\ abs(Im z) < max Th (&1)}` THEN
  TRANS_TAC REAL_LE_TRANS
   `sum (Z1 UNION Zt) (\z. &(vk_order f z) / norm z pow 2)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
    ASM_SIMP_TAC[FINITE_UNION; REAL_LE_DIV; REAL_POS; REAL_LE_POW_2] THEN
    MAP_EVERY EXPAND_TAC ["Z1"; "Zt"] THEN
    REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN GEN_TAC THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum (Z1 UNION Zt) (\z. &(vk_order f z) / norm z pow 2) =
    sum Z1 (\z. &(vk_order f z) / norm z pow 2) +
    sum Zt (\z. &(vk_order f z) / norm z pow 2)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUM_UNION THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXPAND_TAC ["Z1"; "Zt"] THEN
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_ELIM_THM;
                NOT_IN_EMPTY] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum Z1 (\z. &(vk_order f z) / norm z pow 2)
    <= &2 * sum Z1 (\z. &(vk_order f z) / norm z)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_LE THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:complex` THEN EXPAND_TAC "Z1" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `&(vk_order f z) / norm z pow 2 =
      &(vk_order f z) / norm z * inv(norm z)`
    SUBST1_TAC THENL
     [REWRITE_TAC[real_div; REAL_POW_2; REAL_INV_MUL; REAL_MUL_ASSOC];
      ALL_TAC] THEN
    GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN
    SIMP_TAC[REAL_LE_DIV; REAL_POS; NORM_POS_LE] THEN
    TRANS_TAC REAL_LE_TRANS `inv(&1 / &2)` THEN
    CONJ_TAC THENL [ALL_TAC; CONV_TAC REAL_RAT_REDUCE_CONV] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN
    MP_TAC(SPEC `z:complex` COMPLEX_NORM_GE_RE_IM) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= log K /\ &0 <= &m + &1 /\ &0 <= log(&1 + &2) /\
    log(&1 + &2) <= &2`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LOG_POS; REAL_ARITH `&1 <= &1 + &2`] THEN CONJ_TAC THENL
     [MP_TAC(SPEC `m:num` REAL_POS) THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`&1 + &2`; `&2 pow 2`] LOG_MONO_LE_IMP) THEN
    SIMP_TAC[LOG_POW; REAL_ARITH `&0 < &2`] THEN
    MP_TAC LOG_2_BOUNDS THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= log K * log(&1 + &2) /\
    log K * log(&1 + &2) <= log K * &2 /\
    &0 <= (&m + &1) * log(&1 + &2) /\
    (&m + &1) * log(&1 + &2) <= (&m + &1) * &2 /\
    &0 <= (&m + &1) * log(&1 + &2) pow 2 /\
    (&m + &1) * log(&1 + &2) pow 2 <= (&m + &1) * &4`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_LMUL; REAL_POW_LE] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_ARITH `&4 = &2 pow 2`] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `C1 * (log K * log(&1 + &2) + (&m + &1) * log(&1 + &2) pow 2)
    <= abs C1 * &4 * (log K + &m + &1) /\
    C2 * (log K + (&m + &1) * log(&1 + &2)) / &1
    <= abs C2 * &2 * (log K + &m + &1)`
  MP_TAC THENL
   [REWRITE_TAC[REAL_DIV_1] THEN CONJ_TAC THEN
    MATCH_MP_TAC REAL_LE_LMUL_ABS THEN ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The theorem with the Cesaro weight. Let c = m + 1 and l = log K. The      *)
(* height Th is a good height between T0 = 384 c K x^2 and T0 + 1            *)
(* (VK_LD_GOOD_HEIGHT), where f'/f is at most B = C1 (l + c log(T0 + 2))^2   *)
(* on both horizontal sides and the kernel is at most X = x^2 / Th^2         *)
(* (VKC_KERNEL_HORIZONTAL). The explicit formula for the kernel              *)
(* (VK_LD_EXPLICIT) and Perron's formula (VK_CESARO_RIGHT_EDGE with A = c)   *)
(* give by VK_COMBINE                                                        *)
(*   |W - (e x / 2 - S)| <= 384 c x^2 / Th + 4 (B + 1) X + |Il|,             *)
(* where W is the sum of the a(n) (1 - n/x), S the sum of the                *)
(* m(rho) E(rho) over the zeros and Il the integral over the left side. Now  *)
(* 384 c x^2 <= T0 <= Th; l + c log(T0 + 2) <= c log(K (T0 + 2)), and        *)
(* log(y)^2 <= 4 y (LOG_POW_LE_SQRT) for y = K (T0 + 2) <= 2 K T0 gives      *)
(* c log(y)^2 x^2 <= T0^2 / 48 <= Th^2, so that B X <= |C1| c, and X <= 1;   *)
(* |Il| <= C2 sqrt x (l + c) (VK_CESARO_LEFT_EDGE, as x^(9/20) <= sqrt x);   *)
(* and |S| <= sqrt x C3 (l + c) (VKC_KERNEL_AT_HALF, VK_CESARO_ZERO_SUM). As *)
(* sqrt x (l + c) >= c >= 1, all terms are at most a constant times          *)
(* sqrt x (l + c).                                                           *)
(* VON_KOCH_GENERAL_CESARO: the case |a(n)| <= Lambda(n), with the bound     *)
(* written with (m + 1) log(2 K): there l + c <= 3 c log(2 K), as            *)
(* c log(2 K) >= log K and 2 c log(2 K) >= c (log 2 >= 1/2).                 *)
(* ------------------------------------------------------------------------- *)

let VON_KOCH_GENERAL_CESARO_SHARP = prove
 (`?C. !f a e m K.
        f holomorphic_on (:complex) /\ &1 <= K /\
        (!s. &1 / &10 <= Re s ==> norm(f s) <= K * (norm s + &1) pow m) /\
        (!t. &1 / &4 <= norm(f(Cx(&2) + ii * Cx t))) /\
        (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\ abs e <= &1 /\
        (!n. 1 <= n ==> norm(a n) <= (&m + &1) * mangoldt n) /\
        (!s. &1 < Re s
             ==> Cx e / (s - Cx(&1)) - complex_derivative f s / f s =
                 dseries a s)
        ==> !x. &1 <= x
                ==> norm(vsum {n | 1 <= n /\ &n <= x}
                              (\n. a n * Cx(&1 - &n / x)) -
                         Cx(e * x / &2))
                    <= C * sqrt x * (log K + &m + &1)`,
  X_CHOOSE_THEN `C1:real` (LABEL_TAC "good") VK_LD_GOOD_HEIGHT THEN
  X_CHOOSE_THEN `C2:real` (LABEL_TAC "left") VK_CESARO_LEFT_EDGE THEN
  X_CHOOSE_THEN `C3:real` (LABEL_TAC "zeros") VK_CESARO_ZERO_SUM THEN
  EXISTS_TAC `&5 + &4 * abs C1 + abs C2 + abs C3` THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `vk_admissible m K (f:complex->complex)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[vk_admissible]; ALL_TAC] THEN
  REMOVE_THEN "good" (MP_TAC o SPECL
   [`m:num`; `K:real`; `f:complex->complex`]) THEN
  REMOVE_THEN "left" (MP_TAC o SPECL
   [`m:num`; `K:real`; `f:complex->complex`; `e:real`]) THEN
  REMOVE_THEN "zeros" (MP_TAC o SPECL
   [`m:num`; `K:real`; `f:complex->complex`]) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `c = &m + &1` THEN ABBREV_TAC `lK = log K` THEN
  DISCH_THEN(LABEL_TAC "zeros") THEN
  DISCH_THEN(MP_TAC o SPEC `x:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "left") THEN DISCH_THEN(LABEL_TAC "good") THEN
  SUBGOAL_THEN
   `&0 < x /\ &0 <= log x /\ &1 <= sqrt x /\ &1 <= c /\ &0 <= lK /\
    &1 <= x pow 2`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LOG_POS; REAL_POW_LE_1] THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_RSQRT THEN ASM_REAL_ARITH_TAC;
      EXPAND_TAC "c" THEN MP_TAC(SPEC `m:num` REAL_POS) THEN REAL_ARITH_TAC;
      EXPAND_TAC "lK" THEN ASM_SIMP_TAC[LOG_POS]];
    ALL_TAC] THEN
  SUBGOAL_THEN `x <= x pow 2` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_POW_2] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `x pow 2 <= c * x pow 2 /\ c * x pow 2 <= c * K * x pow 2`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `T0 = &384 * c * K * x pow 2` THEN
  SUBGOAL_THEN
   `&384 * x pow 2 <= T0 /\ &384 * c * x pow 2 <= T0 /\
    c * K * x pow 2 = T0 / &384`
  STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REMOVE_THEN "good" (MP_TAC o SPEC `T0:real`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Th:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `&2 <= Th /\ &6 <= Th /\ &0 < Th /\ &0 <= Th /\ &0 <= T0`
  STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= lK + c * log(T0 + &2) /\
    lK + c * log(T0 + &2) <= c * log(K * (T0 + &2))`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `log(K * (T0 + &2)) = lK + log(T0 + &2)` SUBST1_TAC THENL
     [EXPAND_TAC "lK" THEN MATCH_MP_TAC LOG_MUL THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= c * log(T0 + &2) /\ &1 * lK <= c * lK` MP_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
         [ASM_REAL_ARITH_TAC;
          MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC];
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `lg = log(K * (T0 + &2))` THEN
  ABBREV_TAC `l0 = lK + c * log(T0 + &2)` THEN
  SUBGOAL_THEN `c * lg pow 2 * x pow 2 <= Th pow 2` ASSUME_TAC THENL
   [SUBGOAL_THEN `lg pow 2 <= &8 * K * T0` ASSUME_TAC THENL
     [MP_TAC(SPECL [`1`; `K * (T0 + &2)`] LOG_POW_LE_SQRT) THEN
      SUBGOAL_THEN `&1 <= K * (T0 + &2) /\ K * (T0 + &2) <= K * &2 * T0`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
          MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
          MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[REAL_POW_1] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
      DISCH_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `(&2 * sqrt(K * (T0 + &2))) pow 2` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[] THEN
        EXPAND_TAC "lg" THEN MATCH_MP_TAC LOG_POS THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[REAL_POW_MUL; SQRT_POW_2;
                     REAL_ARITH `&1 <= y ==> &0 <= y`] THEN
        ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(T0:real) pow 2` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `c * (&8 * K * T0) * x pow 2` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN
        CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2];
        SUBGOAL_THEN
         `c * (&8 * K * T0) * x pow 2 = (&8 * T0) * (c * K * x pow 2)`
        SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN MP_TAC(SPEC `T0:real` REAL_LE_POW_2) THEN
        REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < Th pow 2` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_LT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= x pow 2 / Th pow 2 /\ x pow 2 / Th pow 2 <= &1 /\
    (c * lg) pow 2 * x pow 2 / Th pow 2 <= c /\
    &384 * c * x pow 2 / Th <= &1`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_LE_RDIV_EQ; REAL_MUL_LZERO;
                 REAL_MUL_LID; REAL_LE_POW_2] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
      SUBGOAL_THEN
       `((c:real) * lg) pow 2 * x pow 2 / Th pow 2 =
        c * (c * lg pow 2 * x pow 2) / Th pow 2`
      SUBST1_TAC THENL
       [REWRITE_TAC[real_div; REAL_POW_MUL] THEN REAL_ARITH_TAC; ALL_TAC] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_MUL_LID] THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[real_div; REAL_MUL_ASSOC] THEN
      ASM_SIMP_TAC[GSYM real_div; REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `X = (x:real) pow 2 / Th pow 2` THEN
  SUBGOAL_THEN `l0 pow 2 * X <= c` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `((c:real) * lg) pow 2 * X` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `Y = sqrt x * (lK + c)` THEN
  SUBGOAL_THEN `&1 <= Y /\ c <= Y` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Y" THEN CONJ_TAC THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `Zs = {z | (f:complex->complex) z = Cx(&0) /\ &0 < Re z /\
              abs(Im z) < Th}` THEN
  SUBGOAL_THEN
   `norm(vsum Zs (\z. Cx(&(vk_order f z)) *
                      cexp(z * Cx(log x)) / (z * (z + Cx(&1)))))
    <= abs C3 * Y`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `sqrt x * sum Zs (\z. &(vk_order f z) / norm z pow 2)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC VSUM_NORM_LE THEN
      CONJ_TAC THENL
       [EXPAND_TAC "Zs" THEN MATCH_MP_TAC VK_LD_ZEROS_FINITE THEN
        MAP_EVERY EXISTS_TAC [`m:num`; `K:real`] THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `z:complex` THEN EXPAND_TAC "Zs" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
      MP_TAC(SPECL [`x:real`; `z:complex`] VKC_KERNEL_AT_HALF) THEN
      ASM_SIMP_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP REAL_LE_LMUL o
        CONJ (SPEC `vk_order f z` REAL_POS)) THEN
      MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN REWRITE_TAC[real_div] THEN
      REAL_ARITH_TAC;
      EXPAND_TAC "Y" THEN
      SUBGOAL_THEN `abs C3 * sqrt x * (lK + c) = sqrt x * abs C3 * (lK + c)`
      SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REMOVE_THEN "zeros" (MP_TAC o SPEC `Th:real`) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REAL_ARITH `a <= b ==> s <= a ==> s <= b`) THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `norm(path_integral
          (linepath(Cx(&9 / &20) + ii * Cx Th,Cx(&9 / &20) + ii * Cx(--Th)))
          (\s. (Cx e / (s - Cx(&1)) - complex_derivative f s / f s) *
               cexp(s * Cx(log x)) / (s * (s + Cx(&1)))))
    <= abs C2 * Y`
  ASSUME_TAC THENL
   [REMOVE_THEN "left" (MP_TAC o SPEC `Th:real`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `a <= b ==> s <= a ==> s <= b`) THEN
    EXPAND_TAC "Y" THEN MATCH_MP_TAC REAL_LE_LMUL_ABS THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_RMUL THEN
      CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
      ASM_SIMP_TAC[GSYM VK_EXP_HALF_LOG; REAL_EXP_MONO_LE] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `B = (C1:real) * l0 pow 2` THEN
  SUBGOAL_THEN `&4 * (B + &1) * X <= &4 * abs C1 * Y + &4`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `B * X <= abs C1 * c /\ abs C1 * c <= abs C1 * Y`
    MP_TAC THENL
     [CONJ_TAC THENL
       [EXPAND_TAC "B" THEN REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
        MATCH_MP_TAC REAL_LE_LMUL_ABS THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2];
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`m:num`; `K:real`; `f:complex->complex`; `e:real`;
    `\s. cexp(s * Cx(log x)) / (s * (s + Cx(&1)))`; `Th:real`;
    `B:real`; `X:real`] VK_LD_EXPLICIT) THEN
  ASM_REWRITE_TAC[VKC_KERNEL_HOLOMORPHIC] THEN ANTS_TAC THENL
   [X_GEN_TAC `u:real` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `u:real`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "X" THEN CONJ_TAC THEN
    MATCH_MP_TAC VKC_KERNEL_HORIZONTAL THEN
    ASM_REWRITE_TAC[RE_ADD; RE_SUB; IM_ADD; IM_SUB; RE_CX; IM_CX; RE_MUL_II;
                    IM_MUL_II] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[VKC_KERNEL_AT_1; GSYM CX_MUL] THEN
  MP_TAC(ISPECL [`f:complex->complex`; `a:num->complex`; `e:real`; `c:real`]
    VK_CESARO_RIGHT_EDGE) THEN
  ASM_SIMP_TAC[REAL_ARITH `&1 <= c ==> &0 <= c`] THEN
  DISCH_THEN(MP_TAC o SPECL [`x:real`; `Th:real`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
    MP_TAC(MATCH_MP VK_COMBINE (CONJ th1 th2)))) THEN
  MATCH_MP_TAC(NORM_ARITH
   `!t. norm(s:complex) <= t /\ r + t <= d
        ==> norm(w - (a - s)) <= r ==> norm(w - a) <= d`) THEN
  EXISTS_TAC `abs C3 * Y` THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let VON_KOCH_GENERAL_CESARO = prove
 (`?C. !f a e m K.
        f holomorphic_on (:complex) /\ &1 <= K /\
        (!s. &1 / &10 <= Re s ==> norm(f s) <= K * (norm s + &1) pow m) /\
        (!t. &1 / &4 <= norm(f(Cx(&2) + ii * Cx t))) /\
        (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\ abs e <= &1 /\
        (!n. 1 <= n ==> norm(a n) <= mangoldt n) /\
        (!s. &1 < Re s
             ==> Cx e / (s - Cx(&1)) - complex_derivative f s / f s =
                 dseries a s)
        ==> !x. &1 <= x
                ==> norm(vsum {n | 1 <= n /\ &n <= x}
                              (\n. a n * Cx(&1 - &n / x)) -
                         Cx(e * x / &2))
                    <= C * sqrt x * (&m + &1) * log(&2 * K)`,
  X_CHOOSE_TAC `C:real` VON_KOCH_GENERAL_CESARO_SHARP THEN
  EXISTS_TAC `&3 * abs C` THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`f:complex->complex`; `a:num->complex`; `e:real`; `m:num`; `K:real`]) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    TRANS_TAC REAL_LE_TRANS `mangoldt n` THEN ASM_SIMP_TAC[] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[MANGOLDT_POS_LE] THEN
    MP_TAC(SPEC `m:num` REAL_POS) THEN REAL_ARITH_TAC;
    DISCH_THEN(MP_TAC o SPEC `x:real`) THEN ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  REWRITE_TAC[REAL_ARITH `(&3 * a) * s * c * l = a * s * &3 * c * l`] THEN
  MATCH_MP_TAC REAL_LE_LMUL_ABS THEN
  SUBGOAL_THEN
   `&0 <= sqrt x /\ &0 <= log K /\ &1 / &2 <= log(&2) /\ &0 <= &m`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LE; LOG_POS; LOG_2_BOUNDS; REAL_POS;
                 REAL_ARITH `&1 <= x ==> &0 <= x`];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[LOG_MUL; REAL_ARITH `&0 < &2`;
                 REAL_ARITH `&1 <= K ==> &0 < K`] THEN
    SUBGOAL_THEN `&0 <= &m * log K /\ &m * &1 / &2 <= &m * log(&2)`
    MP_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_LMUL]; ASM_REAL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The case of the zeta function: f = Z, a = Lambda, e = 1, m = 2, K = 12    *)
(* (VK_XI_ADMISSIBLE, VK_XI_ZERO_HALF, VK_XI_LD_DSERIES). The theorem is     *)
(* multiplied by x: x times the sum of the Lambda(n) (1 - n/x) is the sum of *)
(* the Lambda(n) (x - n) (VK_VSUM_SCALE).                                    *)
(* ------------------------------------------------------------------------- *)

let RH_PSI_CESARO = prove
 (`?C. !x. &1 <= x
           ==> abs(sum {n | 1 <= n /\ &n <= x} (\n. mangoldt n * (x - &n)) -
                   x pow 2 / &2)
               <= C * x * sqrt x`,
  X_CHOOSE_TAC `C:real` VON_KOCH_GENERAL_CESARO THEN
  EXISTS_TAC `C * &3 * log(&24)` THEN X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`rh_zeta_continuation`; `\n:num. Cx(mangoldt n)`; `&1`; `2`; `&12`]) THEN
  REWRITE_TAC[REWRITE_RULE[vk_admissible] VK_XI_ADMISSIBLE; VK_XI_ZERO_HALF;
              VK_XI_LD_DSERIES; COMPLEX_NORM_CX] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(SPEC `n:num` MANGOLDT_POS_LE) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `x:real`) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  SUBGOAL_THEN `&0 < x /\ &0 <= x` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP REAL_LE_LMUL o CONJ (ASSUME `&0 <= x`)) THEN
  MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV)
   [MATCH_MP (REAL_ARITH `&0 <= x ==> x = abs x`) (ASSUME `&0 <= x`)] THEN
  REWRITE_TAC[GSYM COMPLEX_NORM_CX; GSYM COMPLEX_NORM_MUL] THEN
  REWRITE_TAC[COMPLEX_SUB_LDISTRIB] THEN ASM_SIMP_TAC[VK_VSUM_SCALE] THEN
  REWRITE_TAC[GSYM CX_MUL; VSUM_CX; GSYM CX_SUB] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC);;

prioritize_real();;
prioritize_num();;
