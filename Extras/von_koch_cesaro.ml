(* ========================================================================= *)
(* Von Koch's theorem with the Cesaro weight 1 - n/x, for an entire function *)
(* of polynomial growth whose zeros in Re s > 0 lie on the critical line;    *)
(* and for the zeta function: the sum of Lambda(n) (x - n) over the n <= x   *)
(* is x^2 / 2 + O(x sqrt x). The weight is a case of a theorem for a kernel  *)
(* of quadratic decay, the fourth theorem below.                             *)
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
(*   VON_KOCH_GENERAL_KERNEL                                                 *)
(*     |- ?C. !m K f e k A N R S.                                            *)
(*          vk_admissible m K f /\                                           *)
(*          (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\            *)
(*          abs e <= &1 /\                                                   *)
(*          k holomorphic_on {s | Re s > &0} /\ &0 <= A /\ &1 <= N /\        *)
(*          (!s. Re s = &9 / &20 \/ Re s = &1 / &2                           *)
(*               ==> norm(k s) <= A * N / (N + norm s) pow 2) /\             *)
(*          (!s. &9 / &20 <= Re s /\ Re s <= &2                              *)
(*               ==> norm(k s) <= R / norm s pow 2) /\                       *)
(*          (!Th. &6 <= Th                                                   *)
(*                ==> norm(path_integral                                     *)
(*                          (linepath(Cx(&2) + ii * Cx(--Th),                *)
(*                                    Cx(&2) + ii * Cx Th))                  *)
(*                          (\s. (Cx e / (s - Cx(&1)) -                      *)
(*                                complex_derivative f s / f s) * k s) -     *)
(*                         Cx(&2) * Cx pi * ii * S) <= R / Th)               *)
(*          ==> norm(S - Cx e * k(Cx(&1)))                                   *)
(*              <= C * A * (log K + (&m + &1) * log(N + &1))                 *)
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
(* The fourth theorem is the general one, of which the first is a case. In   *)
(* it f is admissible (vk_admissible m K f) with its zeros in Re s > 0 on    *)
(* the line Re s = 1/2, |e| <= 1, and N(s) = e/(s - 1) - f'/f(s). The kernel *)
(* k is holomorphic in Re s > 0; on the two lines Re s = 9/20 and Re s = 1/2 *)
(* it is at most A N / (N + |s|)^2 in absolute value, where A >= 0 and       *)
(* N >= 1; and in the strip 9/20 <= Re s <= 2 it is at most R / |s|^2. S is  *)
(* a complex number such that, for every Th >= 6, the integral of N(s) k(s)  *)
(* from 2 - i Th to 2 + i Th is 2 pi i S up to R / Th. Then S is e k(1) with *)
(* an error of at most C A (log K + (m + 1) log(N + 1)), and C does not      *)
(* depend on f, e, m, K, k, A, N, R or S. In the applications N(s) is the    *)
(* Dirichlet series of a sequence a, the kernel is the Mellin transform of a *)
(* weight w, the integral of w(u) u^(s - 1) over u > 0, and S is the sum of  *)
(* the a(n) w(n): the hypothesis on S is then Perron's formula for the       *)
(* weight. The number N is the height up to which the kernel does not        *)
(* decay: at a zero below that height the kernel is at most A / N, and the   *)
(* zeros of f up to the height N are at most a constant times                *)
(* N (log K + (m + 1) log(N + 1)) in number, which gives the error. A twice  *)
(* continuously differentiable weight on a window [x, x + x/N] has such a    *)
(* kernel, with A of the size sqrt x (Extras/von_koch_smooth.ml). The number *)
(* R does not enter the bound: it serves to close the contour, at a height   *)
(* that may be as large as one likes. The Cesaro weight w(u) = 1 - u/x on    *)
(* (0,x] has the kernel x^s / (s (s + 1)) and is the case N = 1,             *)
(* A = 81 sqrt x.                                                            *)
(*                                                                           *)
(* Notation. E(s) = x^s / (s (s + 1)) is the Cesaro kernel, written          *)
(* cexp(s * Cx(log x)) / (s * (s + Cx(&1))) as Perron's formula writes it    *)
(* (PERRON_SERIES of Sieve/perron.ml); N(s) = e/(s - 1) - f'/f(s);           *)
(* m(rho) = vk_order f rho is the order of a zero rho of f; c = m + 1 and    *)
(* l = log K >= 0. The height of the rectangle is written Th. In the         *)
(* theorem for a kernel, N alone is its number N >= 1 (N(s) is always        *)
(* written with its argument), and L = l + c log(N + 1).                     *)
(*                                                                           *)
(* The route, for a kernel k as in the fourth theorem.                       *)
(* - The right side is the hypothesis on S. For the Cesaro kernel it is      *)
(*   Perron's formula on the line Re s = 2 (VK_PERRON of                     *)
(*   Extras/von_koch_contour.ml), which gives the integral of N(s) E(s) from *)
(*   2 - i Th to 2 + i Th as 2 pi i W, W the sum of the a(n) (1 - n/x) over  *)
(*   the n <= x, with an error of at most 384 c x^2 / Th for Th >= 6, as     *)
(*   |a(n)| <= c Lambda(n) (VK_CESARO_RIGHT_EDGE). The weight 1 - n/x is the *)
(*   one of that formula: no difference of two sums is taken, as it is for   *)
(*   the sharp cut-off.                                                      *)
(* - The rectangle [9/20,2] x [-Th,Th]. VK_LD_EXPLICIT of                    *)
(*   Extras/von_koch_contour.ml is stated for any kernel that is holomorphic *)
(*   in Re s > 0: at a height Th >= 2 with no zero of f on the horizontal    *)
(*   sides, where |f'/f| <= B and |k| <= X on these sides, the integral of   *)
(*   N(s) k(s) over the right side is 2 pi i (e k(1) - Z0), Z0 the sum of    *)
(*   the m(rho) k(rho) over the zeros with |Im rho| < Th, up to 4 (B + 1) X  *)
(*   and the integral over the left side.                                    *)
(* - The left side. On Re s = 9/20 we have |N(s)| <= C (l + c log(|t| + 2)), *)
(*   and so the integral of N(s) k(s) over a piece of that line is at most   *)
(*   C (H(Th) - H(Y)) when the kernel is at most b(u) at the height u and H  *)
(*   is a primitive of (l + c log(u + 2)) b(u) (VK_LD_LEFT_PIECE of          *)
(*   Extras/von_koch_contour.ml). As log(u + 2) <= log(N + 1) + log(1 + u/N) *)
(*   (VKC_LOG_SPLIT), the kernel is at most b(u), where                      *)
(*   (l + c log(u + 2)) b(u) = A N (L + c log(1 + u/N)) / (N + u)^2 is the   *)
(*   derivative of H(u) = -A (L + c (log(1 + u/N) + 1)) / (1 + u/N); and     *)
(*   H(Th) - H(0) <= A (L + c) <= 3 A L. So the integral over the left side, *)
(*   cut in the middle (VK_LD_LEFT_CUT of that file), is at most C A L for   *)
(*   every height Th >= 0 (VK_LD_LEFT_DECAY).                                *)
(* - The zeros. Let n = floor(N) + 1. The zeros with |Im rho| < n, counted   *)
(*   with their orders, are at most C n (l + c log(n + 2)) in number         *)
(*   (VK_LD_ZERO_COUNT of Extras/von_koch_contour.ml), and for each of them  *)
(*   N / (N + |rho|)^2 <= 1 / N. The sum of the m(rho) / |rho|^2 over the    *)
(*   zeros with n <= |Im rho| < Th is at most C (l + c log(n + 2)) / n       *)
(*   (VK_LD_ZERO_TAIL of that file), and N / (N + |rho|)^2 <= N / |rho|^2.   *)
(*   As N < n <= 2 N and log(n + 2) <= 2 log(N + 1), the sum of the          *)
(*   m(rho) N / (N + |rho|)^2 over the zeros with |Im rho| < Th is at most   *)
(*   C L, for every Th (VK_LD_ZERO_DECAY). Hence |Z0| <= C A L.              *)
(* - The height. The left side and the zeros need no height, but the         *)
(*   rectangle must be closed: Th is a good height of VK_LD_GOOD_HEIGHT      *)
(*   (Extras/von_koch_zeta.ml) between T0 and T0 + 1, with                   *)
(*   B = C1 (l + c log(T0 + 2))^2 and X = R / Th^2, and the hypothesis on S  *)
(*   is used at this Th. As l + c log(T0 + 2) <= c log(K (T0 + 2)) and       *)
(*   log(y)^2 <= 4 y (LOG_POW_LE_SQRT of Sieve/nt.ml), the two terms R / Th  *)
(*   and 4 (B + 1) X are together at most (1 + 4 (8 |C1| c^2 K + 1)) R / T0, *)
(*   which is below any given d > 0 when T0 is large (VKC_LARGE_HEIGHT). So  *)
(*   by VK_COMBINE                                                           *)
(*     |S - e k(1)| <= d + |C2| A L + |C3| A L        for every d > 0,       *)
(*   which is the fourth theorem (VON_KOCH_GENERAL_KERNEL). No lower bound   *)
(*   for A and no relation between A and R is needed.                        *)
(* - The Cesaro kernel. In Re s > 0 the kernel E is holomorphic and          *)
(*   |E(s)| <= x^(Re s) / |s|^2 (VKC_KERNEL_BOUND). So for x >= 1 it is at   *)
(*   most 81 sqrt x / (1 + |s|)^2 for 9/20 <= Re s <= 1/2 (VKC_KERNEL_DECAY) *)
(*   and at most x^2 / |s|^2 for 0 < Re s <= 2 (VKC_KERNEL_STRIP);           *)
(*   E(1) = x / 2 (VKC_KERNEL_AT_1). The theorem for a kernel with N = 1,    *)
(*   A = 81 sqrt x, R = 384 c x^2 and S = W gives                            *)
(*   |W - e x / 2| <= 81 |C| sqrt x (l + c log 2), and log 2 <= 1            *)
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
(* VK_LD_LEFT_PIECE, VK_LD_LEFT_CUT, VK_LD_ZERO_COUNT, VK_LD_ZERO_TAIL,      *)
(* VK_EXP_HALF_LOG, VK_COMBINE, VK_XI_LD_DSERIES). Of HOL Light it uses      *)
(* KERNEL_HOLOMORPHIC and SEGMENT_VERTICAL_LINE (Sieve/perron.ml),           *)
(* LOG_POW_LE_SQRT (Sieve/nt.ml), MANGOLDT_POS_LE and LOG_2_BOUNDS           *)
(* (Examples/mangoldt.ml), REAL_LE_LMUL_ABS (ANT/algmisc.ml), FLOOR and      *)
(* FLOOR_POS (Library/floor.ml), PATH_INTEGRAL_EQ (Multivariate/cauchy.ml)   *)
(* and REAL_DIFF_TAC (Multivariate/realanalysis.ml). All of these are read   *)
(* by the load of Extras/von_koch_contour.ml.                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/riemann_hypothesis.ml";;
type_invention_error := false;;
needs "Library/floor.ml";;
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
(* |s + 1| >= |s| there. Hence, for x >= 1, the two bounds that the theorem  *)
(* for a kernel of quadratic decay (VON_KOCH_GENERAL_KERNEL, below) asks     *)
(* for: for 9/20 <= Re s <= 1/2, where x^(Re s) <= sqrt x and                *)
(* 1 + |s| <= 9 |s|, the kernel is at most A N / (N + |s|)^2 with N = 1 and  *)
(* A = 81 sqrt x (VKC_KERNEL_DECAY); and for 0 < Re s <= 2, where            *)
(* x^(Re s) <= x^2, it is at most x^2 / |s|^2 (VKC_KERNEL_STRIP).            *)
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

let VKC_KERNEL_DECAY = prove
 (`!x s. &1 <= x /\ &9 / &20 <= Re s /\ Re s <= &1 / &2
         ==> norm(cexp(s * Cx(log x)) / (s * (s + Cx(&1))))
             <= (&81 * sqrt x) * &1 / (&1 + norm s) pow 2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`x:real`; `s:complex`] VKC_KERNEL_BOUND) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `a <= b ==> n <= a ==> n <= b`) THEN
  SUBGOAL_THEN
   `(&81 * sqrt x) * &1 / (&1 + norm s) pow 2 =
    sqrt x * inv(((&1 + norm(s:complex)) / &9) pow 2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[REAL_POW_DIV; REAL_INV_DIV] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[real_div] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
  REWRITE_TAC[REAL_EXP_POS_LE; REAL_LE_INV_EQ; REAL_LE_POW_2] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM VK_EXP_HALF_LOG; REAL_EXP_MONO_LE;
                 REAL_ARITH `&1 <= x ==> &0 < x`] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[LOG_POS];
    MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT; MATCH_MP_TAC REAL_POW_LE2] THEN
    MP_TAC(SPEC `s:complex` COMPLEX_NORM_GE_RE_IM) THEN
    ASM_REAL_ARITH_TAC]);;

let VKC_KERNEL_STRIP = prove
 (`!x s. &1 <= x /\ &0 < Re s /\ Re s <= &2
         ==> norm(cexp(s * Cx(log x)) / (s * (s + Cx(&1))))
             <= x pow 2 / norm s pow 2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`x:real`; `s:complex`] VKC_KERNEL_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `a <= b ==> n <= a ==> n <= b`) THEN
  REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  REWRITE_TAC[REAL_LE_INV_EQ; REAL_LE_POW_2] THEN
  SUBGOAL_THEN `x pow 2 = exp(&2 * log x)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[REAL_EXP_N; EXP_LOG; REAL_ARITH `&1 <= x ==> &0 < x`];
    REWRITE_TAC[REAL_EXP_MONO_LE] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC[LOG_POS]]);;

(* ------------------------------------------------------------------------- *)
(* The right side of the rectangle: Perron's formula on the line Re s = 2    *)
(* (VK_PERRON) for a sequence a with |a(n)| <= A Lambda(n), for which the    *)
(* sums of |a(n)| / n^2 are at most 12 A (VK_LAMBDA_SERIES). On that line    *)
(* the integrand is the Dirichlet series of a times the kernel. The formula  *)
(* holds for every x > 0.                                                    *)
(* ------------------------------------------------------------------------- *)

let VK_CESARO_RIGHT_EDGE = prove
 (`!f a e A.
        &0 <= A /\ (!n. 1 <= n ==> norm(a n) <= A * mangoldt n) /\
        (!s. &1 < Re s
             ==> Cx e / (s - Cx(&1)) - complex_derivative f s / f s =
                 dseries a s)
        ==> !x Th. &0 < x /\ &6 <= Th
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
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[VK_LAMBDA_SERIES]]];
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
(* The left side of the rectangle, on the line Re s = 9/20, for a kernel k   *)
(* that is holomorphic in Re s > 0 with |k(9/20 + i t)| <= A N / (N + |t|)^2 *)
(* for all real t, where A >= 0 and N >= 1: for every height Th >= 0 the     *)
(* integral of N(s) k(s) over that side is at most C A L, where              *)
(* L = l + c log(N + 1) (VK_LD_LEFT_DECAY).                                  *)
(* VKC_LOG_SPLIT: log(u + 2) <= log(N + 1) + log(1 + u/N) for N >= 1 and     *)
(* u >= 0, as u + 2 <= (N + 1) (1 + u/N).                                    *)
(* The side is cut in the middle (VK_LD_LEFT_CUT of                          *)
(* Extras/von_koch_contour.ml), and the integral from 9/20 to 9/20 + i d Th, *)
(* d = 1 or -1, is estimated by VK_LD_LEFT_PIECE of that file with           *)
(*   b(u) = A N / (N + u)^2 (L + c log(1 + u/N)) / (l + c log(u + 2)),       *)
(*   H(u) = -A (L + c (log(1 + u/N) + 1)) / (1 + u/N).                       *)
(* At the height u the kernel is at most A N / (N + u)^2 <= b(u), by         *)
(* VKC_LOG_SPLIT, and (l + c log(u + 2)) b(u) is the derivative of H. So     *)
(* each half is at most C (H(Th) - H(0)), and H(Th) - H(0) is at most        *)
(* -H(0) = A (L + c) <= 3 A L, as c <= 2 c log 2 <= 2 L.                     *)
(* ------------------------------------------------------------------------- *)

let VKC_LOG_SPLIT = prove
 (`!N u. &1 <= N /\ &0 <= u
         ==> log(u + &2) <= log(N + &1) + log(&1 + u / N)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= u / N` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `log(N + &1) + log(&1 + u / N) = log((N + &1) * (&1 + u / N))`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC LOG_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC LOG_MONO_LE_IMP THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(N + &1) * (&1 + u / N) = N + &1 + u + u / N` SUBST1_TAC THENL
   [SUBGOAL_THEN `~(N = &0)` MP_TAC THENL
     [ASM_REAL_ARITH_TAC; CONV_TAC REAL_FIELD];
    ASM_REAL_ARITH_TAC]);;

let VK_LD_LEFT_DECAY = prove
 (`?C. !m K f e.
          vk_admissible m K f /\
          (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\ abs e <= &1
          ==> !k A N Th.
                k holomorphic_on {s | Re s > &0} /\ &0 <= A /\ &1 <= N /\
                &0 <= Th /\
                (!t. norm(k(Cx(&9 / &20) + ii * Cx t))
                     <= A * N / (N + abs t) pow 2)
                ==> norm(path_integral
                          (linepath(Cx(&9 / &20) + ii * Cx Th,
                                    Cx(&9 / &20) + ii * Cx(--Th)))
                          (\s. (Cx e / (s - Cx(&1)) -
                                complex_derivative f s / f s) * k s))
                    <= C * A * (log K + (&m + &1) * log(N + &1))`,
  X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC VK_LD_LEFT_PIECE THEN
  EXISTS_TAC `&6 * C` THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [vk_admissible]) THEN
  MP_TAC(ISPECL
   [`m:num`; `K:real`; `f:complex->complex`; `e:real`;
    `k:complex->complex`; `Th:real`] VK_LD_LEFT_CUT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`m:num`; `K:real`; `f:complex->complex`; `e:real`]) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `lK = log K` THEN ABBREV_TAC `c = &m + &1` THEN
  ABBREV_TAC `L = lK + c * log(N + &1)` THEN
  DISCH_THEN(LABEL_TAC "piece") THEN
  SUBGOAL_THEN `&0 <= lK /\ &0 <= c /\ &1 <= c /\ &0 <= L /\ c <= &2 * L`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= lK /\ &1 <= c /\ &1 / &2 <= log(N + &1)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [EXPAND_TAC "lK" THEN ASM_SIMP_TAC[LOG_POS];
        EXPAND_TAC "c" THEN MP_TAC(SPEC `m:num` REAL_POS) THEN
        REAL_ARITH_TAC;
        TRANS_TAC REAL_LE_TRANS `log(&2)` THEN REWRITE_TAC[LOG_2_BOUNDS] THEN
        MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC];
      SUBGOAL_THEN `c * &1 / &2 <= c * log(N + &1)` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. abs d = &1
        ==> norm(path_integral
                  (linepath(Cx(&9 / &20),Cx(&9 / &20) + ii * Cx(d * Th)))
                  (\s. (Cx e / (s - Cx(&1)) -
                        complex_derivative f s / f s) * k s))
            <= C * &3 * A * L`
  (fun th -> MP_TAC(SPEC `&1` th) THEN MP_TAC(SPEC `-- &1` th)) THENL
   [X_GEN_TAC `d:real` THEN DISCH_TAC THEN
    REMOVE_THEN "piece" (MP_TAC o SPECL
     [`k:complex->complex`;
      `\u. A * N / (N + u) pow 2 *
           (L + c * log(&1 + u / N)) / (lK + c * log(u + &2))`;
      `\u. --(A * (L + c * (log(&1 + u / N) + &1)) / (&1 + u / N))`;
      `&0`; `Th:real`; `d:real`]) THEN
    ASM_REWRITE_TAC[REAL_LE_REFL; REAL_MUL_RZERO; COMPLEX_MUL_RZERO;
                    COMPLEX_ADD_RID] THEN
    ANTS_TAC THENL
     [X_GEN_TAC `u:real` THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `&0 <= u / N /\ &0 < lK + c * log(u + &2) /\
        lK + c * log(u + &2) <= L + c * log(&1 + u / N)`
      STRIP_ASSUME_TAC THENL
       [REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
          MATCH_MP_TAC REAL_LET_ADD THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
           [ASM_REAL_ARITH_TAC;
            MATCH_MP_TAC LOG_POS_LT THEN ASM_REAL_ARITH_TAC];
          MP_TAC(SPECL [`N:real`; `u:real`] VKC_LOG_SPLIT) THEN
          ASM_REWRITE_TAC[] THEN
          DISCH_THEN(MP_TAC o MATCH_MP REAL_LE_LMUL o
            CONJ (ASSUME `&0 <= c`)) THEN
          EXPAND_TAC "L" THEN REAL_ARITH_TAC];
        ALL_TAC] THEN
      CONJ_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `(d:real) * u`) THEN
        ASM_REWRITE_TAC[REAL_ABS_MUL; REAL_MUL_LID] THEN
        ASM_SIMP_TAC[REAL_ARITH `&0 <= u ==> abs u = u`] THEN
        MATCH_MP_TAC(REAL_ARITH `a <= b ==> n <= a ==> n <= b`) THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
        GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN
        ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_MUL_LID] THEN
        MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_LE_POW_2] THEN
        ASM_REAL_ARITH_TAC;
        REAL_DIFF_TAC THEN
        SUBGOAL_THEN
         `~(N = &0) /\ ~(N + u = &0) /\ ~(&1 + u / N = &0) /\
          ~(lK + c * log(u + &2) = &0)`
        MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> &0 < &1 + x`] THEN
        CONV_TAC REAL_FIELD];
      ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `a <= b ==> n <= a ==> n <= b`) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_ARITH `&0 / N = &0`; REAL_ADD_RID; LOG_1; REAL_ADD_LID;
                REAL_MUL_RID; REAL_DIV_1] THEN
    SUBGOAL_THEN `&0 <= Th / N` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= u /\ v <= d ==> --u - --v <= d`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_DIV THEN
      CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
      MATCH_MP_TAC REAL_LE_ADD THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPEC `&1 + Th / N` LOG_POS) THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_ARITH `&3 * A * L = A * &3 * L`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
    REWRITE_TAC[REAL_ABS_NEG; REAL_ABS_NUM; REAL_MUL_LID; REAL_MUL_LNEG] THEN
    MATCH_MP_TAC(NORM_ARITH
     `&2 * e <= d
      ==> norm b <= e ==> norm a <= e ==> norm(b - a:complex) <= d`) THEN
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The zeros, with the weights of a kernel of quadratic decay: for N >= 1    *)
(* the sum of the m(rho) N / (N + |rho|)^2 over the zeros rho of f with      *)
(* |Im rho| < Th is at most C (log K + (m + 1) log(N + 1)), for every Th     *)
(* (VK_LD_ZERO_DECAY). Let n = floor(N) + 1, so that N < n <= 2 N. These     *)
(* zeros are among those with |Im rho| < n and those with                    *)
(* n <= |Im rho| < max(Th,n). For the first, N / (N + |rho|)^2 <= 1 / N, and *)
(* their orders add up to at most C1 n (log K + (m + 1) log(n + 2))          *)
(* (VK_LD_ZERO_COUNT of Extras/von_koch_contour.ml). For the second,         *)
(* N / (N + |rho|)^2 <= N / |rho|^2, and the sum of the m(rho) / |rho|^2     *)
(* over them is at most C2 (log K + (m + 1) log(n + 2)) / n (VK_LD_ZERO_TAIL *)
(* of that file). As n + 2 <= N + 3 <= (N + 1)^2, we have                    *)
(* log(n + 2) <= 2 log(N + 1), and the two are at most                       *)
(* 4 |C1| (log K + (m + 1) log(N + 1)) and                                   *)
(* 2 |C2| (log K + (m + 1) log(N + 1)).                                      *)
(* ------------------------------------------------------------------------- *)

let VK_LD_ZERO_DECAY = prove
 (`?C. !m K f.
          vk_admissible m K f /\
          (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2)
          ==> !N Th. &1 <= N
                     ==> sum {z | f z = Cx(&0) /\ &0 < Re z /\ abs(Im z) < Th}
                             (\z. &(vk_order f z) * N / (N + norm z) pow 2)
                         <= C * (log K + (&m + &1) * log(N + &1))`,
  X_CHOOSE_THEN `C1:real` (LABEL_TAC "count") VK_LD_ZERO_COUNT THEN
  X_CHOOSE_THEN `C2:real` (LABEL_TAC "tail") VK_LD_ZERO_TAIL THEN
  EXISTS_TAC `&4 * abs C1 + &2 * abs C2` THEN
  MAP_EVERY X_GEN_TAC [`m:num`; `K:real`; `f:complex->complex`] THEN
  DISCH_THEN(fun th ->
    REMOVE_THEN "count" (LABEL_TAC "count" o C MATCH_MP th) THEN
    REMOVE_THEN "tail" (LABEL_TAC "tail" o C MATCH_MP th) THEN
    ASSUME_TAC(MATCH_MP VK_LD_ZEROS_FINITE th) THEN
    STRIP_ASSUME_TAC th) THEN
  MAP_EVERY X_GEN_TAC [`N:real`; `Th:real`] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [vk_admissible]) THEN
  MP_TAC(SPEC `N:real` FLOOR_POS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  MP_TAC(SPEC `N:real` FLOOR) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REMOVE_THEN "count" (MP_TAC o SPEC `n + 1`) THEN
  REMOVE_THEN "tail" (MP_TAC o SPECL [`n + 1`; `max Th (&(n + 1))`]) THEN
  ANTS_TAC THENL [CONJ_TAC THENL [ARITH_TAC; REAL_ARITH_TAC]; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
  ABBREV_TAC `nn = &n + &1` THEN
  SUBGOAL_THEN `&0 < N /\ N <= nn /\ nn <= &2 * N /\ &0 < nn`
  STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `nn:real`) THEN
  ABBREV_TAC
   `Z1 = {z | (f:complex->complex) z = Cx(&0) /\ &0 < Re z /\
              abs(Im z) < nn}` THEN
  ABBREV_TAC
   `Zt = {z | (f:complex->complex) z = Cx(&0) /\ &0 < Re z /\
              nn <= abs(Im z) /\ abs(Im z) < max Th nn}` THEN
  SUBGOAL_THEN `FINITE(Zt:complex->bool) /\ DISJOINT Z1 Zt`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `max Th nn`) THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
      EXPAND_TAC "Zt" THEN SET_TAC[];
      MAP_EVERY EXPAND_TAC ["Z1"; "Zt"] THEN
      REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_ELIM_THM;
                  NOT_IN_EMPTY] THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `LL = log K + (&m + &1) * log(nn + &2)` THEN
  ABBREV_TAC `L = log K + (&m + &1) * log(N + &1)` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= LL /\ LL <= &2 * L` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `&0 <= log K /\ &0 <= &m + &1 /\ &0 <= log(nn + &2) /\
      log(nn + &2) <= &2 * log(N + &1)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[LOG_POS; REAL_ARITH `&0 < nn ==> &1 <= nn + &2`] THEN
      CONJ_TAC THENL
       [MP_TAC(SPEC `m:num` REAL_POS) THEN REAL_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(SPECL [`nn + &2`; `(N + &1) pow 2`] LOG_MONO_LE_IMP) THEN
      ASM_SIMP_TAC[LOG_POW; REAL_ARITH `&0 < N ==> &0 < N + &1`] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      MP_TAC(SPECL [`N - &1`; `N + &2`] REAL_LE_MUL) THEN
      ASM_REAL_ARITH_TAC;
      SUBGOAL_THEN
       `&0 <= (&m + &1) * log(nn + &2) /\
        (&m + &1) * log(nn + &2) <= (&m + &1) * &2 * log(N + &1)`
      MP_TAC THENL
       [ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_LMUL]; ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `inv N * sum Z1 (\z. &(vk_order f z)) +
    N * sum Zt (\z. &(vk_order f z) / norm z pow 2)` THEN
  CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS
     `sum (Z1 UNION Zt)
          (\z. &(vk_order f z) * N / (N + norm z) pow 2)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
      ASM_SIMP_TAC[FINITE_UNION; REAL_LE_DIV; REAL_LE_MUL; REAL_POS;
                   REAL_LE_POW_2; REAL_LT_IMP_LE] THEN
      MAP_EVERY EXPAND_TAC ["Z1"; "Zt"] THEN
      REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN GEN_TAC THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[SUM_UNION] THEN
    REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC REAL_LE_ADD2 THEN
    CONJ_TAC THEN MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `z:complex` THENL
     [DISCH_TAC THEN
      TRANS_TAC REAL_LE_TRANS `&(vk_order f z) * N / N pow 2` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[real_div] THEN
        REPEAT(MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
         [REWRITE_TAC[REAL_POS] THEN ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
        MATCH_MP_TAC REAL_LE_INV2 THEN ASM_SIMP_TAC[REAL_POW_LT] THEN
        MATCH_MP_TAC REAL_POW_LE2 THEN
        MP_TAC(ISPEC `z:complex` NORM_POS_LE) THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC `&0 < N` THEN
        CONV_TAC REAL_FIELD];
      EXPAND_TAC "Zt" THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      MP_TAC(SPEC `z:complex` COMPLEX_NORM_GE_RE_IM) THEN STRIP_TAC THEN
      REWRITE_TAC[real_div; REAL_ARITH `(N:real) * m * x = m * N * x`] THEN
      REPEAT(MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [REWRITE_TAC[REAL_POS] THEN ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
      MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LT; MATCH_MP_TAC REAL_POW_LE2] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `inv N * (abs C1 * (&2 * N) * LL) + N * (abs C2 * LL / N)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE] THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
       `s <= a ==> a <= b ==> s <= b`)) THEN
      MATCH_MP_TAC REAL_LE_LMUL_ABS THEN
      ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_RMUL; REAL_LT_IMP_LE];
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
       `s <= a ==> a <= b ==> s <= b`)) THEN
      MATCH_MP_TAC REAL_LE_LMUL_ABS THEN
      ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE] THEN
      REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_SIMP_TAC[REAL_LE_INV2]];
    SUBGOAL_THEN
     `inv N * (abs C1 * (&2 * N) * LL) + N * (abs C2 * LL / N) =
      (&2 * abs C1 + abs C2) * LL`
    SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < N` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    REWRITE_TAC[REAL_ARITH
     `(&4 * a + &2 * b) * (L:real) = (&2 * a + b) * &2 * L`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The theorem for a kernel of quadratic decay. Let c = m + 1, l = log K     *)
(* and L = l + c log(N + 1).                                                 *)
(* VKC_LARGE_HEIGHT: for c >= 1, K >= 1, R >= 0 and d > 0 there is T0 >= 6   *)
(* such that R / Th + 4 (C (l + c log(T0 + 2))^2 + 1) R / Th^2 <= d for all  *)
(* Th >= T0. Indeed l + c log(T0 + 2) <= c log(K (T0 + 2)), and              *)
(* log(y)^2 <= 4 y (LOG_POW_LE_SQRT) for y = K (T0 + 2) <= 2 K T0 gives      *)
(* C (l + c log(T0 + 2))^2 <= Q T0 with Q = 8 |C| c^2 K; so the sum is at    *)
(* most (1 + 4 (Q + 1)) R / Th, and T0 = 6 + (1 + 4 (Q + 1)) R / d will do.  *)
(* VON_KOCH_GENERAL_KERNEL: it is enough to show that |S - e k(1)| is at     *)
(* most Z for every Z > (|C2| + |C3|) A L. Let d = Z - (|C2| + |C3|) A L,    *)
(* let T0 be as in VKC_LARGE_HEIGHT for the constant C1 of                   *)
(* VK_LD_GOOD_HEIGHT, and let Th be a good height between T0 and T0 + 1,     *)
(* where f'/f is at most B = C1 (l + c log(T0 + 2))^2 on both horizontal     *)
(* sides. The kernel is at most X = R / Th^2 there, as |s| >= Th and R >= 0  *)
(* (the hypothesis in the strip at s = 1). The explicit formula for the      *)
(* kernel (VK_LD_EXPLICIT) and the hypothesis on S at Th give by VK_COMBINE  *)
(*   |S - (e k(1) - Z0)| <= R / Th + 4 (B + 1) X + |Il|,                     *)
(* where Z0 is the sum of the m(rho) k(rho) over the zeros with              *)
(* |Im rho| < Th and Il the integral over the left side. Here                *)
(* R / Th + 4 (B + 1) X <= d; |Il| <= C2 A L (VK_LD_LEFT_DECAY, as           *)
(* |s| >= |t| for s = 9/20 + i t); and |Z0| <= C3 A L (VK_LD_ZERO_DECAY, as  *)
(* the zeros lie on the line Re s = 1/2, where the kernel is at most         *)
(* A N / (N + |rho|)^2).                                                     *)
(* ------------------------------------------------------------------------- *)

let VKC_LARGE_HEIGHT = prove
 (`!C c K R d.
        &1 <= c /\ &1 <= K /\ &0 <= R /\ &0 < d
        ==> ?T0. &6 <= T0 /\
                 !Th. T0 <= Th
                      ==> R / Th +
                          &4 * (C * (log K + c * log(T0 + &2)) pow 2 + &1) *
                          R / Th pow 2 <= d`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `Q = &8 * abs C * c pow 2 * K` THEN
  ABBREV_TAC `T0 = &6 + ((&1 + &4 * (Q + &1)) * R) / d` THEN
  EXISTS_TAC `T0:real` THEN
  SUBGOAL_THEN `&0 <= Q` ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    REWRITE_TAC[REAL_ABS_POS; REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= ((&1 + &4 * (Q + &1)) * R) / d` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN
    CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&6 <= T0` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `Th:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < Th /\ &1 <= Th /\ &0 <= R / Th pow 2`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_DIV; REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `C * (log K + c * log(T0 + &2)) pow 2 <= Q * T0`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `&0 <= log K /\ &0 <= log(T0 + &2) /\
      log(K * (T0 + &2)) = log K + log(T0 + &2) /\
      &1 <= K * (T0 + &2) /\ K * (T0 + &2) <= K * &2 * T0`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC LOG_MUL THEN ASM_REAL_ARITH_TAC;
        GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
        MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    MP_TAC(SPECL [`1`; `K * (T0 + &2)`] LOG_POW_LE_SQRT) THEN
    ASM_REWRITE_TAC[REAL_POW_1] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `&0 <= log K + c * log(T0 + &2) /\
      log K + c * log(T0 + &2) <= c * &2 * sqrt(K * (T0 + &2))`
    MP_TAC THENL
     [SUBGOAL_THEN
       `&0 <= c * log(T0 + &2) /\ &1 * log K <= c * log K /\
        c * (log K + log(T0 + &2)) <= c * &2 * sqrt(K * (T0 + &2))`
      MP_TAC THENL
       [ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_RMUL; REAL_LE_LMUL;
                     REAL_ARITH `&1 <= c ==> &0 <= c`];
        ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `2` o MATCH_MP REAL_POW_LE2) THEN
    ASM_SIMP_TAC[REAL_POW_MUL; SQRT_POW_2;
                 REAL_ARITH `&1 <= y ==> &0 <= y`] THEN
    DISCH_TAC THEN
    TRANS_TAC REAL_LE_TRANS `abs C * c pow 2 * &4 * K * &2 * T0` THEN
    CONJ_TAC THENL [ALL_TAC; EXPAND_TAC "Q" THEN REAL_ARITH_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL_ABS THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
     `p <= q ==> q <= r ==> p <= r`)) THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    REPEAT(MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_LE_POW_2] THEN REAL_ARITH_TAC; ALL_TAC]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `Q * T0 <= Q * Th` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `R / Th + &4 * ((Q + &1) * Th) * R / Th pow 2` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[REAL_LE_LADD] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN
     `R / Th + &4 * ((Q + &1) * Th) * R / Th pow 2 =
      ((&1 + &4 * (Q + &1)) * R) / Th`
    SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < Th` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
    ASM_SIMP_TAC[GSYM REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC]);;

let VON_KOCH_GENERAL_KERNEL = prove
 (`?C. !m K f e k A N R S.
        vk_admissible m K f /\
        (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\ abs e <= &1 /\
        k holomorphic_on {s | Re s > &0} /\ &0 <= A /\ &1 <= N /\
        (!s. Re s = &9 / &20 \/ Re s = &1 / &2
             ==> norm(k s) <= A * N / (N + norm s) pow 2) /\
        (!s. &9 / &20 <= Re s /\ Re s <= &2
             ==> norm(k s) <= R / norm s pow 2) /\
        (!Th. &6 <= Th
              ==> norm(path_integral
                        (linepath(Cx(&2) + ii * Cx(--Th),
                                  Cx(&2) + ii * Cx Th))
                        (\s. (Cx e / (s - Cx(&1)) -
                              complex_derivative f s / f s) * k s) -
                       Cx(&2) * Cx pi * ii * S) <= R / Th)
        ==> norm(S - Cx e * k(Cx(&1)))
            <= C * A * (log K + (&m + &1) * log(N + &1))`,
  X_CHOOSE_THEN `C1:real` (LABEL_TAC "good") VK_LD_GOOD_HEIGHT THEN
  X_CHOOSE_THEN `C2:real` (LABEL_TAC "left") VK_LD_LEFT_DECAY THEN
  X_CHOOSE_THEN `C3:real` (LABEL_TAC "zeros") VK_LD_ZERO_DECAY THEN
  EXISTS_TAC `abs C2 + abs C3` THEN REPEAT GEN_TAC THEN
  INTRO_TAC "adm zer e holo A N line strip perron" THEN
  USE_THEN "adm" (ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [vk_admissible]) THEN
  ABBREV_TAC `c = &m + &1` THEN
  ABBREV_TAC `L = log K + c * log(N + &1)` THEN
  SUBGOAL_THEN `&1 <= c /\ &0 <= L` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["L"; "c"] THEN
    MAP_EVERY UNDISCH_TAC [`&1 <= K`; `&1 <= N`] THEN
    SMT_TAC[LOG_POS; REAL_POS; REAL_LE_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= A * L` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= R` ASSUME_TAC THENL
   [USE_THEN "strip" (MP_TAC o SPEC `Cx(&1)`) THEN
    REWRITE_TAC[RE_CX; COMPLEX_NORM_CX; REAL_ABS_NUM; REAL_POW_ONE;
                REAL_DIV_1] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN CONV_TAC NORM_ARITH;
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [REAL_LE_TRANS_LTE] THEN X_GEN_TAC `Z:real` THEN
  DISCH_TAC THEN
  MP_TAC(SPECL
   [`C1:real`; `c:real`; `K:real`; `R:real`;
    `Z - (abs C2 + abs C3) * A * L`] VKC_LARGE_HEIGHT) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `T0:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "height"))) THEN
  REMOVE_THEN "good" (MP_TAC o SPECL
   [`m:num`; `K:real`; `f:complex->complex`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `T0:real`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Th:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `&2 <= Th /\ &6 <= Th /\ &0 < Th /\ &0 <= Th`
  STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REMOVE_THEN "height" (MP_TAC o SPEC `Th:real`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!s. &9 / &20 <= Re s /\ Re s <= &2 /\ abs(Im s) = Th
        ==> norm((k:complex->complex) s) <= R / Th pow 2`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC REAL_LE_TRANS `R / norm(s:complex) pow 2` THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[real_div] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN ASM_SIMP_TAC[REAL_POW_LT] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN
    MP_TAC(SPEC `s:complex` COMPLEX_NORM_GE_RE_IM) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`m:num`; `K:real`; `f:complex->complex`; `e:real`;
    `k:complex->complex`; `Th:real`;
    `C1 * (log K + c * log(T0 + &2)) pow 2`; `(R:real) / Th pow 2`]
   VK_LD_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `u:real` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `u:real`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[RE_ADD; RE_SUB; IM_ADD; IM_SUB; RE_CX; IM_CX; RE_MUL_II;
                IM_MUL_II] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "perron" (MP_TAC o SPEC `Th:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
    MP_TAC(MATCH_MP VK_COMBINE (CONJ th1 th2)))) THEN
  MATCH_MP_TAC(NORM_ARITH
   `!t i. norm(z:complex) <= t /\ il <= i /\ r + x <= Z - (i + t)
          ==> norm(w - (a - z)) <= r + x + il ==> norm(w - a) <= Z`) THEN
  MAP_EVERY EXISTS_TAC [`abs C3 * A * L`; `abs C2 * A * L`] THEN
  REPEAT CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS
     `A * sum {z | f z = Cx(&0) /\ &0 < Re z /\ abs(Im z) < Th}
              (\z. &(vk_order f z) * N / (N + norm z) pow 2)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC VSUM_NORM_LE THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC VK_LD_ZEROS_FINITE THEN
        MAP_EVERY EXISTS_TAC [`m:num`; `K:real`] THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `z:complex` THEN REWRITE_TAC[IN_ELIM_THM] THEN
      STRIP_TAC THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
      GEN_REWRITE_TAC RAND_CONV
       [REAL_ARITH `(A:real) * m * w = m * A * w`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
      USE_THEN "line" MATCH_MP_TAC THEN DISJ2_TAC THEN
      USE_THEN "zer" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[REAL_ARITH `abs C3 * A * L = A * abs C3 * L`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      REMOVE_THEN "zeros" (MP_TAC o SPECL
       [`m:num`; `K:real`; `f:complex->complex`]) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`N:real`; `Th:real`]) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REAL_ARITH `a <= b ==> n <= a ==> n <= b`) THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_ABS_LE]];
    REMOVE_THEN "left" (MP_TAC o SPECL
     [`m:num`; `K:real`; `f:complex->complex`; `e:real`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`k:complex->complex`; `A:real`; `N:real`; `Th:real`]) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `t:real` THEN
      ABBREV_TAC `s = Cx(&9 / &20) + ii * Cx t` THEN
      SUBGOAL_THEN `Re s = &9 / &20 /\ Im s = t` STRIP_ASSUME_TAC THENL
       [EXPAND_TAC "s" THEN
        REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II;
                    IM_MUL_II] THEN
        REAL_ARITH_TAC;
        ALL_TAC] THEN
      TRANS_TAC REAL_LE_TRANS `A * N / (N + norm(s:complex)) pow 2` THEN
      ASM_SIMP_TAC[] THEN REWRITE_TAC[real_div] THEN
      REPEAT(MATCH_MP_TAC REAL_LE_LMUL THEN
             CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
      MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LT; MATCH_MP_TAC REAL_POW_LE2] THEN
      MP_TAC(SPEC `s:complex` COMPLEX_NORM_GE_RE_IM) THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH `a <= b ==> n <= a ==> n <= b`) THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_ABS_LE]];
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The theorem with the Cesaro weight: VON_KOCH_GENERAL_KERNEL for the       *)
(* kernel E with N = 1, A = 81 sqrt x, R = 384 c x^2 and S the sum of the    *)
(* a(n) (1 - n/x), where c = m + 1 and l = log K. The hypotheses are         *)
(* VKC_KERNEL_HOLOMORPHIC, VKC_KERNEL_DECAY, VKC_KERNEL_STRIP (and           *)
(* x^2 <= R) and VK_CESARO_RIGHT_EDGE (as |a(n)| <= c Lambda(n));            *)
(* E(1) = x / 2 (VKC_KERNEL_AT_1); and the bound C 81 sqrt x (l + c log 2)   *)
(* is at most 81 |C| sqrt x (l + c), as log 2 <= 1.                          *)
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
  X_CHOOSE_TAC `C:real` VON_KOCH_GENERAL_KERNEL THEN
  EXISTS_TAC `&81 * abs C` THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `&0 < x /\ &0 <= sqrt x /\ &0 <= log K /\ &0 <= &m /\ &0 <= log(&2) /\
    log(&2) <= &1`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LE; LOG_POS; LOG_2_BOUNDS; REAL_POS;
                 REAL_ARITH `&1 <= x ==> &0 <= x`] THEN
    MP_TAC LOG_2_BOUNDS THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`m:num`; `K:real`; `f:complex->complex`; `e:real`;
    `\s. cexp(s * Cx(log x)) / (s * (s + Cx(&1)))`;
    `&81 * sqrt x`; `&1`; `&384 * (&m + &1) * x pow 2`;
    `vsum {n | 1 <= n /\ &n <= x} (\n. a n * Cx(&1 - &n / x))`]) THEN
  ASM_SIMP_TAC[vk_admissible; VKC_KERNEL_HOLOMORPHIC; VKC_KERNEL_AT_1;
               GSYM CX_MUL; REAL_LE_REFL] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC VKC_KERNEL_DECAY THEN ASM_REAL_ARITH_TAC;
      X_GEN_TAC `s:complex` THEN STRIP_TAC THEN
      TRANS_TAC REAL_LE_TRANS `x pow 2 / norm(s:complex) pow 2` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC VKC_KERNEL_STRIP THEN ASM_REAL_ARITH_TAC;
        REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
        REWRITE_TAC[REAL_LE_INV_EQ; REAL_LE_POW_2] THEN
        MP_TAC(SPECL [`&384 * (&m + &1) - &1`; `(x:real) pow 2`]
          REAL_LE_MUL) THEN
        REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC];
      X_GEN_TAC `Th:real` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`f:complex->complex`; `a:num->complex`; `e:real`; `&m + &1`]
       VK_CESARO_RIGHT_EDGE) THEN
      ASM_REWRITE_TAC[] THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPECL [`x:real`; `Th:real`]) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
      REWRITE_TAC[real_div] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `a <= b ==> n <= a ==> n <= b`) THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  REWRITE_TAC[REAL_ARITH
   `(&81 * a) * s * l = a * (&81 * s) * (l:real)`] THEN
  MATCH_MP_TAC REAL_LE_LMUL_ABS THEN
  SUBGOAL_THEN
   `&0 <= (&m + &1) * log(&2) /\ (&m + &1) * log(&2) <= (&m + &1) * &1`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL; MATCH_MP_TAC REAL_LE_LMUL] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL; MATCH_MP_TAC REAL_LE_LMUL] THEN
  ASM_REAL_ARITH_TAC);;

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
