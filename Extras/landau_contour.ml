(* ========================================================================= *)
(* The contour of Landau's formula on the zeros of the Riemann zeta          *)
(* function: the residue theorem for a logarithmic derivative on a box, the  *)
(* right side of the box and its horizontal sides.                           *)
(*                                                                           *)
(*   LF_BOX_RESIDUES                                                         *)
(*     |- !m K f k c d.                                                      *)
(*          vk_admissible m K f /\                                           *)
(*          (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\            *)
(*          k holomorphic_on {s | Re s > &0} /\ c < d /\                     *)
(*          (!u. &9 / &20 <= u /\ u <= &2                                    *)
(*               ==> ~(f(Cx u + ii * Cx c) = Cx(&0)) /\                      *)
(*                   ~(f(Cx u + ii * Cx d) = Cx(&0)))                        *)
(*          ==> ((\s. complex_derivative f s / f s * k s) has_path_integral  *)
(*               Cx(&2) * Cx pi * ii *                                       *)
(*               vsum {z | f z = Cx(&0) /\ &0 < Re z /\                      *)
(*                         c < Im z /\ Im z < d}                             *)
(*                    (\z. Cx(&(vk_order f z)) * k z))                       *)
(*              (rh_rectangle_path (&9 / &20) (&2) c d)                      *)
(*   LF_RIGHT_SIDE                                                           *)
(*     |- !a x. (!n. 1 <= n ==> norm(a n) <= mangoldt n) /\ &0 < x           *)
(*              ==> ?B. !c d.                                                *)
(*                        norm(path_integral                                 *)
(*                              (linepath(Cx(&2) + ii * Cx c,                *)
(*                                        Cx(&2) + ii * Cx d))               *)
(*                              (\s. dseries a s * Cx x cpow s) -            *)
(*                             ii * Cx(d - c) * vsum {n | &n = x} a)         *)
(*                        <= B                                               *)
(*   LF_HORIZONTAL                                                           *)
(*     |- !x. &1 < x                                                         *)
(*            ==> ?C. !m K f T.                                              *)
(*                      vk_admissible m K f /\                               *)
(*                      (!s. f s = Cx(&0) /\ &0 < Re s                       *)
(*                           ==> Re s = &1 / &2) /\                          *)
(*                      (!u. &9 / &20 <= u /\ u <= &2                        *)
(*                           ==> ~(f(Cx u + ii * Cx T) = Cx(&0)))            *)
(*                      ==> norm(path_integral                               *)
(*                                (linepath(Cx(&9 / &20) + ii * Cx T,        *)
(*                                          Cx(&2) + ii * Cx T))             *)
(*                                (\s. complex_derivative f s / f s *        *)
(*                                     Cx x cpow s))                         *)
(*                          <= C * (log K + (&m + &1) * log(abs T + &2))     *)
(*                                                                           *)
(* In the usual notation. Landau's formula says that for a fixed real x > 1  *)
(* the sum of x^rho over the zeros rho of the Riemann zeta function with     *)
(* 0 < Im rho <= T, counted with their orders, is                            *)
(*   -(T / 2 pi) Lambda(x) + O(log T),                                       *)
(* where Lambda(x) is the von Mangoldt function at x if x is a natural       *)
(* number, and 0 otherwise: the sum is of the size T exactly when x is a     *)
(* power of a prime. It is proved in Extras/landau_formula.ml, for the zeros *)
(* on the critical line, which by the Riemann hypothesis are all the zeros   *)
(* of the critical strip, by the integral of Z'/Z(s) x^s,                    *)
(* Z(s) = (s - 1) zeta(s), over the boundary of a box [9/20,2] x [c,d]. This *)
(* file has the three parts of that contour integration which do not depend  *)
(* on the functional equation:                                               *)
(* - The residue theorem: for a function f as below and a kernel k that is   *)
(*   holomorphic in the half-plane Re s > 0, the integral of f'/f k over the *)
(*   boundary of the box is 2 pi i times the sum of m(z) k(z) over the zeros *)
(*   z of f with c < Im z < d, where m(z) is the order of the zero, if f has *)
(*   no zero on the lower and the upper side of the box.                     *)
(* - The right side: for a Dirichlet series D with coefficients a(n),        *)
(*   |a(n)| <= Lambda(n), and a real x > 0, the integral of D(s) x^s from    *)
(*   2 + i c to 2 + i d is i (d - c) a(x) + O(1) if x is a natural number,   *)
(*   and O(1) otherwise; the bound depends on a and x only. For Z,           *)
(*   Z'/Z(s) = 1/(s - 1) - D(s) with a = Lambda: this side gives the main    *)
(*   term of the formula.                                                    *)
(* - The horizontal sides: for x > 1 the integral of f'/f(s) x^s from        *)
(*   9/20 + i T to 2 + i T is at most C (log K + (m + 1) log(|T| + 2)) in    *)
(*   absolute value, at every real height T at which f has no zero on the    *)
(*   segment, with a constant C that depends on x only. LF_HORIZONTAL_KERNEL *)
(*   is the same for any kernel in the place of x^s, with one constant for   *)
(*   all kernels:                                                            *)
(*                                                                           *)
(*   LF_HORIZONTAL_KERNEL                                                    *)
(*     |- ?C. !m K f k k' b t M.                                             *)
(*          vk_admissible m K f /\                                           *)
(*          (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\            *)
(*          &1 <= b /\ b <= &2 /\                                            *)
(*          (!u. &9 / &20 <= u /\ u <= b                                     *)
(*               ==> ~(f(Cx u + ii * Cx t) = Cx(&0))) /\                     *)
(*          (!s. &9 / &20 <= Re s /\ Re s <= b /\                            *)
(*               abs(Im s - t) <= &7 / &4                                    *)
(*               ==> (k has_complex_derivative k' s) (at s) /\               *)
(*                   norm(k s) <= M /\ norm(k' s) <= M)                      *)
(*          ==> norm(path_integral                                           *)
(*                    (linepath(Cx(&9 / &20) + ii * Cx t,Cx b + ii * Cx t))  *)
(*                    (\s. complex_derivative f s / f s * k s))              *)
(*              <= C * M * (log K + (&m + &1) * log(abs t + &2))             *)
(*                                                                           *)
(* The functions f. An entire function f is admissible with the exponent m   *)
(* and the constant K (vk_admissible m K f of Extras/von_koch_zeta.ml) if    *)
(* |f(s)| <= K (|s| + 1)^m in the half-plane Re s >= 1/10, K >= 1, and       *)
(* |f| >= 1/4 on the line Re s = 2; vk_order f z is the order of f at z. The *)
(* first and the third lemma are for an admissible f whose zeros in the      *)
(* half-plane Re s > 0 lie on the line Re s = 1/2. For Z, which is           *)
(* admissible with m = 2 and K = 12 (VK_XI_ADMISSIBLE), that is the Riemann  *)
(* hypothesis, a theorem of this repository (RH_MAIN_RIEMANN_HYPOTHESIS of   *)
(* RH/riemann_hypothesis.ml, in the form VK_XI_ZERO_HALF of                  *)
(* Extras/von_koch_zeta.ml); here it is a hypothesis on the variable f, and  *)
(* the lemmas are general. The second lemma is about Dirichlet series and    *)
(* has no such hypothesis. Landau's formula itself needs no hypothesis in    *)
(* the books (E. Landau, "Ueber die Nullstellen der Zetafunktion",           *)
(* Mathematische Annalen 71 (1912), 548-564); its proof in this repository   *)
(* uses the Riemann hypothesis, in these two lemmas and on the left side of  *)
(* the box. In the statements:                                               *)
(*                                                                           *)
(* - Cx embeds the real numbers in the complex numbers, ii is the imaginary  *)
(*   unit and w cpow z is the power w^z of HOL Light, exp(z log w) for w     *)
(*   other than 0 (Multivariate/transcendentals.ml); vsum is a finite sum of *)
(*   complex numbers.                                                        *)
(* - rh_rectangle_path a b c d (RH/rh_rectangle.ml) is the boundary of the   *)
(*   rectangle [a,b] x [c,d], run through counterclockwise from a + i c;     *)
(*   linepath(p,q) is the segment from p to q; has_path_integral and         *)
(*   path_integral are the integral along a path (Multivariate/cauchy.ml).   *)
(* - dseries a s is the sum of the a(n) / n^s over n >= 1                    *)
(*   (Sieve/dseries.ml), and mangoldt is the von Mangoldt function           *)
(*   (Examples/mangoldt.ml).                                                 *)
(* - {n | &n = x} is the set of the natural numbers equal to the real number *)
(*   x: the one number x, or no number (LF_NUM_EQ_FINITE). So the sum of a   *)
(*   over it is a(x) if x is a natural number and 0 otherwise.               *)
(* - In LF_RIGHT_SIDE the two heights c and d are any real numbers, in       *)
(*   either order.                                                           *)
(* - The integrals of the second and of the third statement exist            *)
(*   (LF_RIGHT_INTEGRABLE; LF_LD_KERNEL_INTEGRABLE, as f has no zero on the  *)
(*   segment); in the first statement that is part of has_path_integral.     *)
(* - The constants B and C are only said to exist.                           *)
(*                                                                           *)
(* The proofs, in the order of the file.                                     *)
(*                                                                           *)
(* The box. VK_LD_RESIDUES of Extras/von_koch_contour.ml is the residue      *)
(* theorem for the rectangles [9/20,2] x [-Th,Th], which are symmetric about *)
(* the real axis. The box [9/20,2] x [c,d] is such a rectangle moved up by   *)
(* t = (c + d)/2, with Th = (d - c)/2: the function g(s) = f(s + i t) is     *)
(* admissible, its zeros are those of f moved down by t, g'(s) = f'(s + i t) *)
(* (LW_SHIFT_ADMISSIBLE, LW_SHIFT_ZEROS, LW_SHIFT_DERIVATIVE of              *)
(* Extras/littlewood_cesaro.ml), and the order of g at z is the order of f   *)
(* at z + i t (LF_ORDER_SHIFT). A path integral does not change if the path  *)
(* is translated and the integrand is composed with the translation back     *)
(* (LF_PATH_INTEGRAL_TRANSLATE), and the boundary of the symmetric rectangle *)
(* translated by i t is the boundary of the box (LF_RECTANGLE_TRANSLATE). So *)
(* the theorem for g and the kernel k(s + i t) is the theorem for f and k on *)
(* the box.                                                                  *)
(*                                                                           *)
(* The right side. D(s) x^s is the sum of the a(n) (x/n)^s. The term with    *)
(* n = x, if there is one, is the constant a(x), with the primitive a(x) s;  *)
(* every other term has the primitive a(n) (x/n)^s / log(x/n). The numbers   *)
(* 1/|log x - log n| are bounded (LF_RIGHT_GAP), so that with                *)
(* b(n) = a(n) / (log x - log n), and b(n) = 0 for n = x, the Dirichlet      *)
(* series G of b converges for Re s > 1 and is bounded on the line Re s = 2, *)
(* and G(s) x^s + v s is a primitive of D(s) x^s in the half-plane           *)
(* Re s > 1, v being the sum of a over the n with n = x (LF_RIGHT_INTEGRAL:  *)
(* the derivative of a Dirichlet series is HAS_COMPLEX_DERIVATIVE_DSERIES of *)
(* Sieve/dseries.ml). The integral from 2 + i c to 2 + i d is the difference *)
(* of the values of the primitive: i (d - c) v, and two values of G(s) x^s,  *)
(* each at most B x^2 in absolute value. No Perron formula is used.          *)
(*                                                                           *)
(* The horizontal sides. The local formula VK_LOCAL of                       *)
(* Extras/von_koch_zeta.ml gives, about the point 2 + i t, a list            *)
(* rho_1, ..., rho_n of the zeros of f in the disc of radius 7/4, with       *)
(* n <= L = C (log K + (m + 1) log(|t| + 2)), such that in the disc of       *)
(* radius 33/20, which contains the segment from 9/20 + i t to b + i t,      *)
(*   |f'/f(s) - the sum of the 1/(s - rho_i)| <= L.                          *)
(* By the hypothesis on the zeros rho_i = 1/2 + i g_i, and g_i is not t, as  *)
(* f has no zero on the segment. For one such zero w and a kernel k with     *)
(* |k| <= M and |k'| <= M on the rectangle [9/20,b] x [t - 7/4,t + 7/4],     *)
(*   k(s)/(s - w) = k(w)/(s - w) + (k(s) - k(w))/(s - w);                    *)
(* the first term has the primitive k(w) clog(s - w) on the segment, which   *)
(* stays on one side of the horizontal line through w, and its integral is   *)
(* at most 2 (log 80 + pi) M, as the ends of the segment are at distances    *)
(* between 1/20 and 4 from w; the second term is at most M by the mean value *)
(* inequality, and the segment has a length of at most 31/20                 *)
(* (LF_POLE_SEGMENT). With the integral of (f'/f - the sum) k, which is at   *)
(* most (31/20) L M, the integral of f'/f k is at most                       *)
(* (2 (log 80 + pi) + 31/10) L M. This is the argument of RVM_ARG_SEGMENT of *)
(* Extras/zero_counting.ml, which bounds the imaginary part of the integral  *)
(* of f'/f over a segment by winding numbers, for the whole integral and     *)
(* with a kernel; the hypothesis on the zeros is what keeps the ends of the  *)
(* segment away from them. For k(s) = x^s, x > 1, M = x^2 (1 + log x).       *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   LF_VECTOR_DERIVATIVE_TRANSLATE  the derivative of a path plus a         *)
(*                                   constant                                *)
(*   LF_PATH_INTEGRAL_TRANSLATE      a path integral under a translation     *)
(*   LF_RECTANGLE_TRANSLATE          the boundary of a rectangle, translated *)
(*                                   by i t                                  *)
(*   LF_ORDER_SHIFT                  the order of s |-> f(s + i t) at z      *)
(*   LF_NUM_EQ_FINITE                the natural numbers equal to x are      *)
(*                                   finite in number                        *)
(*   LF_RIGHT_GAP                    the numbers 1/|log x - log n| are       *)
(*                                   bounded                                 *)
(*   LF_RIGHT_INTEGRAL               the integral of D(s) x^s over a segment *)
(*                                   in the half-plane Re s > 1              *)
(*   LF_RIGHT_INTEGRABLE             D(s) x^s can be integrated over a       *)
(*                                   segment of the line Re s = 2            *)
(*   LF_CLOG_BOUND                   |clog z| <= log 80 + pi for             *)
(*                                   1/20 <= |z| <= 4                        *)
(*   LF_SEGMENT_HORIZONTAL           the points of a horizontal segment      *)
(*   LF_LD_KERNEL_INTEGRABLE         f'/f k can be integrated over a segment *)
(*                                   without a zero of f                     *)
(*   LF_POLE_SEGMENT                 the integral of k(s)/(s - w) over a     *)
(*                                   horizontal segment                      *)
(*   LF_HORIZONTAL_KERNEL            the horizontal side with a kernel       *)
(*                                                                           *)
(* Needs: Extras/zero_counting.ml (RVM_SIDE_CONTINUOUS,                      *)
(* RVM_SIDE_COEFFICIENTS, RVM_PRIMITIVE_SEGMENT),                            *)
(* Extras/littlewood_cesaro.ml (LW_SHIFT_ADMISSIBLE, LW_SHIFT_ZEROS,         *)
(* LW_SHIFT_DERIVATIVE), Extras/von_koch_contour.ml (VK_LD_RESIDUES,         *)
(* VK_LD_ZEROS_FINITE, VK_MANGOLDT_BOUND, VK_LAMBDA_SERIES),                 *)
(* Extras/von_koch_zeta.ml (vk_admissible, vk_order, VK_LOCAL) and           *)
(* RH/rh_rectangle.ml (rh_rectangle_path). Of HOL Light, all in the load of  *)
(* these files: Sieve/dseries.ml (dseries, DSERIES_SUMS_ABS,                 *)
(* HAS_COMPLEX_DERIVATIVE_DSERIES, DSERIES_DERIV_COEFF_BOUND,                *)
(* DSERIES_NORM_BOUND, CPOW_NUM_NZ), Sieve/perron.ml (SEGMENT_COMPONENTS),   *)
(* Sieve/nt.ml (FINITE_NUM_RANGE_LE), Examples/mangoldt.ml (mangoldt),       *)
(* Multivariate/cauchy.ml (PATH_INTEGRAL_PRIMITIVE,                          *)
(* HAS_PATH_INTEGRAL_BOUND_LINEPATH, PATH_INTEGRAL_VSUM,                     *)
(* PATH_INTEGRABLE_VSUM), Multivariate/canal.ml                              *)
(* (COMPLEX_DIFFERENTIABLE_BOUND, HAS_COMPLEX_DERIVATIVE_MUL_AT),            *)
(* Multivariate/transcendentals.ml (clog and cpow with CLOG_WORKS, RE_CLOG,  *)
(* NORM_CPOW_REAL, HAS_COMPLEX_DERIVATIVE_CPOW_RIGHT; LOG_INJ,               *)
(* LOG_MONO_LE_IMP), Multivariate/topology.ml (SERIES_VSUM, SERIES_UNIQUE,   *)
(* LIM_AT_ZERO), Multivariate/paths.ml (LINEPATH_TRANSLATION,                *)
(* JOINPATHS_TRANSLATION), Multivariate/vectors.ml (VSUM_IMAGE,              *)
(* VSUM_NORM_BOUND) and Multivariate/misc.ml (UPPER_BOUND_FINITE_SET_REAL).  *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/zero_counting.ml";;
type_invention_error := false;;
needs "Extras/littlewood_cesaro.ml";;
type_invention_error := false;;
needs "Extras/von_koch_contour.ml";;
type_invention_error := false;;
needs "Extras/von_koch_zeta.ml";;
type_invention_error := false;;
needs "RH/rh_rectangle.ml";;
type_invention_error := false;;
needs "Examples/mangoldt.ml";;
type_invention_error := false;;
needs "Multivariate/cauchy.ml";;
type_invention_error := false;;
needs "Sieve/nt.ml";;
type_invention_error := false;;
needs "Sieve/dseries.ml";;
type_invention_error := false;;
needs "Sieve/perron.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The first section: the residue theorem on a box. A path integral is       *)
(* unchanged if the path is translated by w and the integrand is composed    *)
(* with the translation back (LF_PATH_INTEGRAL_TRANSLATE, from the           *)
(* definition: the derivative of the path does not change,                   *)
(* LF_VECTOR_DERIVATIVE_TRANSLATE). The boundary of the rectangle            *)
(* [a,b] x [c,d], translated by i t, is the boundary of                      *)
(* [a,b] x [c + t,d + t] (LF_RECTANGLE_TRANSLATE, by LINEPATH_TRANSLATION    *)
(* and JOINPATHS_TRANSLATION). And the order of s |-> f(s + i t) at z is the *)
(* order of f at z + i t (LF_ORDER_SHIFT: the limits that define the two     *)
(* orders are the same limit at 0, LIM_AT_ZERO).                             *)
(* ------------------------------------------------------------------------- *)

let LF_VECTOR_DERIVATIVE_TRANSLATE = prove
 (`!(g:real^1->complex) w net.
        vector_derivative (\x. g x + w) net = vector_derivative g net`,
  REPEAT GEN_TAC THEN REWRITE_TAC[vector_derivative] THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `f':complex` THEN EQ_TAC THEN
  DISCH_TAC THENL
   [MP_TAC(ISPECL [`\x:real^1. (g:real^1->complex) x + w`; `f':complex`;
                   `\x:real^1. w:complex`; `vec 0:complex`;
                   `net:(real^1)net`] HAS_VECTOR_DERIVATIVE_SUB) THEN
    ASM_REWRITE_TAC[HAS_VECTOR_DERIVATIVE_CONST] THEN
    REWRITE_TAC[VECTOR_ARITH `(a + w) - w:complex = a`; VECTOR_SUB_RZERO;
                ETA_AX];
    MP_TAC(ISPECL [`g:real^1->complex`; `f':complex`;
                   `\x:real^1. w:complex`; `vec 0:complex`;
                   `net:(real^1)net`] HAS_VECTOR_DERIVATIVE_ADD) THEN
    ASM_REWRITE_TAC[HAS_VECTOR_DERIVATIVE_CONST; VECTOR_ADD_RID]]);;

let LF_PATH_INTEGRAL_TRANSLATE = prove
 (`!f p i w. (f has_path_integral i) p
             ==> ((\s. f(s - w)) has_path_integral i) (\x. p x + w)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[has_path_integral; LF_VECTOR_DERIVATIVE_TRANSLATE] THEN
  REWRITE_TAC[COMPLEX_RING `(a + w) - w:complex = a`]);;

let LF_RECTANGLE_TRANSLATE = prove
 (`!a b c d t. (\x. rh_rectangle_path a b c d x + ii * Cx t) =
               rh_rectangle_path a b (c + t) (d + t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_rectangle_path] THEN
  SUBGOAL_THEN
   `!u v. Cx u + ii * Cx(v + t) = ii * Cx t + (Cx u + ii * Cx v)`
   (fun th -> REWRITE_TAC[th])
  THENL [REWRITE_TAC[CX_ADD] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  REWRITE_TAC[LINEPATH_TRANSLATION; JOINPATHS_TRANSLATION] THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING);;

let LF_ORDER_SHIFT = prove
 (`!f t z. f holomorphic_on (:complex)
           ==> vk_order (\s. f(s + ii * Cx t)) z =
               vk_order f (z + ii * Cx t)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[vk_order] THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
  ASM_SIMP_TAC[LW_SHIFT_DERIVATIVE] THEN
  GEN_REWRITE_TAC RAND_CONV [LIM_AT_ZERO] THEN
  GEN_REWRITE_TAC LAND_CONV [LIM_AT_ZERO] THEN
  REWRITE_TAC[COMPLEX_RING `(z + ii * Cx t) + x = (z + x) + ii * Cx t`] THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The residue theorem on the box [9/20,2] x [c,d]. Let f be admissible with *)
(* its zeros in the half-plane Re s > 0 on the line Re s = 1/2, and without  *)
(* a zero on the lower and the upper side of the box. Put t = (c + d)/2 and  *)
(* Th = (d - c)/2. The function g(s) = f(s + i t) is admissible with m and   *)
(* K (|t| + 1)^m, its zeros are those of f moved down by t, with the same    *)
(* real parts, and g'(s) = f'(s + i t) (LW_SHIFT_ADMISSIBLE, LW_SHIFT_ZEROS, *)
(* LW_SHIFT_DERIVATIVE of Extras/littlewood_cesaro.ml). So VK_LD_RESIDUES of *)
(* Extras/von_koch_contour.ml, with e = 0, gives the integral of             *)
(* g'/g(s) k(s + i t) over the boundary of [9/20,2] x [-Th,Th]: it is        *)
(* 2 pi i times the sum of the orders of g at its zeros z with |Im z| < Th,  *)
(* each times k(z + i t). Translated by i t (LF_PATH_INTEGRAL_TRANSLATE,     *)
(* LF_RECTANGLE_TRANSLATE) this is the integral of f'/f k over the boundary  *)
(* of the box, and the sum is the sum over the zeros z + i t of f with       *)
(* c < Im < d (LF_ORDER_SHIFT; VSUM_IMAGE for the finite set of              *)
(* VK_LD_ZEROS_FINITE).                                                      *)
(* ------------------------------------------------------------------------- *)

let LF_BOX_RESIDUES = prove
 (`!m K f k c d.
        vk_admissible m K f /\
        (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\
        k holomorphic_on {s | Re s > &0} /\ c < d /\
        (!u. &9 / &20 <= u /\ u <= &2
             ==> ~(f(Cx u + ii * Cx c) = Cx(&0)) /\
                 ~(f(Cx u + ii * Cx d) = Cx(&0)))
        ==> ((\s. complex_derivative f s / f s * k s) has_path_integral
             Cx(&2) * Cx pi * ii *
             vsum {z | f z = Cx(&0) /\ &0 < Re z /\ c < Im z /\ Im z < d}
                  (\z. Cx(&(vk_order f z)) * k z))
            (rh_rectangle_path (&9 / &20) (&2) c d)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `tt = (c + d) / &2` THEN ABBREV_TAC `Th = (d - c) / &2` THEN
  SUBGOAL_THEN `c = --Th + tt /\ d = Th + tt /\ &0 < Th` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["tt"; "Th"] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `f holomorphic_on (:complex)` ASSUME_TAC THENL
   [ASM_MESON_TAC[vk_admissible]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`m:num`; `K * (abs tt + &1) pow m`;
    `\s:complex. (f:complex->complex)(s + ii * Cx tt)`; `&0`;
    `\s:complex. (k:complex->complex)(s + ii * Cx tt)`; `Th:real`]
   VK_LD_RESIDUES) THEN
  ASM_SIMP_TAC[LW_SHIFT_ADMISSIBLE; LW_SHIFT_DERIVATIVE; LF_ORDER_SHIFT] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LW_SHIFT_ZEROS THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC(REWRITE_RULE[o_DEF] HOLOMORPHIC_ON_COMPOSE_GEN) THEN
      EXISTS_TAC `{s | Re s > &0}` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [SIMP_TAC[HOLOMORPHIC_ON_ADD; HOLOMORPHIC_ON_ID; HOLOMORPHIC_ON_CONST];
        REWRITE_TAC[IN_ELIM_THM; RE_ADD; RE_MUL_II; IM_CX] THEN
        REAL_ARITH_TAC];
      X_GEN_TAC `u:real` THEN STRIP_TAC THEN
      UNDISCH_TAC
       `!u. &9 / &20 <= u /\ u <= &2
            ==> ~(f(Cx u + ii * Cx c) = Cx(&0)) /\
                ~(f(Cx u + ii * Cx d) = Cx(&0))` THEN
      DISCH_THEN(MP_TAC o SPEC `u:real`) THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[CX_ADD; CX_NEG] THEN
      REWRITE_TAC[COMPLEX_RING
       `(u + ii * t) + ii * a = u + ii * (t + a) /\
        (u - ii * t) + ii * a = u + ii * (--t + a)`] THEN
      MESON_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[complex_div; COMPLEX_MUL_LZERO; COMPLEX_SUB_LZERO] THEN
  DISCH_THEN(MP_TAC o MATCH_MP HAS_PATH_INTEGRAL_NEG) THEN
  DISCH_THEN(MP_TAC o SPEC `ii * Cx tt` o
    MATCH_MP LF_PATH_INTEGRAL_TRANSLATE) THEN
  REWRITE_TAC[LF_RECTANGLE_TRANSLATE] THEN
  MATCH_MP_TAC(MESON[]
   `f = f' /\ i = i'
    ==> (f has_path_integral i) p ==> (f' has_path_integral i') p`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; complex_div] THEN X_GEN_TAC `s:complex` THEN
    REWRITE_TAC[COMPLEX_RING `(s - w) + w:complex = s`] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_RING
   `--(a * b * c * --x) = a * b * c * (x:complex)`] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `{z | f z = Cx(&0) /\ &0 < Re z /\ --Th + tt < Im z /\ Im z < Th + tt} =
    IMAGE (\z. z + ii * Cx tt)
          {z | f(z + ii * Cx tt) = Cx(&0) /\ &0 < Re z /\ abs(Im z) < Th}`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THENL
     [X_GEN_TAC `w:complex` THEN STRIP_TAC THEN
      EXISTS_TAC `w - ii * Cx tt` THEN
      ASM_REWRITE_TAC[COMPLEX_RING `(w - a) + a:complex = w`; RE_SUB; IM_SUB;
                      RE_MUL_II; IM_MUL_II; IM_CX; RE_CX] THEN
      ASM_REAL_ARITH_TAC;
      X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[RE_ADD; IM_ADD; RE_MUL_II; IM_MUL_II; IM_CX; RE_CX] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `vsum {z | f(z + ii * Cx tt) = Cx(&0) /\ &0 < Re z /\ abs(Im z) < Th}
         ((\z. Cx(&(vk_order f z)) * k z) o (\z. z + ii * Cx tt))` THEN
  CONJ_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC VSUM_IMAGE THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`m:num`; `K * (abs tt + &1) pow m`;
      `\s:complex. (f:complex->complex)(s + ii * Cx tt)`; `Th:real`]
     VK_LD_ZEROS_FINITE) THEN
    ASM_SIMP_TAC[LW_SHIFT_ADMISSIBLE] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC LW_SHIFT_ZEROS THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`x:complex`; `y:complex`] THEN REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* The second section: the right side, Re s = 2. Let |a(n)| <= Lambda(n) for *)
(* n >= 1, D(s) the Dirichlet series of a, and x > 0. Then                   *)
(*   D(s) x^s = the sum of the a(n) (x/n)^s,                                 *)
(* and the term with n = x, if x is a natural number, is the constant a(x);  *)
(* every other term a(n) (x/n)^s has the primitive                           *)
(* a(n) (x/n)^s / log(x/n). So with b(n) = a(n) / (log x - log n), which is  *)
(* 0 for n = x (as z / 0 = 0 in HOL Light), and G the Dirichlet series of b, *)
(*   G(s) x^s + v s,   v = the sum of a over the n with n = x,               *)
(* is a primitive of D(s) x^s in the half-plane Re s > 1.                    *)
(*                                                                           *)
(* LF_NUM_EQ_FINITE: the natural numbers n with n = x are finite in number   *)
(* (there is one, or none).                                                  *)
(* LF_RIGHT_GAP: the numbers 1/|log x - log n|, n >= 1, are bounded: n > 3 x *)
(* gives log n - log x > log 3, and the n <= 3 x are finite in number (for   *)
(* n = x the number is 1/0 = 0).                                             *)
(* ------------------------------------------------------------------------- *)

let LF_NUM_EQ_FINITE = prove
 (`!x. FINITE {n | &n = x}`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`real_of_num`; `{x:real}`] FINITE_IMAGE_INJ) THEN
  REWRITE_TAC[REAL_OF_NUM_EQ; FINITE_SING; IN_SING]);;

let LF_RIGHT_GAP = prove
 (`!x. &0 < x ==> ?M. !n. 1 <= n ==> inv(abs(log x - log(&n))) <= M`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\n. inv(abs(log x - log(&n)))`;
                 `{n | 1 <= n /\ &n <= &3 * x}`]
    UPPER_BOUND_FINITE_SET_REAL) THEN
  REWRITE_TAC[FINITE_NUM_RANGE_LE; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `M:real`) THEN
  EXISTS_TAC `max M (inv(log(&3)))` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `&n <= &3 * x` THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `a <= b ==> a <= max M b`) THEN
  MATCH_MP_TAC REAL_LE_INV2 THEN
  MP_TAC(SPEC `&3` LOG_POS_LT) THEN
  MP_TAC(SPECL [`&3 * x`; `&n`] LOG_MONO_LT_IMP) THEN
  ASM_SIMP_TAC[LOG_MUL; REAL_ARITH `&0 < &3`] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The integral over a segment in the half-plane Re s > 1. With M a bound of *)
(* LF_RIGHT_GAP, |b(n)| <= M Lambda(n) <= M (1 + log n), so that G is        *)
(* holomorphic in Re s > 1 with G' the Dirichlet series of -log n b(n)       *)
(* (HAS_COMPLEX_DERIVATIVE_DSERIES of Sieve/dseries.ml), and |G(s)| <= 12 M  *)
(* on the line Re s = 2 (DSERIES_NORM_BOUND, and VK_LAMBDA_SERIES of         *)
(* Extras/von_koch_contour.ml: the sum of Lambda(n)/n^2 is at most 12). The  *)
(* derivative of G(s) x^s + v s is (G'(s) + log x G(s)) x^s + v, and         *)
(*   D(s) = log x G(s) + G'(s) + v / x^s,                                    *)
(* because the three series on the right add up term by term to the series   *)
(* of D: (log x - log n) b(n) = a(n) for n other than x (LOG_INJ), and the   *)
(* series with the one term a(x) / x^s at n = x has the sum v / x^s          *)
(* (SERIES_VSUM). So D(s) x^s has the primitive G(s) x^s + v s, and its      *)
(* integral from p to q is the difference of the values there                *)
(* (PATH_INTEGRAL_PRIMITIVE).                                                *)
(* ------------------------------------------------------------------------- *)

let LF_RIGHT_INTEGRAL = prove
 (`!a x. (!n. 1 <= n ==> norm(a n) <= mangoldt n) /\ &0 < x
         ==> ?g B. (!s. Re s = &2 ==> norm(g s) <= B) /\
                   (!p q. &1 < Re p /\ &1 < Re q
                          ==> ((\s. dseries a s * Cx x cpow s)
                               has_path_integral
                               (g q * Cx x cpow q - g p * Cx x cpow p) +
                               vsum {n | &n = x} a * (q - p))
                              (linepath(p,q)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `M:real` o MATCH_MP LF_RIGHT_GAP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RVM_SIDE_COEFFICIENTS) THEN
  ABBREV_TAC `b = \n. (a:num->complex) n / Cx(log x - log(&n))` THEN
  ABBREV_TAC `v = vsum {n | &n = x} (a:num->complex)` THEN
  SUBGOAL_THEN `&0 <= M` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `inv(abs(log x - log(&1)))` THEN
    ASM_SIMP_TAC[LE_REFL; REAL_LE_INV_EQ; REAL_ABS_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. 1 <= n ==> norm((b:num->complex) n) <= M * norm(Cx(mangoldt n))`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN EXPAND_TAC "b" THEN
    REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_CX; real_div] THEN
    GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_SIMP_TAC[NORM_POS_LE; REAL_LE_INV_EQ; REAL_ABS_POS] THEN
    MATCH_MP_TAC(REAL_ARITH `a <= m ==> a <= abs m`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. 1 <= n ==> norm((b:num->complex) n) <= M * (&1 + log(&n)) pow 1`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    TRANS_TAC REAL_LE_TRANS `M * norm(Cx(mangoldt n))` THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `n:num` VK_MANGOLDT_BOUND) THEN
    ASM_REWRITE_TAC[REAL_MUL_LID];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`dseries b`; `&12 * M`] THEN CONJ_TAC THENL
   [X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC DSERIES_NORM_BOUND THEN
    MAP_EVERY EXISTS_TAC [`M:real`; `1`] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN X_GEN_TAC `N:num` THEN
    TRANS_TAC REAL_LE_TRANS
     `sum(1..N) (\n. M * norm(Cx(mangoldt n)) * &n rpow (-- &2))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC `n:num` THEN STRIP_TAC THEN
      REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_SIMP_TAC[RPOW_POS_LE; REAL_POS];
      REWRITE_TAC[SUM_LMUL] THEN GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[VK_LAMBDA_SERIES]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:complex`; `q:complex`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\s. dseries b s * Cx x cpow s + v * s`;
                 `\s. dseries a s * Cx x cpow s`;
                 `linepath(p:complex,q)`; `{s | &1 < Re s}`]
    PATH_INTEGRAL_PRIMITIVE) THEN
  REWRITE_TAC[VALID_PATH_LINEPATH; PATH_IMAGE_LINEPATH; PATHSTART_LINEPATH;
              PATHFINISH_LINEPATH; IN_ELIM_THM; SUBSET] THEN
  ANTS_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    CONV_TAC COMPLEX_RING] THEN
  CONJ_TAC THEN X_GEN_TAC `s:complex` THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o MATCH_MP SEGMENT_COMPONENTS) THEN
    ASM_REAL_ARITH_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_AT_WITHIN THEN
  SUBGOAL_THEN
   `dseries a s =
    Cx(log x) * dseries b s +
    dseries (\n. --(Cx(log(&n)) * b n)) s + v / Cx x cpow s`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SERIES_UNIQUE THEN
    MAP_EVERY EXISTS_TAC
     [`\n. (a:num->complex) n / Cx(&n) cpow s`; `from 1`] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC DSERIES_SUMS_ABS THEN
      MAP_EVERY EXISTS_TAC [`&1`; `1`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC SUMS_EQ THEN
    EXISTS_TAC
     `\n. Cx(log x) * (b:num->complex) n / Cx(&n) cpow s +
          --(Cx(log(&n)) * b n) / Cx(&n) cpow s +
          (if &n = x then a n / Cx(&n) cpow s else Cx(&0))` THEN
    CONJ_TAC THENL
     [X_GEN_TAC `n:num` THEN REWRITE_TAC[IN_FROM] THEN DISCH_TAC THEN
      EXPAND_TAC "b" THEN REWRITE_TAC[] THEN COND_CASES_TAC THENL
       [ASM_REWRITE_TAC[REAL_SUB_REFL; complex_div; COMPLEX_INV_0;
                        COMPLEX_MUL_RZERO; COMPLEX_MUL_LZERO; COMPLEX_NEG_0;
                        COMPLEX_ADD_LID];
        SUBGOAL_THEN `~(Cx(log x) - Cx(log(&n)) = Cx(&0))` MP_TAC THENL
         [REWRITE_TAC[GSYM CX_SUB; CX_INJ; REAL_SUB_0] THEN
          ASM_SIMP_TAC[LOG_INJ; REAL_OF_NUM_LT; LE_1] THEN ASM_MESON_TAC[];
          MP_TAC(SPECL [`n:num`; `s:complex`] CPOW_NUM_NZ) THEN
          ASM_REWRITE_TAC[CX_SUB] THEN CONV_TAC COMPLEX_FIELD]];
      ALL_TAC] THEN
    MATCH_MP_TAC SERIES_ADD THEN CONJ_TAC THENL
     [MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN
      MATCH_MP_TAC DSERIES_SUMS_ABS THEN
      MAP_EVERY EXISTS_TAC [`M:real`; `1`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC SERIES_ADD THEN CONJ_TAC THENL
     [MATCH_MP_TAC DSERIES_SUMS_ABS THEN
      MAP_EVERY EXISTS_TAC [`M:real`; `1 + 1`] THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC DSERIES_DERIV_COEFF_BOUND THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC SERIES_VSUM THEN EXISTS_TAC `{n | &n = x}` THEN
    REWRITE_TAC[LF_NUM_EQ_FINITE; SUBSET; IN_ELIM_THM; IN_FROM] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `n:num` THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
      UNDISCH_TAC `&0 < &n` THEN REWRITE_TAC[REAL_OF_NUM_LT] THEN ARITH_TAC;
      SIMP_TAC[COMPLEX_VEC_0];
      EXPAND_TAC "v" THEN REWRITE_TAC[complex_div] THEN
      SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; LF_NUM_EQ_FINITE] THEN
      MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\s. v * s) has_complex_derivative v) (at s) /\
    (dseries b has_complex_derivative
     dseries (\n. --(Cx(log(&n)) * b n)) s) (at s) /\
    ((\s. Cx x cpow s) has_complex_derivative
     clog(Cx x) * Cx x cpow s) (at s)`
  MP_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`\s:complex. s`; `Cx(&1)`; `v:complex`; `s:complex`]
        HAS_COMPLEX_DERIVATIVE_LMUL_AT) THEN
      REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_ID; COMPLEX_MUL_RID];
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_DSERIES THEN
      MAP_EVERY EXISTS_TAC [`M:real`; `1`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_CPOW_RIGHT THEN
      REWRITE_TAC[CX_INJ] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
   (MP_TAC o MATCH_MP HAS_COMPLEX_DERIVATIVE_MUL_AT)) THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP HAS_COMPLEX_DERIVATIVE_ADD) THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[GSYM CX_LOG] THEN
  SUBGOAL_THEN `~(Cx x cpow s = Cx(&0))` MP_TAC THENL
   [REWRITE_TAC[CPOW_EQ_0; CX_INJ] THEN ASM_REAL_ARITH_TAC;
    CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The right side: the integral of D(s) x^s from 2 + i c to 2 + i d is       *)
(* i (d - c) v up to the two values of G(s) x^s at the ends, and             *)
(* |G(s) x^s| <= B x^2 on the line Re s = 2 (NORM_CPOW_REAL). The bound      *)
(* 2 B x^2 depends on a and x only, and the two heights are any real         *)
(* numbers. For a natural number x the number v is a(x), and v = 0           *)
(* otherwise: the integral is of the size d - c exactly if x is a natural    *)
(* number with a(x) other than 0. LF_RIGHT_INTEGRABLE: in particular the     *)
(* integral exists.                                                          *)
(* ------------------------------------------------------------------------- *)

let LF_RIGHT_SIDE = prove
 (`!a x. (!n. 1 <= n ==> norm(a n) <= mangoldt n) /\ &0 < x
         ==> ?B. !c d. norm(path_integral
                             (linepath(Cx(&2) + ii * Cx c,Cx(&2) + ii * Cx d))
                             (\s. dseries a s * Cx x cpow s) -
                            ii * Cx(d - c) * vsum {n | &n = x} a)
                       <= B`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    STRIP_ASSUME_TAC th THEN MP_TAC(MATCH_MP LF_RIGHT_INTEGRAL th)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`g:complex->complex`; `B:real`] THEN STRIP_TAC THEN
  EXISTS_TAC `&2 * B * x pow 2` THEN
  MAP_EVERY X_GEN_TAC [`c:real`; `d:real`] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`Cx(&2) + ii * Cx c`; `Cx(&2) + ii * Cx d`]) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RE_ADD; RE_CX; RE_MUL_II; IM_CX] THEN REAL_ARITH_TAC;
    DISCH_THEN(SUBST1_TAC o MATCH_MP PATH_INTEGRAL_UNIQUE)] THEN
  REWRITE_TAC[CX_SUB; COMPLEX_RING
   `((g2 - g1) + v * ((z + ii * d) - (z + ii * c))) - ii * (d - c) * v =
    g2 - g1`] THEN
  MATCH_MP_TAC(NORM_ARITH
   `norm(a:complex) <= e /\ norm(b:complex) <= e
    ==> norm(a - b) <= &2 * e`) THEN
  SUBGOAL_THEN
   `!t. norm(g(Cx(&2) + ii * Cx t) * Cx x cpow (Cx(&2) + ii * Cx t))
        <= B * x pow 2`
   (fun th -> REWRITE_TAC[th]) THEN
  X_GEN_TAC `t:real` THEN REWRITE_TAC[COMPLEX_NORM_MUL] THEN
  ASM_SIMP_TAC[NORM_CPOW_REAL; REAL_CX; RE_CX] THEN
  REWRITE_TAC[RE_ADD; RE_CX; RE_MUL_II; IM_CX; REAL_NEG_0; REAL_ADD_RID;
              REAL_EXP_N] THEN
  ASM_SIMP_TAC[EXP_LOG] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  REWRITE_TAC[REAL_LE_POW_2] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[RE_ADD; RE_CX; RE_MUL_II; IM_CX; REAL_NEG_0; REAL_ADD_RID]);;

let LF_RIGHT_INTEGRABLE = prove
 (`!a x c d.
        (!n. 1 <= n ==> norm(a n) <= mangoldt n) /\ &0 < x
        ==> (\s. dseries a s * Cx x cpow s) path_integrable_on
            linepath(Cx(&2) + ii * Cx c,Cx(&2) + ii * Cx d)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP LF_RIGHT_INTEGRAL) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`g:complex->complex`; `B:real`] THEN
  DISCH_THEN(MP_TAC o SPECL [`Cx(&2) + ii * Cx c`; `Cx(&2) + ii * Cx d`] o
    CONJUNCT2) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RE_ADD; RE_CX; RE_MUL_II; IM_CX] THEN REAL_ARITH_TAC;
    MESON_TAC[HAS_PATH_INTEGRAL_INTEGRABLE]]);;

(* ------------------------------------------------------------------------- *)
(* The third section: the horizontal sides. First three small facts.         *)
(* LF_CLOG_BOUND: |clog z| <= log 80 + pi for 1/20 <= |z| <= 4, as the real  *)
(* part of clog z is log |z|, between -log 20 and log 4, and the imaginary   *)
(* part is at most pi in absolute value.                                     *)
(* LF_SEGMENT_HORIZONTAL: the points of the segment from a + i t to b + i t, *)
(* a <= b, have the imaginary part t and a real part between a and b.        *)
(* LF_LD_KERNEL_INTEGRABLE: for an entire f without a zero on a segment and  *)
(* a function k that is continuous on it, f'/f k can be integrated over the  *)
(* segment (RVM_SIDE_CONTINUOUS of Extras/zero_counting.ml).                 *)
(* ------------------------------------------------------------------------- *)

let LF_CLOG_BOUND = prove
 (`!z. &1 / &20 <= norm z /\ norm z <= &4
       ==> norm(clog z) <= log(&80) + pi`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(z = Cx(&0))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `&1 / &20 <= norm(Cx(&0))` THEN
    REWRITE_TAC[COMPLEX_NORM_0] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `clog z` COMPLEX_NORM_LE_RE_IM) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o MATCH_MP CLOG_WORKS) THEN
  ASM_SIMP_TAC[RE_CLOG] THEN
  MP_TAC(SPECL [`&1 / &20`; `norm(z:complex)`] LOG_MONO_LE_IMP) THEN
  MP_TAC(SPECL [`norm(z:complex)`; `&4`] LOG_MONO_LE_IMP) THEN
  MP_TAC(SPECL [`&4`; `&80`] LOG_MONO_LE_IMP) THEN
  MP_TAC(SPECL [`&20`; `&80`] LOG_MONO_LE_IMP) THEN
  SIMP_TAC[LOG_DIV; LOG_1; REAL_OF_NUM_LT; ARITH] THEN ASM_REAL_ARITH_TAC);;

let LF_SEGMENT_HORIZONTAL = prove
 (`!a b t s. a <= b /\ s IN segment[Cx a + ii * Cx t,Cx b + ii * Cx t]
             ==> a <= Re s /\ Re s <= b /\ Im s = t`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
   (MP_TAC o MATCH_MP SEGMENT_COMPONENTS)) THEN
  REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II; IM_MUL_II] THEN
  REAL_ARITH_TAC);;

let LF_LD_KERNEL_INTEGRABLE = prove
 (`!f k p q.
        f holomorphic_on (:complex) /\
        (!s. s IN segment[p,q] ==> ~(f s = Cx(&0))) /\
        k continuous_on segment[p,q]
        ==> (\s. complex_derivative f s / f s * k s) path_integrable_on
            linepath(p,q)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC PATH_INTEGRABLE_CONTINUOUS_LINEPATH THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN
  ASM_SIMP_TAC[RVM_SIDE_CONTINUOUS; ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* One pole. Let w = 1/2 + i g with g other than t and |g - t| <= 7/4, and   *)
(* let k have a derivative k', with |k| <= M and |k'| <= M, on the rectangle *)
(* [9/20,b] x [t - 7/4,t + 7/4], where 1 <= b <= 2. On the segment from      *)
(* p = 9/20 + i t to q = b + i t                                             *)
(*   k(s)/(s - w) = k(w)/(s - w) + (k(s) - k(w))/(s - w).                    *)
(* The segment does not meet the horizontal line through w, so the principal *)
(* logarithm of s - w is a primitive of 1/(s - w) on it                      *)
(* (RVM_PRIMITIVE_SEGMENT of Extras/zero_counting.ml), and the first term    *)
(* has the integral k(w) (clog(q - w) - clog(p - w)), at most                *)
(* 2 (log 80 + pi) M in absolute value: |p - w| and |q - w| lie between      *)
(* 1/20 and 4 (LF_CLOG_BOUND). The second term is at most M in absolute      *)
(* value, by the mean value inequality on the segment from w to s, which     *)
(* lies in the rectangle (COMPLEX_DIFFERENTIABLE_BOUND), and the segment     *)
(* from p to q has the length b - 9/20 <= 31/20                              *)
(* (HAS_PATH_INTEGRAL_BOUND_LINEPATH).                                       *)
(* ------------------------------------------------------------------------- *)

let LF_POLE_SEGMENT = prove
 (`!k k' M w b t.
        &1 <= b /\ b <= &2 /\ Re w = &1 / &2 /\ ~(Im w = t) /\
        abs(Im w - t) <= &7 / &4 /\
        (!s. &9 / &20 <= Re s /\ Re s <= b /\ abs(Im s - t) <= &7 / &4
             ==> (k has_complex_derivative k' s) (at s) /\
                 norm(k s) <= M /\ norm(k' s) <= M)
        ==> (\s. k s / (s - w)) path_integrable_on
            linepath(Cx(&9 / &20) + ii * Cx t,Cx b + ii * Cx t) /\
            norm(path_integral
                  (linepath(Cx(&9 / &20) + ii * Cx t,Cx b + ii * Cx t))
                  (\s. k s / (s - w)))
            <= (&2 * (log(&80) + pi) + &31 / &20) * M`,
  REPEAT GEN_TAC THEN INTRO_TAC "b1 b2 rew imw aim ker" THEN
  SUBGOAL_THEN
   `!s. s IN segment[Cx(&9 / &20) + ii * Cx t,Cx b + ii * Cx t]
        ==> &9 / &20 <= Re s /\ Re s <= b /\ Im s = t`
   (LABEL_TAC "seg") THENL
   [X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC LF_SEGMENT_HORIZONTAL THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `p = Cx(&9 / &20) + ii * Cx t` THEN
  ABBREV_TAC `q = Cx b + ii * Cx t` THEN
  SUBGOAL_THEN `!s. s IN segment[p,q] ==> ~(s - w = Cx(&0))` ASSUME_TAC THENL
   [X_GEN_TAC `s:complex` THEN DISCH_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `Im`) THEN REWRITE_TAC[IM_SUB; IM_CX] THEN
    USE_THEN "seg" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(k:complex->complex) continuous_on segment[p,q]`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
    X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_IMP_CONTINUOUS_AT THEN
    EXISTS_TAC `(k':complex->complex) s` THEN
    USE_THEN "seg" (fun th -> FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th)) THEN
    USE_THEN "ker" (MP_TAC o SPEC `s:complex`) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\s. inv(s - w)) has_path_integral (clog(q - w) - clog(p - w)))
    (linepath(p,q))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\s. clog(s - w)`; `\s:complex. inv(s - w)`;
                   `segment[p:complex,q]`; `p:complex`; `q:complex`]
      RVM_PRIMITIVE_SEGMENT) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[CONVEX_SEGMENT; ENDS_IN_SEGMENT] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    USE_THEN "seg" (fun th -> FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th)) THEN
    COMPLEX_DIFF_TAC THEN REWRITE_TAC[IM_SUB] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\s. (k:complex->complex) s / (s - w)) path_integrable_on linepath(p,q)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC PATH_INTEGRABLE_CONTINUOUS_LINEPATH THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_DIV THEN
    ASM_SIMP_TAC[CONTINUOUS_ON_SUB; CONTINUOUS_ON_ID; CONTINUOUS_ON_CONST;
                 ETA_AX];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `&0 <= M /\ norm((k:complex->complex) w) <= M /\
    norm(q - p:complex) <= &31 / &20 /\
    norm(clog(q - w) - clog(p - w)) <= &2 * (log(&80) + pi)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `b /\ (b ==> a) /\ c /\ d ==> a /\ b /\ c /\ d`) THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "ker" (MP_TAC o SPEC `w:complex`) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
      MP_TAC(ISPEC `(k:complex->complex) w` NORM_POS_LE) THEN REAL_ARITH_TAC;
      MAP_EVERY EXPAND_TAC ["p"; "q"] THEN
      REWRITE_TAC[COMPLEX_RING `(a + i) - (c + i):complex = a - c`;
                  GSYM CX_SUB; COMPLEX_NORM_CX] THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC(NORM_ARITH
       `norm(a:complex) <= e /\ norm(b:complex) <= e
        ==> norm(a - b) <= &2 * e`) THEN
      CONJ_TAC THEN MATCH_MP_TAC LF_CLOG_BOUND THENL
       [MP_TAC(SPEC `q - w:complex` COMPLEX_NORM_GE_RE_IM) THEN
        MP_TAC(SPEC `q - w:complex` COMPLEX_NORM_LE_RE_IM) THEN
        EXPAND_TAC "q";
        MP_TAC(SPEC `p - w:complex` COMPLEX_NORM_GE_RE_IM) THEN
        MP_TAC(SPEC `p - w:complex` COMPLEX_NORM_LE_RE_IM) THEN
        EXPAND_TAC "p"] THEN
      REWRITE_TAC[RE_SUB; IM_SUB; RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II;
                  IM_MUL_II] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\s. (k:complex->complex) s / (s - w) - k w * inv(s - w)`;
    `path_integral (linepath(p,q)) (\s. (k:complex->complex) s / (s - w)) -
     k w * (clog(q - w) - clog(p - w))`;
    `p:complex`; `q:complex`; `M:real`] HAS_PATH_INTEGRAL_BOUND_LINEPATH) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC HAS_PATH_INTEGRAL_SUB THEN
      ASM_SIMP_TAC[HAS_PATH_INTEGRAL_INTEGRAL;
                   HAS_PATH_INTEGRAL_COMPLEX_LMUL];
      ALL_TAC] THEN
    X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(k:complex->complex) s / (s - w) - k w * inv(s - w) =
      (k s - k w) / (s - w)`
    SUBST1_TAC THENL
     [REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < norm(s - w:complex)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[COMPLEX_NORM_NZ]; ALL_TAC] THEN
    ASM_SIMP_TAC[COMPLEX_NORM_DIV; REAL_LE_LDIV_EQ] THEN
    MP_TAC(ISPECL [`k:complex->complex`; `k':complex->complex`;
                   `segment[w:complex,s]`; `M:real`]
      COMPLEX_DIFFERENTIABLE_BOUND) THEN
    REWRITE_TAC[CONVEX_SEGMENT] THEN ANTS_TAC THENL
     [X_GEN_TAC `u:complex` THEN DISCH_TAC THEN
      USE_THEN "ker" (MP_TAC o SPEC `u:complex`) THEN ANTS_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o MATCH_MP SEGMENT_COMPONENTS) THEN
        USE_THEN "seg" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
        ASM_REAL_ARITH_TAC;
        SIMP_TAC[HAS_COMPLEX_DERIVATIVE_AT_WITHIN]];
      DISCH_THEN(MP_TAC o SPECL [`s:complex`; `w:complex`]) THEN
      REWRITE_TAC[ENDS_IN_SEGMENT]];
    ALL_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `M * &31 / &20 + M * &2 * (log(&80) + pi)` THEN
  CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  MATCH_MP_TAC(NORM_ARITH
   `!x:complex. norm(i - x) <= a /\ norm x <= b ==> norm i <= a + b`) THEN
  EXISTS_TAC `(k:complex->complex) w * (clog(q - w) - clog(p - w))` THEN
  CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `M * norm(q - p:complex)` THEN
    ASM_SIMP_TAC[REAL_LE_LMUL];
    REWRITE_TAC[COMPLEX_NORM_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_REWRITE_TAC[NORM_POS_LE]]);;

(* ------------------------------------------------------------------------- *)
(* The horizontal side with a kernel. Let f be admissible with its zeros in  *)
(* the half-plane Re s > 0 on the line Re s = 1/2, let 1 <= b <= 2, and let  *)
(* f have no zero on the segment from p = 9/20 + i t to q = b + i t. The     *)
(* local formula VK_LOCAL of Extras/von_koch_zeta.ml about 2 + i t gives a   *)
(* list rho_1, ..., rho_n of the zeros of f in the disc of radius 7/4, with  *)
(*   n <= L = C (log K + (m + 1) log(|t| + 2)),                              *)
(* such that |f'/f(s) - the sum of the 1/(s - rho_i)| <= L on the segment,   *)
(* which lies in the disc of radius 33/20. Each rho_i has a real part of at  *)
(* least 1/4, hence 1/2; its imaginary part is within 7/4 of t and is not t, *)
(* as 1/2 + i t is a point of the segment. So with a kernel k as in          *)
(* LF_POLE_SEGMENT the integral of k(s)/(s - rho_i) over the segment is at   *)
(* most (2 (log 80 + pi) + 31/20) M, and the integral of                     *)
(* (f'/f(s) - the sum of the 1/(s - rho_i)) k(s) is at most L M (31/20).     *)
(* Together the integral of f'/f k is at most (2 (log 80 + pi) + 31/10) L M. *)
(* The constant is chosen before m, K, f, the kernel and the height, which   *)
(* is any real number.                                                       *)
(* ------------------------------------------------------------------------- *)

let LF_HORIZONTAL_KERNEL = prove
 (`?C. !m K f k k' b t M.
        vk_admissible m K f /\
        (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\
        &1 <= b /\ b <= &2 /\
        (!u. &9 / &20 <= u /\ u <= b ==> ~(f(Cx u + ii * Cx t) = Cx(&0))) /\
        (!s. &9 / &20 <= Re s /\ Re s <= b /\ abs(Im s - t) <= &7 / &4
             ==> (k has_complex_derivative k' s) (at s) /\
                 norm(k s) <= M /\ norm(k' s) <= M)
        ==> norm(path_integral
                  (linepath(Cx(&9 / &20) + ii * Cx t,Cx b + ii * Cx t))
                  (\s. complex_derivative f s / f s * k s))
            <= C * M * (log K + (&m + &1) * log(abs t + &2))`,
  X_CHOOSE_TAC `C:real` VK_LOCAL THEN
  EXISTS_TAC `(&2 * (log(&80) + pi) + &31 / &10) * C` THEN
  MAP_EVERY X_GEN_TAC
   [`m:num`; `K:real`; `f:complex->complex`; `k:complex->complex`;
    `k':complex->complex`; `b:real`; `t:real`; `M:real`] THEN
  INTRO_TAC "adm zer b1 b2 nz ker" THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`m:num`; `K:real`; `f:complex->complex`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `t:real`) THEN
  INTRO_TAC "@n rho. r1 r2 r3 r4 r5" THEN
  USE_THEN "adm" (ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [vk_admissible]) THEN
  ABBREV_TAC `L = C * (log K + (&m + &1) * log(abs t + &2))` THEN
  SUBGOAL_THEN
   `!s. s IN segment[Cx(&9 / &20) + ii * Cx t,Cx b + ii * Cx t]
        ==> &9 / &20 <= Re s /\ Re s <= b /\ Im s = t`
   (LABEL_TAC "seg") THENL
   [X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC LF_SEGMENT_HORIZONTAL THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= n
        ==> Re(rho i) = &1 / &2 /\ ~(Im(rho i) = t) /\
            abs(Im(rho i) - t) <= &7 / &4`
   (LABEL_TAC "rho") THENL
   [X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    USE_THEN "r1" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(SPEC `(rho:num->complex) i - (Cx(&2) + ii * Cx t)`
      COMPLEX_NORM_GE_RE_IM) THEN
    REWRITE_TAC[RE_SUB; IM_SUB; RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II;
                IM_MUL_II] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `Re((rho:num->complex) i) = &1 / &2` ASSUME_TAC THENL
     [USE_THEN "zer" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    DISCH_TAC THEN USE_THEN "nz" (MP_TAC o SPEC `&1 / &2`) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `Cx(&1 / &2) + ii * Cx t = rho(i:num)`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    REWRITE_TAC[COMPLEX_EQ; RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II;
                IM_MUL_II] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= n
        ==> (\s. k s / (s - rho i)) path_integrable_on
            linepath(Cx(&9 / &20) + ii * Cx t,Cx b + ii * Cx t) /\
            norm(path_integral
                  (linepath(Cx(&9 / &20) + ii * Cx t,Cx b + ii * Cx t))
                  (\s. k s / (s - rho i)))
            <= (&2 * (log(&80) + pi) + &31 / &20) * M`
   (LABEL_TAC "pole") THENL
   [X_GEN_TAC `i:num` THEN STRIP_TAC THEN MATCH_MP_TAC LF_POLE_SEGMENT THEN
    EXISTS_TAC `k':complex->complex` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `p = Cx(&9 / &20) + ii * Cx t` THEN
  ABBREV_TAC `q = Cx b + ii * Cx t` THEN
  SUBGOAL_THEN
   `!s. s IN segment[p,q]
        ==> norm(s - (Cx(&2) + ii * Cx t)) <= &33 / &20 /\ ~(f s = Cx(&0))`
   (LABEL_TAC "seg2") THENL
   [X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
    USE_THEN "seg" (fun th -> FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th)) THEN
    SUBGOAL_THEN `s = Cx(Re s) + ii * Cx t` SUBST1_TAC THENL
     [REWRITE_TAC[COMPLEX_EQ; RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II;
                  IM_MUL_II] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[COMPLEX_RING `(a + b) - (c + b):complex = a - c`;
                  GSYM CX_SUB; COMPLEX_NORM_CX] THEN
      ASM_REAL_ARITH_TAC;
      USE_THEN "nz" MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN segment[p,q]
        ==> norm((k:complex->complex) s) <= M /\ k continuous at s`
   (LABEL_TAC "kseg") THENL
   [X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
    USE_THEN "seg" (fun th -> FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th)) THEN
    USE_THEN "ker" (MP_TAC o SPEC `s:complex`) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MESON_TAC[HAS_COMPLEX_DERIVATIVE_IMP_CONTINUOUS_AT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= M /\ &0 <= L /\ norm(q - p:complex) <= &31 / &20`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "kseg" (MP_TAC o SPEC `p:complex`) THEN
      REWRITE_TAC[ENDS_IN_SEGMENT] THEN
      MP_TAC(ISPEC `(k:complex->complex) p` NORM_POS_LE) THEN
      REAL_ARITH_TAC;
      MP_TAC(SPEC `n:num` REAL_POS) THEN
      USE_THEN "r2" MP_TAC THEN REAL_ARITH_TAC;
      MAP_EVERY EXPAND_TAC ["p"; "q"] THEN
      REWRITE_TAC[COMPLEX_RING `(a + i) - (c + i):complex = a - c`;
                  GSYM CX_SUB; COMPLEX_NORM_CX] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\s. complex_derivative f s / f s * k s) path_integrable_on linepath(p,q)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LF_LD_KERNEL_INTEGRABLE THEN
    ASM_SIMP_TAC[CONTINUOUS_AT_IMP_CONTINUOUS_ON];
    ALL_TAC] THEN
  ABBREV_TAC
   `h = \s. vsum(1..n) (\i. (k:complex->complex) s / (s - rho i))` THEN
  SUBGOAL_THEN
   `(h:complex->complex) path_integrable_on linepath(p,q) /\
    path_integral (linepath(p,q)) h =
    vsum(1..n) (\i. path_integral (linepath(p,q)) (\s. k s / (s - rho i)))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN
    MP_TAC(ISPECL [`\i s. (k:complex->complex) s / (s - rho(i:num))`;
                   `linepath(p:complex,q)`; `1..n`] PATH_INTEGRAL_VSUM) THEN
    MP_TAC(ISPECL [`\i s. (k:complex->complex) s / (s - rho(i:num))`;
                   `linepath(p:complex,q)`; `1..n`] PATH_INTEGRABLE_VSUM) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\s. complex_derivative f s / f s * k s - (h:complex->complex) s`;
    `path_integral (linepath(p,q)) (\s. complex_derivative f s / f s * k s) -
     path_integral (linepath(p,q)) h`;
    `p:complex`; `q:complex`; `L * M`] HAS_PATH_INTEGRAL_BOUND_LINEPATH) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HAS_PATH_INTEGRAL_SUB THEN
      ASM_SIMP_TAC[HAS_PATH_INTEGRAL_INTEGRAL];
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `s:complex` THEN DISCH_TAC THEN EXPAND_TAC "h" THEN
    REWRITE_TAC[complex_div] THEN
    SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
    REWRITE_TAC[COMPLEX_RING `(a * b) * k - k * g = (a * b - g) * k:complex`;
                COMPLEX_NORM_MUL] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[NORM_POS_LE] THEN
    REWRITE_TAC[GSYM complex_div] THEN USE_THEN "r4" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `norm(path_integral (linepath(p,q)) (h:complex->complex))
    <= &n * (&2 * (log(&80) + pi) + &31 / &20) * M`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`1..n`;
      `\i. path_integral (linepath(p,q))
                         (\s. (k:complex->complex) s / (s - rho(i:num)))`;
      `(&2 * (log(&80) + pi) + &31 / &20) * M`] VSUM_NORM_BOUND) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG; CARD_NUMSEG_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((&2 * (log(&80) + pi) + &31 / &10) * C) * M *
    (log K + (&m + &1) * log(abs t + &2)) =
    (L * M) * &31 / &20 + L * (&2 * (log(&80) + pi) + &31 / &20) * M`
  SUBST1_TAC THENL [EXPAND_TAC "L" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(NORM_ARITH
   `!x:complex. norm(i - x) <= a /\ norm x <= b ==> norm i <= a + b`) THEN
  EXISTS_TAC `path_integral (linepath(p,q)) (h:complex->complex)` THEN
  CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `(L * M) * norm(q - p:complex)` THEN
    ASM_SIMP_TAC[REAL_LE_LMUL; REAL_LE_MUL];
    TRANS_TAC REAL_LE_TRANS
     `&n * (&2 * (log(&80) + pi) + &31 / &20) * M` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_REWRITE_TAC[] THEN MP_TAC(SPEC `&80` LOG_POS) THEN
    MP_TAC PI_POS THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The horizontal side for the kernel x^s, x > 1: on the rectangle           *)
(* [9/20,2] x [t - 7/4,t + 7/4] the kernel is at most x^2 in absolute value  *)
(* (NORM_CPOW_REAL) and its derivative log x x^s at most x^2 log x. So       *)
(* LF_HORIZONTAL_KERNEL with b = 2 and M = x^2 (1 + log x) bounds the        *)
(* integral of f'/f(s) x^s from 9/20 + i t to 2 + i t, at every height t at  *)
(* which f has no zero on the segment, by a constant that depends on x only  *)
(* times log K + (m + 1) log(|t| + 2).                                       *)
(* ------------------------------------------------------------------------- *)

let LF_HORIZONTAL = prove
 (`!x. &1 < x
       ==> ?C. !m K f T.
                 vk_admissible m K f /\
                 (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\
                 (!u. &9 / &20 <= u /\ u <= &2
                      ==> ~(f(Cx u + ii * Cx T) = Cx(&0)))
                 ==> norm(path_integral
                           (linepath(Cx(&9 / &20) + ii * Cx T,
                                     Cx(&2) + ii * Cx T))
                           (\s. complex_derivative f s / f s * Cx x cpow s))
                     <= C * (log K + (&m + &1) * log(abs T + &2))`,
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  X_CHOOSE_TAC `C:real` LF_HORIZONTAL_KERNEL THEN
  EXISTS_TAC `C * x pow 2 * (&1 + log x)` THEN
  MAP_EVERY X_GEN_TAC [`m:num`; `K:real`; `f:complex->complex`; `t:real`] THEN
  STRIP_TAC THEN REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`m:num`; `K:real`; `f:complex->complex`; `\s. Cx x cpow s`;
    `\s. clog(Cx x) * Cx x cpow s`; `&2`; `t:real`;
    `x pow 2 * (&1 + log x)`]) THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[REAL_LE_REFL; REAL_OF_NUM_LE; ARITH] THEN
  X_GEN_TAC `s:complex` THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < x /\ &0 < log x` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LOG_POS_LT] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `norm(Cx x cpow s) <= x pow 2` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NORM_CPOW_REAL; REAL_CX; RE_CX] THEN
    TRANS_TAC REAL_LE_TRANS `exp(&2 * log x)` THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_EXP_MONO_LE] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_EXP_N; EXP_LOG; REAL_LE_REFL]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_CPOW_RIGHT THEN
    REWRITE_TAC[CX_INJ] THEN ASM_REAL_ARITH_TAC;
    TRANS_TAC REAL_LE_TRANS `x pow 2 * &1` THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[REAL_MUL_RID];
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
      ASM_REAL_ARITH_TAC];
    ASM_SIMP_TAC[GSYM CX_LOG; COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
    GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_REWRITE_TAC[REAL_ABS_POS; NORM_POS_LE] THEN ASM_REAL_ARITH_TAC]);;

prioritize_real();;
prioritize_num();;
