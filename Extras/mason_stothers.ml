(* ========================================================================= *)
(* The theorem of Mason and Stothers, which is the abc conjecture for        *)
(* polynomials, over the complex numbers, and Fermat's last theorem for      *)
(* polynomials; from HOL Light's library alone.                              *)
(*                                                                           *)
(*   MASON_STOTHERS                                                          *)
(*     |- !a b c l m n.                                                      *)
(*            ~(a l = Cx(&0)) /\ ~(b m = Cx(&0)) /\ ~(c n = Cx(&0)) /\       *)
(*            ~(l = 0 /\ m = 0 /\ n = 0) /\                                  *)
(*            (!z. vsum(0..l) (\i. a i * z pow i) +                          *)
(*                 vsum(0..m) (\i. b i * z pow i) =                          *)
(*                 vsum(0..n) (\i. c i * z pow i)) /\                        *)
(*            ~(?z. vsum(0..l) (\i. a i * z pow i) = Cx(&0) /\               *)
(*                  vsum(0..m) (\i. b i * z pow i) = Cx(&0))                 *)
(*            ==> MAX l (MAX m n)                                            *)
(*                < CARD {z | vsum(0..l) (\i. a i * z pow i) *               *)
(*                            vsum(0..m) (\i. b i * z pow i) *               *)
(*                            vsum(0..n) (\i. c i * z pow i) = Cx(&0)}       *)
(*   POLYNOMIAL_FERMAT                                                       *)
(*     |- !x y z l m n k.                                                    *)
(*            3 <= k /\                                                      *)
(*            ~(x l = Cx(&0)) /\ ~(y m = Cx(&0)) /\ ~(z n = Cx(&0)) /\       *)
(*            ~(l = 0 /\ m = 0 /\ n = 0) /\                                  *)
(*            ~(?w. vsum(0..l) (\i. x i * w pow i) = Cx(&0) /\               *)
(*                  vsum(0..m) (\i. y i * w pow i) = Cx(&0))                 *)
(*            ==> ~(!w. vsum(0..l) (\i. x i * w pow i) pow k +               *)
(*                      vsum(0..m) (\i. y i * w pow i) pow k =               *)
(*                      vsum(0..n) (\i. z i * w pow i) pow k)                *)
(*                                                                           *)
(* In the usual notation: let A, B and C be polynomials with complex         *)
(* coefficients, of the degrees l, m and n, such that A + B = C, that A and  *)
(* B have no common zero, and that not all three are constant. Then          *)
(*   max(l, m, n) <= N - 1,                                                  *)
(* where N is the number of the distinct complex zeros of the product A B C  *)
(* (the degree of the radical of A B C). This is the theorem of Mason and    *)
(* Stothers, the analogue for polynomials of the abc conjecture:             *)
(* W. W. Stothers, "Polynomial identities and Hauptmoduln", The Quarterly    *)
(* Journal of Mathematics 32 (1981), 349-370; R. C. Mason, Diophantine       *)
(* equations over function fields, Cambridge University Press, 1984. The     *)
(* proof here is the one with the Wronskian A B' - A' B: N. Snyder,          *)
(* "An alternate proof of Mason's theorem", Elemente der Mathematik 55       *)
(* (2000), 93-94. The best known corollary is Fermat's last theorem for      *)
(* polynomials: for k >= 3 there are no polynomials X, Y and Z with complex  *)
(* coefficients, not all three constant, X and Y without a common zero,      *)
(* such that X^k + Y^k = Z^k. No hypothesis is used, and this file needs     *)
(* HOL Light's library alone: its load reads no other proof of this          *)
(* repository. (The abc conjecture itself, for natural numbers, is the       *)
(* theorem ABC_RATIONAL_REDUCTION of ABC/abc_rational_deduction.ml.) The     *)
(* classical theorems hold over every field of characteristic 0; here they   *)
(* are proved for the complex numbers only. In the statements:               *)
(*                                                                           *)
(* - a, b, c and x, y, z are sequences of complex numbers, l, m, n and k are *)
(*   natural numbers, and vsum(0..l) (\i. a i * z pow i) is the value        *)
(*   a 0 + a 1 z + ... + a l z^l at the complex number z of the polynomial   *)
(*   with the coefficients a 0, ..., a l, as in the theorems of HOL Light    *)
(*   on polynomial functions (FTA, COMPLEX_POLYFUN_ROOTBOUND). Cx embeds the *)
(*   real numbers in the complex numbers and & the natural numbers in the    *)
(*   real numbers, so that Cx(&0) is the complex number 0.                   *)
(* - ~(a l = Cx(&0)) says that the degree is l exactly; the terms of the     *)
(*   sequence a after the l-th do not occur. In particular none of the       *)
(*   three polynomials is the zero polynomial.                               *)
(* - The polynomials A and B have no common zero if and only if they are     *)
(*   coprime, as the complex numbers are algebraically closed; with          *)
(*   A + B = C no two of the three then have a common zero.                  *)
(* - ~(l = 0 /\ m = 0 /\ n = 0) says that not all three are constant. It     *)
(*   cannot be left out (1 + 1 = 2: no zero at all), and neither can the     *)
(*   hypothesis on the common zeros (z^3 + z^3 = 2 z^3: one zero).           *)
(* - CARD s is the number of the elements of the set s; the set of the       *)
(*   zeros of A B C is finite. MAX is the larger of two natural numbers.     *)
(* - The inequality cannot be improved: 1 + (z^n - 1) = z^n has the degrees  *)
(*   0, n, n and the n + 1 zeros 0 and the n-th roots of unity.              *)
(* - In POLYNOMIAL_FERMAT the exponent 2 must be excluded:                   *)
(*   (z^2 - 1)^2 + (2 z)^2 = (z^2 + 1)^2.                                    *)
(*                                                                           *)
(* The route. Polynomial functions are entire functions, and the order of    *)
(* a zero is zero_order of Multivariate/cauchy.ml of HOL Light: for a        *)
(* polynomial function of degree n the orders of its zeros add up to n       *)
(* (NSUM_ZERO_ORDER_COMPLEX_POLYFUN, from the fundamental theorem of         *)
(* algebra). For two functions f and g let W = f g' - f' g.                  *)
(* (a) Let f and g be holomorphic near z, f not identically 0 near z,        *)
(*     f(z) = 0 and g(z) not 0, and let k be the order of f at z. Then W     *)
(*     has the order k - 1 at z and is not identically 0                     *)
(*     (MASON_STOTHERS_WRONSKIAN_ORDER): near z we have                      *)
(*     f(u) = (u - z)^k p(u) with p(z) not 0 (ZERO_ORDER_FACTOR), hence      *)
(*     f'(u) = (u - z)^(k-1) (k p(u) + (u - z) p'(u)) and                    *)
(*     W(u) = (u - z)^(k-1) h(u) with h(z) = - k p(z) g(z), which is not 0   *)
(*     (ZERO_ORDER_UNIQUE).                                                  *)
(* (b) An entire function f, not identically 0, with                         *)
(*     |z| |f(z)| <= B |z|^n for |z| >= A is a polynomial function of an     *)
(*     exact degree d < n (POLYNOMIAL_LIOUVILLE_DEGREE): it is a polynomial  *)
(*     function of degree at most n - 1 by LIOUVILLE_POLYNOMIAL, d is the    *)
(*     largest index of a coefficient that is not 0, and n = 0 is            *)
(*     impossible, as a constant c other than 0 has |z| |c| unbounded. So    *)
(*     the orders of the zeros of f add up to less than n                    *)
(*     (MASON_STOTHERS_ORDER_SUM).                                           *)
(* (c) Let f and g be entire functions without a common zero such that f,    *)
(*     g and f + g have finitely many zeros each, and at least one among     *)
(*     them. If |z| |W(z)| <= B |z|^d for |z| >= A, then the orders of the   *)
(*     zeros of f, of g and of f + g add up to less than d + N, where N is   *)
(*     the number of the distinct zeros of f g (f + g)                       *)
(*     (MASON_STOTHERS_ENTIRE). For W is also (f + g) g' - (f + g)' g, and   *)
(*     - W = g f' - g' f; at a zero of the product exactly one of f, g and   *)
(*     f + g vanishes, so by (a) the order of W there is the order of that   *)
(*     function less 1, and W is not identically 0. Hence the orders of W    *)
(*     at the N zeros add up to the sum of the orders of the three           *)
(*     functions less N; and by (b) they add up to less than d.              *)
(* (d) A polynomial function P of degree at most n has                       *)
(*     |P(z)| <= B |z|^n for |z| >= 1 (POLYNOMIAL_NORM_BOUND), and z P'(z)   *)
(*     is the polynomial function with the coefficients i c i                *)
(*     (POLYNOMIAL_EULER_DERIVATIVE). So for polynomial functions A and B    *)
(*     of the degrees l and m, |z| |A B' - A' B| <= K |z|^(l + m) for        *)
(*     |z| >= 1 (POLYNOMIAL_WRONSKIAN_BOUND).                                *)
(* (e) MASON_STOTHERS: the orders of the zeros of A, B and C add up to l,    *)
(*     m and n, and there is a zero, as otherwise l = m = n = 0. As          *)
(*     C = A + B, the function W = A B' - A' B is also A C' - A' C and       *)
(*     C B' - C' B, so that (d) gives the three exponents l + m, l + n and   *)
(*     n + m, and (c) gives l + m + n < l + m + N, l + m + n < l + n + N     *)
(*     and l + m + n < n + m + N: each of n, m and l is less than N.         *)
(* (f) The k-th power of a polynomial function P of degree n is a            *)
(*     polynomial function of degree k n (POLYNOMIAL_POW_DEGREE): it is an   *)
(*     entire function with |P(z)|^k <= B^k |z|^(n k) for |z| >= 1, so by    *)
(*     (b) a polynomial function of an exact degree d; and d is the sum of   *)
(*     the orders of its zeros, which are the zeros of P with k times        *)
(*     their orders (ZERO_ORDER_POW), so that d = k n.                       *)
(* (g) POLYNOMIAL_FERMAT: if X^k + Y^k = Z^k, then (e) for the three         *)
(*     powers, which are polynomial functions of the degrees k l, k m and    *)
(*     k n by (f), gives k l, k m, k n < N, where N is the number of the     *)
(*     distinct zeros of X Y Z, which is at most l + m + n                   *)
(*     (COMPLEX_POLYFUN_ROOTBOUND). With k >= 3 the sum of the three is      *)
(*     3 (l + m + n) <= k (l + m + n) < 3 N <= 3 (l + m + n).                *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   MASON_STOTHERS_WRONSKIAN_ORDER      the order of f g' - f' g at a zero  *)
(*                                       of f that is not a zero of g        *)
(*   MASON_STOTHERS_WRONSKIAN_SUM        f h' - f' h and h g' - h' g are     *)
(*                                       f g' - f' g if h = f + g            *)
(*   POLYNOMIAL_LIOUVILLE_DEGREE         an entire function f with           *)
(*                                       |z| |f(z)| <= B |z|^n for large     *)
(*                                       |z| is a polynomial function of an  *)
(*                                       exact degree less than n            *)
(*   MASON_STOTHERS_ORDER_SUM            the orders of its zeros add up to   *)
(*                                       less than n                         *)
(*   MASON_STOTHERS_NOT_EVENTUALLY_ZERO  an entire function with finitely    *)
(*                                       many zeros is not identically 0     *)
(*                                       near any point                      *)
(*   MASON_STOTHERS_ENTIRE               the inequality for entire           *)
(*                                       functions f, g and f + g            *)
(*   POLYNOMIAL_NORM_BOUND               |P(z)| <= B |z|^n for |z| >= 1      *)
(*   POLYNOMIAL_EULER_DERIVATIVE         z P'(z) as a polynomial function    *)
(*   POLYNOMIAL_WRONSKIAN_BOUND          |z| |A B' - A' B| <= K |z|^(l + m)  *)
(*                                       for |z| >= 1                        *)
(*   POLYNOMIAL_POW_DEGREE               the k-th power of a polynomial      *)
(*                                       function of degree n is one of      *)
(*                                       degree k n                          *)
(*                                                                           *)
(* Needs, of HOL Light only: Multivariate/cauchy.ml (zero_order,             *)
(* COMPLEX_POLYFUN_EVENTUALLY_ZERO, HOLOMORPHIC_COMPLEX_DERIVATIVE,          *)
(* HOLOMORPHIC_NOT_EVENTUALLY_CONST, HOLOMORPHIC_ON_COMPLEX_POLYFUN,         *)
(* LIOUVILLE_POLYNOMIAL, NSUM_ZERO_ORDER_COMPLEX_POLYFUN, ZERO_ORDER_FACTOR, *)
(* ZERO_ORDER_LMUL, ZERO_ORDER_NONZERO, ZERO_ORDER_POW, ZERO_ORDER_UNIQUE);  *)
(* and of the files that it reads, Multivariate/metric.ml (eventually),      *)
(* Multivariate/vectors.ml (norm, vsum, EUCLIDEAN_SPACE_INFINITE,            *)
(* NORM_ARITH, NORM_POS_LE, VSUM_EQ_NUMSEG, VSUM_NORM_LE, VSUM_SING_NUMSEG,  *)
(* VSUM_SUPERSET), Multivariate/topology.ml (at, ball, open, CENTRE_IN_BALL, *)
(* CONNECTED_UNIV, OPEN_BALL, OPEN_UNIV), Multivariate/complex_algebra.ml    *)
(* (Cx, COMPLEX_ADD_LID, COMPLEX_ADD_RID, COMPLEX_ENTIRE, COMPLEX_MUL_ASSOC, *)
(* COMPLEX_MUL_LID, COMPLEX_MUL_LZERO, COMPLEX_MUL_RID, COMPLEX_MUL_RZERO,   *)
(* COMPLEX_NEG_EQ_0, COMPLEX_NORM_CX, COMPLEX_NORM_MUL, COMPLEX_NORM_NZ,     *)
(* COMPLEX_NORM_POW, COMPLEX_POLYFUN_EQ_0, COMPLEX_POLYFUN_FINITE_ROOTS,     *)
(* COMPLEX_POLYFUN_ROOTBOUND, COMPLEX_POW_EQ_0, COMPLEX_RING,                *)
(* COMPLEX_SUB_LZERO, COMPLEX_SUB_REFL, COMPLEX_VEC_0, CX_INJ,               *)
(* VSUM_COMPLEX_LMUL, complex_pow) and Multivariate/canal.ml                 *)
(* (complex_derivative, has_complex_derivative, holomorphic_on,              *)
(* COMPLEX_DERIVATIVE_ADD, COMPLEX_DIFF_TAC,                                 *)
(* HAS_COMPLEX_DERIVATIVE_DERIVATIVE, HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE, *)
(* HAS_COMPLEX_DERIVATIVE_MUL_AT,                                            *)
(* HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN,                             *)
(* HAS_COMPLEX_DERIVATIVE_VSUM, HOLOMORPHIC_ON_ADD, HOLOMORPHIC_ON_CONST,    *)
(* HOLOMORPHIC_ON_ID, HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT,                  *)
(* HOLOMORPHIC_ON_MUL, HOLOMORPHIC_ON_POW, HOLOMORPHIC_ON_SUB,               *)
(* HOLOMORPHIC_ON_SUBSET).                                                   *)
(* Priority: complex.                                                        *)
(* ========================================================================= *)

(* This file reads no file of the repository. A file that needs it beside    *)
(* files of the repository names those first: they read the proof of the     *)
(* Riemann hypothesis and with it Multivariate/make_complex.ml of HOL Light, *)
(* which must be read before the files that need parts of it.                *)

type_invention_error := false;;
needs "Multivariate/cauchy.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The Wronskian at a zero. Let f and g be holomorphic on an open set s,     *)
(* let z be a point of s with f(z) = 0 and g(z) not 0, f not identically 0   *)
(* near z, and let w be f g' - f' g on s. Then w is not identically 0 on     *)
(* s, and its order at z is the order of f at z less 1.                      *)
(*                                                                           *)
(* With k the order of f at z: f(u) = (u - z)^k p(u) on a disc around z in   *)
(* s, where p is holomorphic and has no zero (ZERO_ORDER_FACTOR), and        *)
(* k = j + 1 as f(z) = 0. On the disc                                        *)
(* f'(u) = (u - z)^j ((j + 1) p(u) + (u - z) p'(u)), so that                 *)
(* w(u) = (u - z)^j h(u) with                                                *)
(* h(u) = (u - z) p(u) g'(u) - ((j + 1) p(u) + (u - z) p'(u)) g(u),          *)
(* which is holomorphic on the disc, and h(z) = - (j + 1) p(z) g(z) is not   *)
(* 0. So the order of w at z is j (ZERO_ORDER_UNIQUE). If w were 0 on s,     *)
(* then the zero function would be both (u - z)^j h(u) and                   *)
(* (u - z)^(j+1) h(u) on the disc, and its order at z both j and j + 1.      *)
(* ------------------------------------------------------------------------- *)

let MASON_STOTHERS_WRONSKIAN_ORDER = prove
 (`!f g w s z.
        open s /\ z IN s /\ f holomorphic_on s /\ g holomorphic_on s /\
        f z = Cx(&0) /\ ~(g z = Cx(&0)) /\
        ~(eventually (\u. f u = Cx(&0)) (at z)) /\
        (!u. u IN s
             ==> w u = f u * complex_derivative g u -
                       complex_derivative f u * g u)
        ==> ~(!u. u IN s ==> w u = Cx(&0)) /\
            zero_order w z + 1 = zero_order f z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`f:complex->complex`; `s:complex->bool`; `z:complex`]
    ZERO_ORDER_FACTOR) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`p:complex->complex`; `r:real`] THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `j:num` SUBST1_TAC)
   (SPEC `zero_order f z` num_CASES)
  THENL
   [REWRITE_TAC[complex_pow; COMPLEX_MUL_LID] THEN STRIP_TAC THEN
    ASM_MESON_TAC[CENTRE_IN_BALL];
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `!u. u IN ball(z,r)
        ==> complex_derivative f u =
            (u - z) pow j *
            (Cx(&(SUC j)) * p u + (u - z) * complex_derivative p u)`
  ASSUME_TAC THENL
   [X_GEN_TAC `u:complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_DERIVATIVE THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
    MAP_EVERY EXISTS_TAC
     [`\u:complex. (u - z) pow SUC j * p u`; `ball(z:complex,r)`] THEN
    ASM_SIMP_TAC[OPEN_BALL] THEN
    SUBGOAL_THEN
     `((\u. (u - z) pow SUC j) has_complex_derivative
       Cx(&(SUC j)) * (u - z) pow j) (at u) /\
      (p has_complex_derivative complex_derivative p u) (at u)`
    MP_TAC THENL
     [CONJ_TAC THENL
       [COMPLEX_DIFF_TAC THEN REWRITE_TAC[SUC_SUB1] THEN
        CONV_TAC COMPLEX_RING;
        REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
        ASM_MESON_TAC[HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT; OPEN_BALL]];
      DISCH_THEN(MP_TAC o MATCH_MP HAS_COMPLEX_DERIVATIVE_MUL_AT) THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC(MESON[]
       `f' = g'
        ==> (f has_complex_derivative f') net
            ==> (f has_complex_derivative g') net`) THEN
      REWRITE_TAC[complex_pow] THEN CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `g holomorphic_on ball(z,r) /\
    complex_derivative g holomorphic_on ball(z,r) /\
    complex_derivative p holomorphic_on ball(z,r)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[HOLOMORPHIC_ON_SUBSET; HOLOMORPHIC_COMPLEX_DERIVATIVE;
                  OPEN_BALL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?h. h holomorphic_on ball(z,r) /\ ~(h z = Cx(&0)) /\
        !u. u IN ball(z,r) ==> (w:complex->complex) u = (u - z) pow j * h u`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC
     `\u. (u - z) * p u * complex_derivative g u -
          (Cx(&(SUC j)) * p u + (u - z) * complex_derivative p u) * g u` THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REPEAT(FIRST
       [MATCH_MP_TAC HOLOMORPHIC_ON_SUB; MATCH_MP_TAC HOLOMORPHIC_ON_ADD;
        MATCH_MP_TAC HOLOMORPHIC_ON_MUL] THEN CONJ_TAC) THEN
      ASM_REWRITE_TAC[HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_ID; ETA_AX];
      REWRITE_TAC[COMPLEX_SUB_REFL; COMPLEX_MUL_LZERO; COMPLEX_ADD_RID;
                  COMPLEX_SUB_LZERO; COMPLEX_NEG_EQ_0; COMPLEX_ENTIRE;
                  CX_INJ; REAL_OF_NUM_EQ; NOT_SUC] THEN
      ASM_MESON_TAC[CENTRE_IN_BALL];
      X_GEN_TAC `u:complex` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(u:complex) IN s` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[complex_pow] THEN CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `!u. u IN ball(z,r) ==> (u - z) pow j * h u = Cx(&0)`
    ASSUME_TAC THENL [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPECL [`\u:complex. Cx(&0)`; `h:complex->complex`; `z:complex`;
                   `SUC j`; `r:real`] ZERO_ORDER_UNIQUE) THEN
    MP_TAC(ISPECL [`\u:complex. Cx(&0)`; `h:complex->complex`; `z:complex`;
                   `j:num`; `r:real`] ZERO_ORDER_UNIQUE) THEN
    ASM_SIMP_TAC[complex_pow; GSYM COMPLEX_MUL_ASSOC; COMPLEX_MUL_RZERO] THEN
    DISCH_THEN SUBST1_TAC THEN ARITH_TAC;
    REWRITE_TAC[GSYM ADD1; SUC_INJ] THEN MATCH_MP_TAC ZERO_ORDER_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`h:complex->complex`; `r:real`] THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Wronskian and sums: if h = f + g, then                                *)
(*   f h' - f' h = f g' - f' g   and   h g' - h' g = f g' - f' g,            *)
(* as h' = f' + g' (COMPLEX_DERIVATIVE_ADD).                                 *)
(* ------------------------------------------------------------------------- *)

let MASON_STOTHERS_WRONSKIAN_SUM = prove
 (`!f g h.
        f holomorphic_on (:complex) /\ g holomorphic_on (:complex) /\
        (!z. f z + g z = h z)
        ==> !z. f z * complex_derivative h z - complex_derivative f z * h z =
                f z * complex_derivative g z - complex_derivative f z * g z /\
                h z * complex_derivative g z - complex_derivative h z * g z =
                f z * complex_derivative g z - complex_derivative f z * g z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
  SUBGOAL_THEN `h = \z. (f:complex->complex) z + g z` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `complex_derivative (\z. (f:complex->complex) z + g z) z =
    complex_derivative f z + complex_derivative g z`
  SUBST1_TAC THENL
   [MATCH_MP_TAC COMPLEX_DERIVATIVE_ADD THEN
    ASM_MESON_TAC[HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT; OPEN_UNIV; IN_UNIV];
    REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* Entire functions of polynomial growth.                                    *)
(*                                                                           *)
(* POLYNOMIAL_LIOUVILLE_DEGREE: an entire function f, not identically 0,     *)
(* with |z| |f(z)| <= B |z|^n for |z| >= A is a polynomial function of an    *)
(* exact degree d < n. For |z| >= max(A,1) the hypothesis gives              *)
(* |f(z)| <= B |z|^(n-1) (with n - 1 = 0 if n = 0), so that f is a           *)
(* polynomial function with coefficients c 0, ..., c (n - 1) by              *)
(* LIOUVILLE_POLYNOMIAL; they are not all 0 (COMPLEX_POLYFUN_EQ_0); let d    *)
(* be the largest index with c d not 0 (num_MAX). If n were 0, then d = 0    *)
(* and f would be the constant c 0, but |z| |c 0| is larger than B at        *)
(* z = |A| + (|B| + 1) / |c 0|. (The step to the largest index is also       *)
(* COMPLEX_POLYFUN_EXACT_DEGREE of Baker/bridge.ml of HOL Light; that file   *)
(* reads Library/ringtheory.ml, 100/transcendence.ml and more of the         *)
(* library, which nothing else here needs.)                                  *)
(*                                                                           *)
(* MASON_STOTHERS_ORDER_SUM: such a function has finitely many zeros, and    *)
(* their orders add up to less than n (NSUM_ZERO_ORDER_COMPLEX_POLYFUN).     *)
(* ------------------------------------------------------------------------- *)

let POLYNOMIAL_LIOUVILLE_DEGREE = prove
 (`!f A B n.
        f holomorphic_on (:complex) /\ ~(!z. f z = Cx(&0)) /\
        (!z. A <= norm z ==> norm z * norm(f z) <= B * norm z pow n)
        ==> ?c d. d < n /\ ~(c d = Cx(&0)) /\
                  !z. f z = vsum(0..d) (\i. c i * z pow i)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "gr"))) THEN
  SUBGOAL_THEN
   `!z. max A (&1) <= norm z
        ==> norm((f:complex->complex) z) <= B * norm z pow (n - 1)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN REWRITE_TAC[REAL_MAX_LE] THEN STRIP_TAC THEN
    REMOVE_THEN "gr" (MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `p:num` SUBST1_TAC)
     (SPEC `n:num` num_CASES) THEN
    REWRITE_TAC[SUC_SUB1; ARITH_RULE `0 - 1 = 0`; real_pow] THEN
    DISCH_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `norm(z:complex) * norm((f:complex->complex) z)` THEN
      ASM_REWRITE_TAC[] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[NORM_POS_LE];
      MATCH_MP_TAC REAL_LE_LCANCEL_IMP THEN EXISTS_TAC `norm(z:complex)` THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`f:complex->complex`; `max A (&1)`; `B:real`; `n - 1`]
    LIOUVILLE_POLYNOMIAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `c:num->complex` o MATCH_MP (MESON[]
   `(!z. f z = vsum s (\k. q k * z pow k))
    ==> ?c. !z. (f:complex->complex) z = vsum s (\i. c i * z pow i)`)) THEN
  SUBGOAL_THEN
   `?d. (d <= n - 1 /\ ~((c:num->complex) d = Cx(&0))) /\
        (!i. i <= n - 1 /\ ~(c i = Cx(&0)) ==> i <= d)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM num_MAX] THEN CONJ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
    UNDISCH_TAC `~(!z. (f:complex->complex) z = Cx(&0))` THEN
    ASM_REWRITE_TAC[COMPLEX_POLYFUN_EQ_0; IN_NUMSEG; LE_0] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    SUBGOAL_THEN `d = 0` SUBST_ALL_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < norm((c:num->complex) 0)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_NORM_NZ]; ALL_TAC] THEN
    REMOVE_THEN "gr" (MP_TAC o SPEC
     `Cx(abs A + (abs B + &1) / norm((c:num->complex) 0))`) THEN
    ASM_REWRITE_TAC[ARITH; VSUM_SING_NUMSEG; complex_pow; real_pow;
                    COMPLEX_MUL_RID; COMPLEX_NORM_CX; REAL_MUL_RID] THEN
    ABBREV_TAC `N = norm((c:num->complex) 0)` THEN
    SUBGOAL_THEN
     `&0 <= (abs B + &1) / N /\ &0 <= abs A * N /\
      (abs A + (abs B + &1) / N) * N = abs A * N + abs B + &1`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_DIV; REAL_LE_MUL; REAL_LT_IMP_LE; REAL_ABS_POS;
                   REAL_ARITH `&0 <= abs b + &1`; REAL_ADD_RDISTRIB;
                   REAL_DIV_RMUL; REAL_LT_IMP_NZ];
      ASM_SIMP_TAC[REAL_ARITH `&0 <= y ==> abs(abs a + y) = abs a + y`] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`c:num->complex`; `d:num`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN MATCH_MP_TAC VSUM_SUPERSET THEN
  ASM_REWRITE_TAC[SUBSET_NUMSEG; LE_0; IN_NUMSEG] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(c:num->complex) i = Cx(&0)`
   (fun th -> REWRITE_TAC[th; COMPLEX_MUL_LZERO; COMPLEX_VEC_0]) THEN
  ASM_MESON_TAC[]);;

let MASON_STOTHERS_ORDER_SUM = prove
 (`!f A B n.
        f holomorphic_on (:complex) /\ ~(!z. f z = Cx(&0)) /\
        (!z. A <= norm z ==> norm z * norm(f z) <= B * norm z pow n)
        ==> FINITE {z | f z = Cx(&0)} /\
            nsum {z | f z = Cx(&0)} (zero_order f) < n`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP POLYNOMIAL_LIOUVILLE_DEGREE) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->complex`
   (X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `f = \z. vsum(0..d) (\i. c i * z pow i)` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM]; ALL_TAC] THEN
  ASM_SIMP_TAC[NSUM_ZERO_ORDER_COMPLEX_POLYFUN;
               COMPLEX_POLYFUN_FINITE_ROOTS] THEN
  EXISTS_TAC `d:num` THEN ASM_REWRITE_TAC[IN_NUMSEG; LE_0; LE_REFL]);;

(* ------------------------------------------------------------------------- *)
(* The inequality for entire functions.                                      *)
(*                                                                           *)
(* MASON_STOTHERS_NOT_EVENTUALLY_ZERO: an entire function with finitely      *)
(* many zeros is not identically 0 near any point z                          *)
(* (HOLOMORPHIC_NOT_EVENTUALLY_CONST; the set of all complex numbers is      *)
(* infinite). This is the condition under which the theorems of HOL Light    *)
(* determine the order of a function at z.                                   *)
(*                                                                           *)
(* MASON_STOTHERS_ENTIRE: let f and g be entire functions without a common   *)
(* zero such that f, g and f + g have finitely many zeros each and at        *)
(* least one among them, and let w = f g' - f' g. If                         *)
(* |z| |w(z)| <= B |z|^d for |z| >= A, then the orders of the zeros of f,    *)
(* of g and of f + g add up to less than d + N, where N is the number of     *)
(* the distinct zeros of f g (f + g).                                        *)
(*                                                                           *)
(* Let z be a zero of f g (f + g). If f(z) = 0, then g(z) and (f + g)(z)     *)
(* are not 0, and the order of w at z is the order of f at z less 1          *)
(* (MASON_STOTHERS_WRONSKIAN_ORDER). If g(z) = 0, the same holds with the    *)
(* order of g, as - w = g f' - g' f (and ZERO_ORDER_LMUL for the factor      *)
(* - 1). If (f + g)(z) = 0, then f(z) and g(z) are not 0, and the same       *)
(* holds with the order of f + g, as w = (f + g) g' - (f + g)' g             *)
(* (MASON_STOTHERS_WRONSKIAN_SUM). In each case w is not identically 0.      *)
(* So, over the set s of the N zeros of f g (f + g), the sum of the          *)
(* orders of w and N is the sum of the orders of f, g and f + g, each of     *)
(* which has the order 0 where it is not 0 (ZERO_ORDER_NONZERO). The         *)
(* orders of w over s add up to at most the sum of the orders of all         *)
(* zeros of w, which is less than d (MASON_STOTHERS_ORDER_SUM).              *)
(* ------------------------------------------------------------------------- *)

let MASON_STOTHERS_NOT_EVENTUALLY_ZERO = prove
 (`!f z. f holomorphic_on (:complex) /\ FINITE {w | f w = Cx(&0)}
         ==> ~(eventually (\w. f w = Cx(&0)) (at z))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:complex->complex`; `(:complex)`; `z:complex`; `Cx(&0)`]
    HOLOMORPHIC_NOT_EVENTUALLY_CONST) THEN
  ASM_REWRITE_TAC[OPEN_UNIV; CONNECTED_UNIV; IN_UNIV] THEN DISCH_TAC THEN
  UNDISCH_TAC `FINITE {w | (f:complex->complex) w = Cx(&0)}` THEN
  ASM_REWRITE_TAC[UNIV_GSPEC; GSYM INFINITE; EUCLIDEAN_SPACE_INFINITE]);;

let MASON_STOTHERS_ENTIRE = prove
 (`!f g. f holomorphic_on (:complex) /\ g holomorphic_on (:complex) /\
         FINITE {z | f z = Cx(&0)} /\ FINITE {z | g z = Cx(&0)} /\
         FINITE {z | f z + g z = Cx(&0)} /\
         ~(?z. f z = Cx(&0) /\ g z = Cx(&0)) /\
         (?z. f z * g z * (f z + g z) = Cx(&0))
         ==> !A B d.
               (!z. A <= norm z
                    ==> norm z *
                        norm(f z * complex_derivative g z -
                             complex_derivative f z * g z)
                        <= B * norm z pow d)
               ==> nsum {z | f z = Cx(&0)} (zero_order f) +
                   nsum {z | g z = Cx(&0)} (zero_order g) +
                   nsum {z | f z + g z = Cx(&0)}
                        (zero_order (\z. f z + g z))
                   < d + CARD {z | f z * g z * (f z + g z) = Cx(&0)}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `?w. !z. w z = (f:complex->complex) z * complex_derivative g z -
                  complex_derivative f z * g z`
   (X_CHOOSE_THEN `w:complex->complex` (LABEL_TAC "w"))
  THENL
   [EXISTS_TAC
     `\z. (f:complex->complex) z * complex_derivative g z -
          complex_derivative f z * g z` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "w" (fun th -> REWRITE_TAC[GSYM th]) THEN
  DISCH_THEN(LABEL_TAC "gr") THEN
  SUBGOAL_THEN `(w:complex->complex) holomorphic_on (:complex)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `w = \z. (f:complex->complex) z * complex_derivative g z -
              complex_derivative f z * g z`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[FUN_EQ_THM]; ALL_TAC] THEN
    REPEAT(FIRST
     [MATCH_MP_TAC HOLOMORPHIC_ON_SUB; MATCH_MP_TAC HOLOMORPHIC_ON_MUL] THEN
     CONJ_TAC) THEN
    ASM_SIMP_TAC[HOLOMORPHIC_COMPLEX_DERIVATIVE; OPEN_UNIV; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\z. (f:complex->complex) z + g z) holomorphic_on (:complex)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[HOLOMORPHIC_ON_ADD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!z. ~(eventually (\u. (f:complex->complex) u = Cx(&0)) (at z))) /\
    (!z. ~(eventually (\u. (g:complex->complex) u = Cx(&0)) (at z))) /\
    (!z. ~(eventually (\u. (f:complex->complex) u + g u = Cx(&0)) (at z)))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN GEN_TAC THEN
    MATCH_MP_TAC MASON_STOTHERS_NOT_EVENTUALLY_ZERO THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. f z * g z * (f z + g z) = Cx(&0)
        ==> ~(!u. (w:complex->complex) u = Cx(&0)) /\
            zero_order w z + 1 =
            zero_order f z + zero_order g z +
            zero_order (\z. f z + g z) z`
  (LABEL_TAC "pt") THENL
   [X_GEN_TAC `z:complex` THEN REWRITE_TAC[COMPLEX_ENTIRE] THEN
    STRIP_TAC THENL
     [SUBGOAL_THEN `~((g:complex->complex) z = Cx(&0))` ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`f:complex->complex`; `g:complex->complex`; `w:complex->complex`;
        `(:complex)`; `z:complex`] MASON_STOTHERS_WRONSKIAN_ORDER) THEN
      ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN
      ASM_SIMP_TAC[ZERO_ORDER_NONZERO; COMPLEX_ADD_LID; ADD_CLAUSES];
      SUBGOAL_THEN `~((f:complex->complex) z = Cx(&0))` ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`g:complex->complex`; `f:complex->complex`;
        `\u. --Cx(&1) * (w:complex->complex) u`;
        `(:complex)`; `z:complex`] MASON_STOTHERS_WRONSKIAN_ORDER) THEN
      ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN
      ANTS_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`w:complex->complex`; `(:complex)`; `z:complex`; `--Cx(&1)`]
       ZERO_ORDER_LMUL) THEN
      ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV; COMPLEX_NEG_EQ_0; CX_INJ;
                      REAL_OF_NUM_EQ; ARITH_EQ] THEN
      DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[ZERO_ORDER_NONZERO; COMPLEX_ADD_RID; ADD_CLAUSES;
                   COMPLEX_ENTIRE; COMPLEX_NEG_EQ_0; CX_INJ; REAL_OF_NUM_EQ;
                   ARITH_EQ];
      SUBGOAL_THEN
       `~((f:complex->complex) z = Cx(&0)) /\
        ~((g:complex->complex) z = Cx(&0))`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC
         `~(?z. (f:complex->complex) z = Cx(&0) /\ g z = Cx(&0))` THEN
        REWRITE_TAC[NOT_EXISTS_THM] THEN
        DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN
        UNDISCH_TAC `(f:complex->complex) z + g z = Cx(&0)` THEN
        CONV_TAC COMPLEX_RING;
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`\z. (f:complex->complex) z + g z`; `g:complex->complex`;
        `w:complex->complex`; `(:complex)`; `z:complex`]
       MASON_STOTHERS_WRONSKIAN_ORDER) THEN
      ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN
      ANTS_TAC THENL
       [MP_TAC(ISPECL
         [`f:complex->complex`; `g:complex->complex`;
          `\z. (f:complex->complex) z + g z`]
         MASON_STOTHERS_WRONSKIAN_SUM) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[ZERO_ORDER_NONZERO; ADD_CLAUSES]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(!u. (w:complex->complex) u = Cx(&0))` ASSUME_TAC THENL
   [FIRST_X_ASSUM(X_CHOOSE_TAC `z:complex` o check (is_exists o concl)) THEN
    USE_THEN "pt" (MP_TAC o SPEC `z:complex`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  REMOVE_THEN "w" (K ALL_TAC) THEN
  MP_TAC(ISPECL [`w:complex->complex`; `A:real`; `B:real`; `d:num`]
    MASON_STOTHERS_ORDER_SUM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `s = {z | (f:complex->complex) z * g z * (f z + g z) = Cx(&0)}` THEN
  SUBGOAL_THEN `FINITE(s:complex->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN
    REWRITE_TAC[COMPLEX_ENTIRE; SET_RULE
     `{z:complex | P z \/ Q z} = {z | P z} UNION {z | Q z}`] THEN
    ASM_REWRITE_TAC[FINITE_UNION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nsum s (\z. zero_order (w:complex->complex) z + 1) =
    nsum s (\z. zero_order f z + zero_order g z +
                zero_order (\z. f z + g z) z)`
  MP_TAC THENL
   [MATCH_MP_TAC NSUM_EQ THEN EXPAND_TAC "s" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NSUM_ADD; NSUM_CONST; MULT_CLAUSES; ETA_AX] THEN
  SUBGOAL_THEN
   `nsum s (zero_order f) = nsum {z | f z = Cx(&0)} (zero_order f) /\
    nsum s (zero_order g) = nsum {z | g z = Cx(&0)} (zero_order g) /\
    nsum s (zero_order (\z. f z + g z)) =
    nsum {z | f z + g z = Cx(&0)} (zero_order (\z. f z + g z))`
   (fun th -> REWRITE_TAC[th])
  THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC NSUM_SUPERSET THEN EXPAND_TAC "s" THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    SIMP_TAC[ZERO_ORDER_NONZERO; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`s:complex->bool`; `{z | (w:complex->complex) z = Cx(&0)}`;
    `zero_order (w:complex->complex)`] NSUM_SUBSET) THEN
  ASM_REWRITE_TAC[IN_DIFF; IN_ELIM_THM] THEN ANTS_TAC THENL
   [SIMP_TAC[ZERO_ORDER_NONZERO]; ALL_TAC] THEN
  UNDISCH_TAC
   `nsum {z | (w:complex->complex) z = Cx(&0)} (zero_order w) < d` THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Polynomial functions: the growth of P, of z P'(z) and of A B' - A' B.     *)
(*                                                                           *)
(* POLYNOMIAL_NORM_BOUND: |c 0 + ... + c n z^n| <= B |z|^n for |z| >= 1,     *)
(* with B = |c 0| + ... + |c n| (the library has the bound e |z|^(n+1) for   *)
(* every e > 0 and large |z|, COMPLEX_POLYFUN_EXTREMAL_LEMMA; here the       *)
(* exponent n is needed).                                                    *)
(*                                                                           *)
(* POLYNOMIAL_EULER_DERIVATIVE: z times the derivative of the polynomial     *)
(* function with the coefficients c i is the polynomial function with the    *)
(* coefficients i c i. (The derivative itself, the sum of the                *)
(* c i i z^(i-1), is also HAS_COMPLEX_DERIVATIVE_POLYFUN of                  *)
(* Baker/nf_order.ml of HOL Light, a file that reads the number fields of    *)
(* ANT/; here it is the first step of the proof.)                            *)
(*                                                                           *)
(* POLYNOMIAL_WRONSKIAN_BOUND: for polynomial functions A and B of the       *)
(* degrees at most l and m, |z| |A B' - A' B| <= K |z|^(l + m) for           *)
(* |z| >= 1: the product with z is A (z B') - (z A') B, and the four         *)
(* factors are bounded by the first lemma, z A' and z B' through the         *)
(* second.                                                                   *)
(* ------------------------------------------------------------------------- *)

let POLYNOMIAL_NORM_BOUND = prove
 (`!c n. ?B. !z. &1 <= norm z
                 ==> norm(vsum(0..n) (\i. c i * z pow i)) <= B * norm z pow n`,
  REPEAT GEN_TAC THEN
  EXISTS_TAC `sum(0..n) (\i. norm((c:num->complex) i))` THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM SUM_RMUL] THEN
  MATCH_MP_TAC VSUM_NORM_LE THEN
  REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; COMPLEX_NORM_MUL;
              COMPLEX_NORM_POW] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_SIMP_TAC[NORM_POS_LE; REAL_POW_MONO]);;

let POLYNOMIAL_EULER_DERIVATIVE = prove
 (`!c n z. z * complex_derivative (\z. vsum(0..n) (\i. c i * z pow i)) z =
           vsum(0..n) (\i. (Cx(&i) * c i) * z pow i)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `complex_derivative (\z. vsum(0..n) (\i. c i * z pow i)) z =
    vsum(0..n) (\i. c i * Cx(&i) * z pow (i - 1))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_DERIVATIVE THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_VSUM THEN
    REWRITE_TAC[FINITE_NUMSEG] THEN REPEAT STRIP_TAC THEN
    COMPLEX_DIFF_TAC THEN CONV_TAC COMPLEX_RING;
    SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
    MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `j:num` SUBST1_TAC)
     (SPEC `i:num` num_CASES) THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO; SUC_SUB1;
                complex_pow] THEN
    CONV_TAC COMPLEX_RING]);;

let POLYNOMIAL_WRONSKIAN_BOUND = prove
 (`!a b l m.
        ?K. !z. &1 <= norm z
                ==> norm z *
                    norm(vsum(0..l) (\i. a i * z pow i) *
                         complex_derivative
                           (\z. vsum(0..m) (\i. b i * z pow i)) z -
                         complex_derivative
                           (\z. vsum(0..l) (\i. a i * z pow i)) z *
                         vsum(0..m) (\i. b i * z pow i))
                    <= K * norm z pow (l + m)`,
  REPEAT GEN_TAC THEN
  X_CHOOSE_TAC `A:real`
   (SPECL [`a:num->complex`; `l:num`] POLYNOMIAL_NORM_BOUND) THEN
  X_CHOOSE_TAC `B:real`
   (SPECL [`b:num->complex`; `m:num`] POLYNOMIAL_NORM_BOUND) THEN
  X_CHOOSE_TAC `A':real`
   (SPECL [`\i. Cx(&i) * (a:num->complex) i`; `l:num`]
     POLYNOMIAL_NORM_BOUND) THEN
  X_CHOOSE_TAC `B':real`
   (SPECL [`\i. Cx(&i) * (b:num->complex) i`; `m:num`]
     POLYNOMIAL_NORM_BOUND) THEN
  EXISTS_TAC `A * B' + A' * B:real` THEN X_GEN_TAC `z:complex` THEN
  DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`)) THEN
  ASM_REWRITE_TAC[GSYM POLYNOMIAL_EULER_DERIVATIVE] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL] THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[GSYM COMPLEX_NORM_MUL; COMPLEX_RING
   `z * (p * q' - p' * q) = p * (z * q') - (z * p') * q`] THEN
  REWRITE_TAC[REAL_POW_ADD; REAL_ARITH
   `(a * b' + a' * b) * zl * zm:real =
    (a * zl) * (b' * zm) + (a' * zl) * (b * zm)`] THEN
  MATCH_MP_TAC(NORM_ARITH
   `norm(x:complex) <= a /\ norm y <= b ==> norm(x - y) <= a + b`) THEN
  REWRITE_TAC[COMPLEX_NORM_MUL] THEN CONJ_TAC THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN
  ASM_SIMP_TAC[NORM_POS_LE; REAL_LE_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The theorem of Mason and Stothers.                                        *)
(*                                                                           *)
(* The polynomial functions A, B and C of the degrees l, m and n are         *)
(* entire, each has finitely many zeros (COMPLEX_POLYFUN_FINITE_ROOTS), and  *)
(* the orders of these add up to l, m and n                                  *)
(* (NSUM_ZERO_ORDER_COMPLEX_POLYFUN). One of the three has a zero: if not,   *)
(* the three sums are empty and l = m = n = 0. So MASON_STOTHERS_ENTIRE      *)
(* applies to f = A and g = B, with f + g = C: for every bound               *)
(* |z| |A B' - A' B| <= K |z|^d for |z| >= 1 it gives                        *)
(* l + m + n < d + N, where N is the number of the distinct zeros of         *)
(* A B C. By MASON_STOTHERS_WRONSKIAN_SUM,                                   *)
(*   A C' - A' C = A B' - A' B   and   C B' - C' B = A B' - A' B,            *)
(* and POLYNOMIAL_WRONSKIAN_BOUND for the pairs (A,B), (A,C) and (C,B)       *)
(* gives the exponents d = l + m, l + n and n + m. Hence n < N, m < N and    *)
(* l < N.                                                                    *)
(* ------------------------------------------------------------------------- *)

let MASON_STOTHERS = prove
 (`!a b c l m n.
        ~(a l = Cx(&0)) /\ ~(b m = Cx(&0)) /\ ~(c n = Cx(&0)) /\
        ~(l = 0 /\ m = 0 /\ n = 0) /\
        (!z. vsum(0..l) (\i. a i * z pow i) + vsum(0..m) (\i. b i * z pow i) =
             vsum(0..n) (\i. c i * z pow i)) /\
        ~(?z. vsum(0..l) (\i. a i * z pow i) = Cx(&0) /\
              vsum(0..m) (\i. b i * z pow i) = Cx(&0))
        ==> MAX l (MAX m n)
            < CARD {z | vsum(0..l) (\i. a i * z pow i) *
                        vsum(0..m) (\i. b i * z pow i) *
                        vsum(0..n) (\i. c i * z pow i) = Cx(&0)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE {z | vsum(0..l) (\i. a i * z pow i) = Cx(&0)} /\
    FINITE {z | vsum(0..m) (\i. b i * z pow i) = Cx(&0)} /\
    FINITE {z | vsum(0..n) (\i. c i * z pow i) = Cx(&0)}`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[COMPLEX_POLYFUN_FINITE_ROOTS; IN_NUMSEG; LE_0] THEN
    ASM_MESON_TAC[LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?z. vsum(0..l) (\i. a i * z pow i) * vsum(0..m) (\i. b i * z pow i) *
        vsum(0..n) (\i. c i * z pow i) = Cx(&0)`
  ASSUME_TAC THENL
   [REWRITE_TAC[COMPLEX_ENTIRE] THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    GEN_REWRITE_TAC LAND_CONV [NOT_EXISTS_THM] THEN
    REWRITE_TAC[DE_MORGAN_THM] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`a:num->complex`; `l:num`]
      NSUM_ZERO_ORDER_COMPLEX_POLYFUN) THEN
    MP_TAC(SPECL [`b:num->complex`; `m:num`]
      NSUM_ZERO_ORDER_COMPLEX_POLYFUN) THEN
    MP_TAC(SPECL [`c:num->complex`; `n:num`]
      NSUM_ZERO_ORDER_COMPLEX_POLYFUN) THEN
    ASM_REWRITE_TAC[EMPTY_GSPEC; NSUM_CLAUSES] THEN
    UNDISCH_TAC `~(l = 0 /\ m = 0 /\ n = 0)` THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\z. vsum(0..l) (\i. a i * z pow i)`;
    `\z. vsum(0..m) (\i. b i * z pow i)`] MASON_STOTHERS_ENTIRE) THEN
  ASM_REWRITE_TAC[HOLOMORPHIC_ON_COMPLEX_POLYFUN] THEN
  ASM_SIMP_TAC[NSUM_ZERO_ORDER_COMPLEX_POLYFUN] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\z. vsum(0..l) (\i. a i * z pow i)`;
    `\z. vsum(0..m) (\i. b i * z pow i)`;
    `\z. vsum(0..n) (\i. c i * z pow i)`] MASON_STOTHERS_WRONSKIAN_SUM) THEN
  ASM_REWRITE_TAC[HOLOMORPHIC_ON_COMPLEX_POLYFUN] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`a:num->complex`; `b:num->complex`; `l:num`; `m:num`]
    POLYNOMIAL_WRONSKIAN_BOUND) THEN
  DISCH_THEN(X_CHOOSE_THEN `K:real` (ANTE_RES_THEN MP_TAC)) THEN
  MP_TAC(SPECL [`a:num->complex`; `c:num->complex`; `l:num`; `n:num`]
    POLYNOMIAL_WRONSKIAN_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `K:real` (ANTE_RES_THEN MP_TAC)) THEN
  MP_TAC(SPECL [`c:num->complex`; `b:num->complex`; `n:num`; `m:num`]
    POLYNOMIAL_WRONSKIAN_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `K:real` (ANTE_RES_THEN MP_TAC)) THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Fermat's last theorem for polynomials.                                    *)
(*                                                                           *)
(* POLYNOMIAL_POW_DEGREE: the k-th power of a polynomial function P of the   *)
(* degree n is a polynomial function of the degree k n. With                 *)
(* |P(z)| <= B |z|^n for |z| >= 1 (POLYNOMIAL_NORM_BOUND), the k-th power    *)
(* is an entire function f, not identically 0, with                          *)
(* |z| |f(z)| <= B^k |z|^(n k + 1) for |z| >= 1, so that it is a             *)
(* polynomial function with coefficients q 0, ..., q d, where q d is not     *)
(* 0 (POLYNOMIAL_LIOUVILLE_DEGREE). Then d is the sum of the orders of the   *)
(* zeros of f (NSUM_ZERO_ORDER_COMPLEX_POLYFUN); these are zeros of P, f     *)
(* has the order 0 at the zeros of P that are not zeros of f (if k = 0),     *)
(* and the order of f at a zero of P is k times that of P                    *)
(* (ZERO_ORDER_POW); so d = k n. (The product of two polynomial functions    *)
(* with its top coefficient is TL_ZERO_POLY_MUL of Baker/twolog_zero.ml of   *)
(* HOL Light, from which the statement also follows by induction on k; that  *)
(* file reads Library/ringtheory.ml, 100/transcendence.ml and more of the    *)
(* library. The proof here needs Multivariate/cauchy.ml only.)               *)
(*                                                                           *)
(* POLYNOMIAL_FERMAT: let X^k + Y^k = Z^k with k >= 3. The three powers      *)
(* are polynomial functions of the degrees k l, k m and k n, not all 0 as    *)
(* k is not 0, and the first two have no common zero, so MASON_STOTHERS      *)
(* gives MAX (k l) (MAX (k m) (k n)) < N, where N is the number of the       *)
(* points at which X, Y or Z vanishes. Each of X, Y and Z has at most as     *)
(* many zeros as its degree (COMPLEX_POLYFUN_ROOTBOUND), so                  *)
(* N <= l + m + n (CARD_UNION_LE). With 3 l <= k l, 3 m <= k m and           *)
(* 3 n <= k n this is a contradiction.                                       *)
(* ------------------------------------------------------------------------- *)

let POLYNOMIAL_POW_DEGREE = prove
 (`!c n k. ~(c n = Cx(&0))
           ==> ?d. ~(d(k * n) = Cx(&0)) /\
                   !z. vsum(0..n) (\i. c i * z pow i) pow k =
                       vsum(0..k * n) (\i. d i * z pow i)`,
  REPEAT STRIP_TAC THEN
  X_CHOOSE_TAC `B:real`
   (SPECL [`c:num->complex`; `n:num`] POLYNOMIAL_NORM_BOUND) THEN
  MP_TAC(ISPECL
   [`\z. vsum(0..n) (\i. c i * z pow i) pow k`; `&1`; `(B:real) pow k`;
    `n * k + 1`] POLYNOMIAL_LIOUVILLE_DEGREE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN
      REWRITE_TAC[HOLOMORPHIC_ON_COMPLEX_POLYFUN];
      REWRITE_TAC[COMPLEX_POW_EQ_0; FORALL_AND_THM; COMPLEX_POLYFUN_EQ_0;
                  IN_NUMSEG; LE_0] THEN
      ASM_MESON_TAC[LE_REFL];
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      REWRITE_TAC[COMPLEX_NORM_POW; REAL_POW_ADD; REAL_POW_1;
                  GSYM REAL_POW_POW; REAL_MUL_ASSOC; GSYM REAL_POW_MUL] THEN
      GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC[NORM_POS_LE]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num->complex` (X_CHOOSE_THEN `d:num`
   (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eq"))))) THEN
  SUBGOAL_THEN `d:num = k * n` SUBST_ALL_TAC THENL
   [MP_TAC(SPECL [`q:num->complex`; `d:num`]
      NSUM_ZERO_ORDER_COMPLEX_POLYFUN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REMOVE_THEN "eq" (fun th -> REWRITE_TAC[GSYM th]) THEN
    TRANS_TAC EQ_TRANS
     `nsum {z | vsum(0..n) (\i. c i * z pow i) = Cx(&0)}
           (zero_order (\z. vsum(0..n) (\i. c i * z pow i) pow k))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC NSUM_SUPERSET THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM; COMPLEX_POW_EQ_0] THEN
      CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `w:complex` THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
      MATCH_MP_TAC ZERO_ORDER_NONZERO THEN
      ASM_REWRITE_TAC[COMPLEX_POW_EQ_0];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `nsum {z | vsum(0..n) (\i. c i * z pow i) = Cx(&0)}
           (\z. k * zero_order (\z. vsum(0..n) (\i. c i * z pow i)) z)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC ZERO_ORDER_POW THEN
      EXISTS_TAC `(:complex)` THEN
      REWRITE_TAC[OPEN_UNIV; IN_UNIV; HOLOMORPHIC_ON_COMPLEX_POLYFUN;
                  COMPLEX_POLYFUN_EVENTUALLY_ZERO; IN_NUMSEG; LE_0] THEN
      ASM_MESON_TAC[LE_REFL];
      ASM_SIMP_TAC[NSUM_LMUL; ETA_AX; NSUM_ZERO_ORDER_COMPLEX_POLYFUN]];
    EXISTS_TAC `q:num->complex` THEN ASM_REWRITE_TAC[]]);;

let POLYNOMIAL_FERMAT = prove
 (`!x y z l m n k.
        3 <= k /\
        ~(x l = Cx(&0)) /\ ~(y m = Cx(&0)) /\ ~(z n = Cx(&0)) /\
        ~(l = 0 /\ m = 0 /\ n = 0) /\
        ~(?w. vsum(0..l) (\i. x i * w pow i) = Cx(&0) /\
              vsum(0..m) (\i. y i * w pow i) = Cx(&0))
        ==> ~(!w. vsum(0..l) (\i. x i * w pow i) pow k +
                  vsum(0..m) (\i. y i * w pow i) pow k =
                  vsum(0..n) (\i. z i * w pow i) pow k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(k = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`z:num->complex`; `n:num`; `k:num`] POLYNOMIAL_POW_DEGREE) THEN
  MP_TAC(SPECL [`y:num->complex`; `m:num`; `k:num`] POLYNOMIAL_POW_DEGREE) THEN
  MP_TAC(SPECL [`x:num->complex`; `l:num`; `k:num`] POLYNOMIAL_POW_DEGREE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "a"))) THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "b"))) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "c"))) THEN
  MP_TAC(SPECL
   [`a:num->complex`; `b:num->complex`; `c:num->complex`;
    `k * l:num`; `k * m:num`; `k * n:num`] MASON_STOTHERS) THEN
  REMOVE_THEN "a" (fun th -> REWRITE_TAC[GSYM th]) THEN
  REMOVE_THEN "b" (fun th -> REWRITE_TAC[GSYM th]) THEN
  REMOVE_THEN "c" (fun th -> REWRITE_TAC[GSYM th]) THEN
  ASM_REWRITE_TAC[COMPLEX_POW_EQ_0; COMPLEX_ENTIRE; MULT_EQ_0] THEN
  MP_TAC(SPECL [`n:num`; `z:num->complex`] COMPLEX_POLYFUN_ROOTBOUND) THEN
  MP_TAC(SPECL [`m:num`; `y:num->complex`] COMPLEX_POLYFUN_ROOTBOUND) THEN
  MP_TAC(SPECL [`l:num`; `x:num->complex`] COMPLEX_POLYFUN_ROOTBOUND) THEN
  REWRITE_TAC[SET_RULE
   `{z:complex | P z \/ Q z} = {z | P z} UNION {z | Q z}`] THEN
  ABBREV_TAC `sx = {w | vsum(0..l) (\i. x i * w pow i) = Cx(&0)}` THEN
  ABBREV_TAC `sy = {w | vsum(0..m) (\i. y i * w pow i) = Cx(&0)}` THEN
  ABBREV_TAC `sz = {w | vsum(0..n) (\i. z i * w pow i) = Cx(&0)}` THEN
  REPEAT(ANTS_TAC THENL
   [REWRITE_TAC[IN_NUMSEG; LE_0] THEN ASM_MESON_TAC[LE_REFL];
    STRIP_TAC]) THEN
  MP_TAC(ISPECL [`sx:complex->bool`; `sy UNION sz:complex->bool`]
    CARD_UNION_LE) THEN
  MP_TAC(ISPECL [`sy:complex->bool`; `sz:complex->bool`] CARD_UNION_LE) THEN
  ASM_REWRITE_TAC[FINITE_UNION] THEN
  SUBGOAL_THEN `3 * l <= k * l /\ 3 * m <= k * m /\ 3 * n <= k * n`
  MP_TAC THENL [ASM_REWRITE_TAC[LE_MULT_RCANCEL]; ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`CARD(sx:complex->bool) <= l`; `CARD(sy:complex->bool) <= m`;
    `CARD(sz:complex->bool) <= n`] THEN
  ARITH_TAC);;

prioritize_real();;
prioritize_num();;
