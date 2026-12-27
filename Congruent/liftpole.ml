(* ========================================================================= *)
(* The theta lift of level 32: the forms (0,b,c) against the pole at the     *)
(* cusp infinity of the function that is lifted. This is the main term of    *)
(* the Fourier coefficients of index n <= 0 of the lift; it vanishes unless  *)
(* n = -d0.                                                                  *)
(*                                                                           *)
(* Notation. d0 is squarefree with d0 = 7 (mod 8), r is an integer with      *)
(* r^2 = -d0 (mod 128) and h is an integer; e(u) = exp(2 pi i u), and        *)
(* z = x + i y is a point of the upper half-plane. W = km_weight d0 r h is   *)
(* the weight of the theta kernel of level 32 (Congruent/kmkernel.ml), and   *)
(* W0 is W on the forms (0,b,c) and 0 on all other forms, so that            *)
(* km_coeff W0 D t z (Modular/ternary_theta.ml) is the sum over the forms    *)
(* q = (0,b,c) with b^2 = D of W(q) km_schwartz t q z, the function of       *)
(* Kudla and Millson with the Gaussian parameter t. G is the quadratic       *)
(* Gauss sum of d0 (Modular/quadratic_gauss_sum.ml),                         *)
(*     G = sum_{x = 0}^{d0 - 1} (x/d0) e(x / d0),                            *)
(* and s(h) is the sign of the class of h: 1 if h = r (mod 64), -1 if        *)
(* h = -r (mod 64), and 0 otherwise.                                         *)
(*                                                                           *)
(*   KM_WEIGHT_DEGENERATE_TRANSFORM: for odd squarefree d0 and all integers  *)
(*     b and n, the finite Fourier transform of the weight on the forms      *)
(*     (0,b,c), which has the period d0 in c, is                             *)
(*         sum_{j = 0}^{d0 - 1} W(0,b,j) e(n j / d0) = (n/d0) G              *)
(*     if d0 divides b and b = r h (mod 64), and 0 otherwise.                *)
(*   KM_COEFF_POLE_FOURIER: for t > 0, y > 0 and every integer D, the        *)
(*     Fourier coefficient of index 1 in x of the sum over the forms         *)
(*     (0,b,c) is                                                            *)
(*         int_{-1/2}^{1/2} e(-x) km_coeff W0 D t (x + i y) dx =             *)
(*         s(h) G exp(-t d0^2) pi^(3/2) t^(-3/2) (y / d0)^3                  *)
(*         exp(-pi^2 (y / d0)^2 / t)                                         *)
(*     if D = d0^2, and 0 otherwise.                                         *)
(*   KM_POLE_GAUSSIAN_LIMIT: for d > 0,                                      *)
(*         pi^(3/2) t^(-3/2) d^(-3) *                                        *)
(*         int_1^oo y exp(2 pi y - pi^2 y^2 / (d^2 t) - t d^2) dy --> 1      *)
(*     as t --> +oo.                                                         *)
(*   HEEGNER_LIFT_POLE_INTEGRAL: for an integer n <= 0 and v > 0, with       *)
(*     t = pi v / (32 d0), the integral over the half strip abs(x) <= 1/2,   *)
(*     y >= 1 of e(-z) km_coeff W0 (-d0 n) t z dx dy / y^2 is s(h) G times   *)
(*     the function of KM_POLE_GAUSSIAN_LIMIT at d = d0 and this t if        *)
(*     n = -d0, and 0 otherwise.                                             *)
(*   HEEGNER_LIFT_POLE_LIMIT: hence this integral tends to s(h) G if         *)
(*     n = -d0, and to 0 otherwise, as v --> +oo.                            *)
(*                                                                           *)
(* The function that is lifted is tyz_zeta_hat (Congruent/heegnertraces.ml), *)
(* and e(-z) is its polar part at the cusp infinity: the difference is       *)
(* bounded on every half-plane Im z >= b > 0 (Congruent/zetahat32.ml). The   *)
(* half strip is the part above the height 1 of the standard fundamental     *)
(* domain of the modular group. The integral over it is evaluated exactly,   *)
(* so its limit needs no estimate of the kernel.                             *)
(*                                                                           *)
(* The proof. Poisson summation in c with the period d0 (KM_COEFF_DEGENERATE *)
(* of Modular/ternary_theta_slices.ml) and the finite transform above give   *)
(* (LPOLE_KM_COEFF_DEGENERATE)                                               *)
(*     km_coeff W0 D t z = exp(-t D) * the sum over the b with b^2 = D,      *)
(*       d0 | b and b = r h (mod 64) of                                      *)
(*       (y / d0) G sum_n (n/d0) ph(n y / d0) e(n (b / d0) x),               *)
(*     ph(u) = -pi^(3/2) t^(-3/2) u^2 exp(-pi^2 u^2 / t).                    *)
(* For b = d0 k the inner sum is a Fourier series in x with the frequencies  *)
(* n k and summable coefficients. In general (LPOLE_FOURIER_COEFFICIENT_     *)
(* DILATION), for a summable family a on the integers and integers k, m, the *)
(* Fourier coefficient of index m of sum_n a(n) e(n k x) is the sum of the   *)
(* a(n) with n k = m. For m = 1 this is a(k) if k = 1 or k = -1, and 0       *)
(* otherwise. So only b = d0 and b = -d0 contribute, that is D = d0^2; and   *)
(* d0 k = r h (mod 64) if and only if h = -k r (mod 64), because             *)
(* r^2 = -d0 (mod 64) and d0 is odd (LPOLE_SIGN_CLASSES), while              *)
(* (-1/d0) = -1 and ph is even. This is KM_COEFF_POLE_FOURIER                *)
(* (LPOLE_SLICE_FOURIER is the contribution of one b).                       *)
(*                                                                           *)
(* On the half strip the integrand is absolutely integrable                  *)
(* (KM_COEFF_INTEGRABLE_FUNDAMENTAL_DOMAIN of                                *)
(* Modular/ternary_theta_limits.ml), so the integral is the integral over y  *)
(* >= 1 of the integrals over the horizontal segments                        *)
(* (HAS_INTEGRAL_HALFSTRIP of Modular/halfstrip_integrals.ml), and e(-z) =   *)
(* e(-x) exp(2 pi y). The exponent is a completed square,                    *)
(*     2 pi y - pi^2 y^2 / (d^2 t) - t d^2 = -c (y - m)^2,                   *)
(*     c = pi^2 / (d^2 t),   m = t d^2 / pi,                                 *)
(* and the first moment of the Gaussian on the half line y >= 1 is           *)
(* m sqrt(pi / c) up to 5 / (2 c) when m >= 2 (GAUSSIAN_MOMENT_HALFLINE).    *)
(* Since pi^(3/2) t^(-3/2) d^(-3) m sqrt(pi / c) = 1, the function of        *)
(* KM_POLE_GAUSSIAN_LIMIT differs from 1 by at most                          *)
(* 5 / (2 sqrt(pi) d sqrt(t)) for t >= 2 pi / d^2                            *)
(* (LPOLE_GAUSSIAN_LIMIT_BOUND).                                             *)
(*                                                                           *)
(* Sources: J. H. Bruinier and J. Funke, Traces of CM values of modular      *)
(* functions (Journal fuer die reine und angewandte Mathematik 594, 2006),   *)
(* sections 3 to 5, for the lift, its Fourier coefficients and the           *)
(* contribution of the isotropic forms at a cusp; C. Alfes and S. Ehlen,     *)
(* Twisted traces of CM values of weak Maass forms (Journal of Number Theory *)
(* 133, 2013), for the twist by a genus character; S. Kudla and J. Millson,  *)
(* The theta correspondence and harmonic forms I (Mathematische Annalen 274, *)
(* 1986), for the function.                                                  *)
(* ========================================================================= *)

needs "Modular/theta_progression.ml";;
needs "Modular/ternary_theta_slices.ml";;
needs "Modular/ternary_theta_fourier.ml";;
needs "Modular/ternary_theta_limits.ml";;
needs "Modular/quadratic_gauss_sum.ml";;
needs "Congruent/kmcusp.ml";;
needs "Modular/halfstrip_integrals.ml";;
needs "Congruent/kmkernel.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The finite Fourier transform of the weight on the forms (0,b,c). On these *)
(* forms the weight is the Jacobi symbol (c/d0) if d0 divides b and          *)
(* b = r h (mod 64), and 0 otherwise; the transform of the Jacobi symbol is  *)
(* the twisted Gauss sum, (n/d0) G.                                          *)
(* ------------------------------------------------------------------------- *)

let LPOLE_JACOBI_TRANSFORM = prove
 (`!d n. ODD d /\ squarefree d
         ==> vsum (0..d - 1)
                  (\j. Cx(real_of_int(int_jacobi(&j,&d))) *
                       cexp(Cx(&2) * Cx pi * ii *
                            Cx(real_of_int n * &j / &d))) =
             Cx(real_of_int(int_jacobi(n,&d))) *
             vsum (0..d - 1)
                  (\x. Cx(real_of_int(jacobi(x,d))) *
                       cexp(Cx(&2) * Cx pi * ii * Cx(&x) / Cx(&d)))`,
  ASM_SMT_TAC[QUADRATIC_GAUSS_SUM_TWIST; VSUM_EQ; INT_JACOBI_NUMS;
    CX_DIV]);;

let KM_WEIGHT_DEGENERATE_TRANSFORM = prove
 (`!d0 r h b n.
        ODD d0 /\ squarefree d0
        ==> vsum (0..d0 - 1)
                 (\j. Cx(real_of_int(km_weight d0 r h (&0,b,&j))) *
                      cexp(Cx(&2) * Cx pi * ii *
                           Cx(real_of_int n * &j / &d0))) =
            if (&d0:int) divides b /\ (b == r * h) (mod &64)
            then Cx(real_of_int(int_jacobi(n,&d0))) *
                 vsum (0..d0 - 1)
                      (\x. Cx(real_of_int(jacobi(x,d0))) *
                           cexp(Cx(&2) * Cx pi * ii * Cx(&x) / Cx(&d0)))
            else Cx(&0)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[KM_WEIGHT_DEGENERATE] THEN
  COND_CASES_TAC THEN
  ASM_SIMP_TAC[LPOLE_JACOBI_TRANSFORM; int_of_num_th; COMPLEX_MUL_LZERO] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0]);;

(* ------------------------------------------------------------------------- *)
(* The restriction of the weight to the forms (0,b,c) is bounded by 1, and   *)
(* the weight has the period d0 in c on these forms.                         *)
(* ------------------------------------------------------------------------- *)

let LPOLE_WEIGHT_SLICE = prove
 (`!d0 r h.
        ODD d0 /\ squarefree d0
        ==> (!q. norm(if FST q = &0
                      then Cx(real_of_int(km_weight d0 r h q))
                      else Cx(&0)) <= &1) /\
            (!b c. km_weight d0 r h (&0,b,c + &d0) =
                   km_weight d0 r h (&0,b,c))`,
  REPEAT STRIP_TAC THENL
   [COND_CASES_TAC THEN
    REWRITE_TAC[KM_WEIGHT_BOUND; COMPLEX_NORM_CX; REAL_ABS_NUM; REAL_POS];
    ASM_SIMP_TAC[KM_WEIGHT_DEGENERATE] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC INT_JACOBI_CONG THEN CONV_TAC INTEGER_RULE]);;

(* ------------------------------------------------------------------------- *)
(* Fourier series with summable coefficients c(d), d an integer: the sum of  *)
(* the c(d) e(d x) is continuous in x (the terms are dominated by the        *)
(* summable family of the norms), and its Fourier coefficient of index n is  *)
(* c(n).                                                                     *)
(* ------------------------------------------------------------------------- *)

let LPOLE_FOURIER_SERIES_CONTINUOUS = prove
 (`!c:int->complex.
        family_summable (:int) c
        ==> (\x. family_sum (:int)
                   (\d. c d * cexp(Cx(&2) * Cx pi * ii *
                                   Cx(real_of_int d) * Cx(drop x))))
            continuous_on (:real^1)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
  X_GEN_TAC `a:real^1` THEN DISCH_TAC THEN
  REWRITE_TAC[CONTINUOUS_AT] THEN
  MATCH_MP_TAC FAMILY_SUM_DOMINATED_CONVERGENCE THEN
  EXISTS_TAC `\d:int. norm((c:int->complex) d)` THEN
  ASM_REWRITE_TAC[FAMILY_SUMMABLE_NORM; IN_UNIV] THEN CONJ_TAC THENL
   [MATCH_MP_TAC ALWAYS_EVENTUALLY THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; NORM_CEXP; RE_MUL_CX; RE_MUL_II;
                GSYM CX_MUL; IM_CX; REAL_NEG_0; REAL_MUL_RZERO; REAL_EXP_0;
                REAL_MUL_RID; REAL_LE_REFL];
    X_GEN_TAC `d:int` THEN REWRITE_TAC[GSYM CONTINUOUS_AT] THEN
    MATCH_MP_TAC CONTINUOUS_COMPLEX_MUL THEN
    REWRITE_TAC[CONTINUOUS_CONST] THEN
    MP_TAC(ISPECL [`Cx(&2) * Cx pi * ii * Cx(real_of_int d)`; `(:real^1)`]
      CONTINUOUS_ON_CEXP_CX_DROP) THEN
    SIMP_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_UNIV; IN_UNIV] THEN
    DISCH_THEN(MP_TAC o SPEC `a:real^1`) THEN
    REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC]]);;

let LPOLE_FOURIER_COEFFICIENT = prove
 (`!c:int->complex n.
        family_summable (:int) c
        ==> ((\x. family_sum (:int)
                    (\d. c d * cexp(Cx(&2) * Cx pi * ii *
                                    Cx(real_of_int d) * Cx(drop x))) *
                  cexp(--(Cx(&2) * Cx pi * ii *
                          Cx(real_of_int n) * Cx(drop x))))
             has_integral c n) (interval[vec 0,vec 1])`,
  ASM_SMT_TAC[FOURIER_COEFFICIENT_FAMILY_SUM; HAS_INTEGRAL_INTEGRAL;
    INTEGRABLE_CONTINUOUS; CONTINUOUS_ON_COMPLEX_MUL;
    CONTINUOUS_ON_CEXP_2PI_II_INT; CONTINUOUS_ON_SUBSET;
    LPOLE_FOURIER_SERIES_CONTINUOUS; SUBSET_UNIV]);;

(* ------------------------------------------------------------------------- *)
(* Dilation of the frequencies. For a summable family a and an integer k the *)
(* sum of the a(n) e(n k x) is the Fourier series with the coefficients      *)
(* c(m) = the sum of the a(n) with n k = m (the terms are grouped by the     *)
(* value of n k); so its Fourier coefficient of index m is that sum. There   *)
(* is no condition on k: for k = 0 the function is constant.                 *)
(* ------------------------------------------------------------------------- *)

let LPOLE_FOURIER_COEFFICIENT_DILATION = prove
 (`!a:int->complex k m.
        family_summable (:int) a
        ==> ((\x. family_sum (:int)
                    (\n. a n * cexp(Cx(&2) * Cx pi * ii *
                                    Cx(real_of_int(n * k)) * Cx(drop x))) *
                  cexp(--(Cx(&2) * Cx pi * ii *
                          Cx(real_of_int m) * Cx(drop x))))
             has_integral family_sum {n | n * k = m} a)
            (interval[vec 0,vec 1])`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `c = \i:int. family_sum {n:int | n * k = i} (a:int->complex)` THEN
  SUBGOAL_THEN `family_summable (:int) (c:int->complex)` ASSUME_TAC THENL
   [MATCH_MP_TAC FAMILY_SUMS_SUMMABLE THEN
    EXISTS_TAC `family_sum (:int) (a:int->complex)` THEN
    MP_TAC(ISPECL [`\n:int. n * k`; `(:int)`; `(:int)`; `a:int->complex`]
      FAMILY_SUMS_PARTITION) THEN
    ASM_REWRITE_TAC[IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. family_sum (:int)
          (\n. a n * cexp(Cx(&2) * Cx pi * ii *
                          Cx(real_of_int(n * k)) * Cx(drop x))) =
        family_sum (:int)
          (\d. c d * cexp(Cx(&2) * Cx pi * ii *
                          Cx(real_of_int d) * Cx(drop x)))`
   (fun th -> REWRITE_TAC[th])
  THENL
   [X_GEN_TAC `x:real^1` THEN
    MP_TAC(ISPECL
     [`\n:int. n * k`; `(:int)`; `(:int)`;
      `\n. (a:int->complex) n *
           cexp(Cx(&2) * Cx pi * ii *
                Cx(real_of_int(n * k)) * Cx(drop x))`]
     FAMILY_SUM_PARTITION) THEN
    REWRITE_TAC[IN_UNIV] THEN ANTS_TAC THENL
     [ONCE_REWRITE_TAC[GSYM FAMILY_SUMMABLE_NORM] THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; NORM_CEXP; RE_MUL_CX; RE_MUL_II;
                  GSYM CX_MUL; IM_CX; REAL_NEG_0; REAL_MUL_RZERO;
                  REAL_EXP_0; REAL_MUL_RID] THEN
      ASM_REWRITE_TAC[FAMILY_SUMMABLE_NORM];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_SMT_TAC[FAMILY_SUM_EQ; FAMILY_SUM_COMPLEX_RMUL;
      FAMILY_SUMMABLE_SUBSET];
    ALL_TAC] THEN
  ASM_SMT_TAC[LPOLE_FOURIER_COEFFICIENT]);;

(* ------------------------------------------------------------------------- *)
(* The coefficient of index 1, on the interval [-1/2,1/2]: the only          *)
(* solutions of n k = 1 are n = k = 1 and n = k = -1.                        *)
(* ------------------------------------------------------------------------- *)

let LPOLE_CEXP_PERIODIC = prove
 (`!j x. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int j) *
              Cx(drop(x + vec 1))) =
         cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int j) * Cx(drop x))`,
  ASM_SMT_TAC[CEXP_2PI_II_INT_PERIODIC; int_neg_th; CX_NEG; COMPLEX_MUL_LNEG;
    COMPLEX_MUL_RNEG]);;

let LPOLE_FOURIER_COEFFICIENT_ONE = prove
 (`!a:int->complex k.
        family_summable (:int) a
        ==> ((\x. cexp(--(Cx(&2) * Cx pi * ii * Cx(drop x))) *
                  family_sum (:int)
                    (\n. a n * cexp(Cx(&2) * Cx pi * ii *
                                    Cx(real_of_int(n * k)) * Cx(drop x))))
             has_integral
             (if k = &1 then a(&1) else if k = -- &1 then a(-- &1)
              else Cx(&0)))
            (interval[lift(--(&1 / &2)),lift(&1 / &2)])`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`k:int`; `&1:int`] o
    MATCH_MP LPOLE_FOURIER_COEFFICIENT_DILATION) THEN
  DISCH_THEN(MP_TAC o SPEC `lift(--(&1 / &2))` o MATCH_MP
   (REWRITE_RULE[IMP_CONJ_ALT] HAS_INTEGRAL_PERIODIC_INTERVAL)) THEN
  REWRITE_TAC[VECTOR_SUB_RZERO; LPOLE_CEXP_PERIODIC;
              CEXP_2PI_II_INT_PERIODIC] THEN
  REWRITE_TAC[GSYM LIFT_NUM; GSYM LIFT_ADD; int_of_num_th;
              COMPLEX_MUL_LID] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
   [ABS_TAC THEN MATCH_ACCEPT_TAC COMPLEX_MUL_SYM; ALL_TAC] THEN
  REWRITE_TAC[INT_MUL_EQ_1] THEN
  ASM_SMT_TAC[SING_GSPEC; FAMILY_SUM_SING; EMPTY_GSPEC; FAMILY_SUM_TRIVIAL;
    COMPLEX_VEC_0]);;

(* ------------------------------------------------------------------------- *)
(* Arithmetic. A number d = 7 (mod 8) is odd, prime to 64, and (-1/d) = -1.  *)
(* If moreover r^2 = -d (mod 128), then d = r h (mod 64) if and only if      *)
(* h = -r (mod 64), and -d = r h (mod 64) if and only if h = r (mod 64);     *)
(* the two classes of h are different, since 64 does not divide 2 d.         *)
(* ------------------------------------------------------------------------- *)

let LPOLE_7_MOD_8 = prove
 (`!d. (d == 7) (mod 8)
       ==> ~(d = 0) /\ ODD d /\ coprime(&d:int,&64) /\
           int_jacobi(-- &1,&d) = -- &1`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `ODD d /\ ~((d == 1) (mod 4))` STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [CONG]) THEN
    CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
    SUBGOAL_THEN `d = 8 * d DIV 8 + 7` SUBST1_TAC THENL
     [MP_TAC(SPECL [`d:num`; `8`] DIVISION) THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[ODD_ADD; ODD_MULT; CONG] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[ARITH_RULE `8 * q + 7 = (2 * q + 1) * 4 + 3`;
                MOD_MULT_ADD] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ASM_REWRITE_TAC[GSYM num_coprime; ARITH_RULE `64 = 2 EXP 6`;
                    COPRIME_REXP; COPRIME_2];
    ASM_SMT_TAC[INT_JACOBI_MINUS1; INT_ABS_NUM; num_divides; num_congruent;
      DIVIDES_2; NOT_EVEN]]);;

let LPOLE_SIGN_CLASSES = prove
 (`!d (r:int) (h:int).
        (d == 7) (mod 8) /\ (r pow 2 == -- &d) (mod &128)
        ==> ((&d == r * h) (mod &64) <=> (h == --r) (mod &64)) /\
            ((-- &d == r * h) (mod &64) <=> (h == r) (mod &64)) /\
            ~((h == r) (mod &64) /\ (h == --r) (mod &64))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LPOLE_7_MOD_8) THEN STRIP_TAC THEN
  MP_TAC(SPECL [`&d:int`; `r:int`; `h:int`; `&64:int`] (INTEGER_RULE
   `!e r h m:int.
        (r pow 2 == --e) (mod (&2 * m)) /\ coprime(e,m)
        ==> ((e == r * h) (mod m) ==> (h == --r) (mod m)) /\
            ((h == --r) (mod m) ==> (e == r * h) (mod m)) /\
            ((--e == r * h) (mod m) ==> (h == r) (mod m)) /\
            ((h == r) (mod m) ==> (--e == r * h) (mod m)) /\
            ((h == r) (mod m) /\ (h == --r) (mod m) ==> m divides &2)`)) THEN
  ASM_SMT_TAC[num_divides; DIVIDES_LE]);;

(* ------------------------------------------------------------------------- *)
(* The sum over the forms (0,b,c) in closed form: Poisson summation in c     *)
(* with the period d0, and the finite transform of the weight.               *)
(* ------------------------------------------------------------------------- *)

let LPOLE_KM_COEFF_DEGENERATE = prove
 (`!d0 r h D t z.
        ODD d0 /\ squarefree d0 /\ &0 < t /\ &0 < Im z
        ==> km_coeff (\q. if FST q = &0
                          then Cx(real_of_int(km_weight d0 r h q))
                          else Cx(&0)) D t z =
            Cx(exp(--(t * real_of_int D))) *
            vsum {b:int | b pow 2 = D}
              (\b. Cx(Im z / &d0) *
                   family_sum (:int)
                    (\n. (if (&d0:int) divides b /\ (b == r * h) (mod &64)
                          then Cx(real_of_int(int_jacobi(n,&d0))) *
                               vsum (0..d0 - 1)
                                 (\x. Cx(real_of_int(jacobi(x,d0))) *
                                      cexp(Cx(&2) * Cx pi * ii * Cx(&x) /
                                           Cx(&d0)))
                          else Cx(&0)) *
                         Cx(--(pi * sqrt pi / (t * sqrt t)) *
                            (real_of_int n * Im z / &d0) pow 2 *
                            exp(--(pi pow 2 *
                                   (real_of_int n * Im z / &d0) pow 2 / t))) *
                         cexp(Cx(&2) * Cx pi * ii *
                              Cx(real_of_int n * real_of_int b * Re z /
                                 &d0))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(d0 = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ODD]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL LPOLE_WEIGHT_SLICE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`d0:num`;
    `\q:int#int#int. if FST q = &0
                     then Cx(real_of_int(km_weight d0 r h q))
                     else Cx(&0)`;
    `D:int`; `t:real`; `z:complex`] KM_COEFF_DEGENERATE) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[KM_WEIGHT_DEGENERATE_TRANSFORM]);;

(* ------------------------------------------------------------------------- *)
(* The coefficients (n/d0) G ph(n y / d0) of the inner sums are summable     *)
(* over the integers n.                                                      *)
(* ------------------------------------------------------------------------- *)

let LPOLE_COEFFICIENTS_SUMMABLE = prove
 (`!d t y.
        ODD d /\ squarefree d /\ &0 < t /\ &0 < y
        ==> family_summable (:int)
              (\n. (Cx(real_of_int(int_jacobi(n,&d))) *
                    vsum (0..d - 1)
                         (\x. Cx(real_of_int(jacobi(x,d))) *
                              cexp(Cx(&2) * Cx pi * ii * Cx(&x) / Cx(&d)))) *
                   Cx(--(pi * sqrt pi / (t * sqrt t)) *
                      (real_of_int n * y / &d) pow 2 *
                      exp(--(pi pow 2 * (real_of_int n * y / &d) pow 2 /
                             t))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(d = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ODD]; ALL_TAC] THEN
  MP_TAC(SPECL
   [`d:num`; `t:real`; `&0`; `y:real`;
    `\c:int. Cx(real_of_int(int_jacobi(c,&d)))`; `2`]
   POISSON_PROGRESSION_SUMMABLE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [GEN_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC INT_JACOBI_CONG THEN CONV_TAC INTEGER_RULE;
    DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
  ASM_SIMP_TAC[LPOLE_JACOBI_TRANSFORM; REAL_ARITH `n * &0 / d = &0`;
    COMPLEX_MUL_RZERO; CEXP_0; COMPLEX_MUL_RID] THEN
  DISCH_THEN(MP_TAC o SPEC `Cx(--(pi * sqrt pi / (t * sqrt t)))` o
    MATCH_MP FAMILY_SUMMABLE_COMPLEX_LMUL) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN ABS_TAC THEN
  REWRITE_TAC[CX_MUL] THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The Fourier coefficient of index 1 in x of the inner sum that belongs to  *)
(* one b. It vanishes unless b = d0 or b = -d0 (and b = r h (mod 64)); for   *)
(* b = d0 it is (1/d0) G ph(y / d0), for b = -d0 it is (-1/d0) G ph(y / d0)  *)
(* with (-1/d0) = -1.                                                        *)
(* ------------------------------------------------------------------------- *)

let LPOLE_SLICE_FOURIER = prove
 (`!d0 (r:int) (h:int) t y (b:int).
        squarefree d0 /\ (d0 == 7) (mod 8) /\ &0 < t /\ &0 < y
        ==> ((\x. cexp(--(Cx(&2) * Cx pi * ii * Cx(drop x))) *
                  family_sum (:int)
                   (\n. (if (&d0:int) divides b /\ (b == r * h) (mod &64)
                         then Cx(real_of_int(int_jacobi(n,&d0))) *
                              vsum (0..d0 - 1)
                                (\x. Cx(real_of_int(jacobi(x,d0))) *
                                     cexp(Cx(&2) * Cx pi * ii * Cx(&x) /
                                          Cx(&d0)))
                         else Cx(&0)) *
                        Cx(--(pi * sqrt pi / (t * sqrt t)) *
                           (real_of_int n * y / &d0) pow 2 *
                           exp(--(pi pow 2 *
                                  (real_of_int n * y / &d0) pow 2 / t))) *
                        cexp(Cx(&2) * Cx pi * ii *
                             Cx(real_of_int n * real_of_int b * drop x /
                                &d0))))
             has_integral
             (if (b == r * h) (mod &64)
              then (if b = &d0 then --Cx(&1)
                    else if b = -- &d0 then Cx(&1) else Cx(&0)) *
                   vsum (0..d0 - 1)
                     (\x. Cx(real_of_int(jacobi(x,d0))) *
                          cexp(Cx(&2) * Cx pi * ii * Cx(&x) / Cx(&d0))) *
                   Cx(pi * sqrt pi / (t * sqrt t) * (y / &d0) pow 2 *
                      exp(--(pi pow 2 * (y / &d0) pow 2 / t)))
              else Cx(&0)))
            (interval[lift(--(&1 / &2)),lift(&1 / &2)])`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LPOLE_7_MOD_8) THEN
  ASM_CASES_TAC `(b:int == r * h) (mod &64)` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    REWRITE_TAC[COMPLEX_MUL_LZERO; GSYM COMPLEX_VEC_0; FAMILY_SUM_0] THEN
    REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_RZERO] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; HAS_INTEGRAL_0]] THEN
  ASM_CASES_TAC `(&d0:int) divides b` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    SUBGOAL_THEN `~(b:int = &d0) /\ ~(b:int = -- &d0)`
     (fun th -> REWRITE_TAC[th])
    THENL
     [ASM_SMT_TAC[INT_DIVIDES_REFL; INT_DIVIDES_RNEG];
      ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; GSYM COMPLEX_VEC_0; FAMILY_SUM_0] THEN
    REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_RZERO] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; HAS_INTEGRAL_0]] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `k:int` SUBST_ALL_TAC o
    GEN_REWRITE_RULE I [int_divides]) THEN
  ABBREV_TAC
   `G = vsum (0..d0 - 1)
          (\x. Cx(real_of_int(jacobi(x,d0))) *
               cexp(Cx(&2) * Cx pi * ii * Cx(&x) / Cx(&d0)))` THEN
  SUBGOAL_THEN
   `!n x. Cx(real_of_int n * real_of_int(&d0 * k) * drop x / &d0) =
          Cx(real_of_int(n * k)) * Cx(drop x)`
   (fun th -> REWRITE_TAC[th])
  THENL
   [REWRITE_TAC[GSYM CX_MUL; int_mul_th; int_of_num_th] THEN
    REPEAT GEN_TAC THEN AP_TERM_TAC THEN
    UNDISCH_TAC `~(d0 = 0)` THEN REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(&d0 * k:int = &d0 <=> k = &1) /\ (&d0 * k:int = -- &d0 <=> k = -- &1)`
   (fun th -> REWRITE_TAC[th])
  THENL
   [UNDISCH_TAC `~(d0 = 0)` THEN REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\n:int. (Cx(real_of_int(int_jacobi(n,&d0))) * G) *
             Cx(--(pi * sqrt pi / (t * sqrt t)) *
                (real_of_int n * y / &d0) pow 2 *
                exp(--(pi pow 2 * (real_of_int n * y / &d0) pow 2 / t)))`;
    `k:int`] LPOLE_FOURIER_COEFFICIENT_ONE) THEN
  ANTS_TAC THENL
   [EXPAND_TAC "G" THEN ASM_SIMP_TAC[LPOLE_COEFFICIENTS_SUMMABLE];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_CASES_TAC `k:int = &1` THEN ASM_REWRITE_TAC[] THENL
   [ASM_REWRITE_TAC[INT_JACOBI_1; INT_OF_NUM_EQ; int_of_num_th; REAL_MUL_LID;
      CX_MUL; CX_NEG] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_CASES_TAC `k:int = -- &1` THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; int_neg_th; int_of_num_th;
    REAL_ARITH `(-- &1 * x) pow 2 = x pow 2`; CX_MUL; CX_NEG] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The Fourier coefficient of index 1 of the sum over the forms (0,b,c).     *)
(* ------------------------------------------------------------------------- *)

let KM_COEFF_POLE_FOURIER = prove
 (`!d0 r h D t y.
        squarefree d0 /\ (d0 == 7) (mod 8) /\
        (r pow 2 == -- &d0) (mod &128) /\ &0 < t /\ &0 < y
        ==> ((\x. cexp(--(Cx(&2) * Cx pi * ii * Cx(drop x))) *
                  km_coeff (\q. if FST q = &0
                                then Cx(real_of_int(km_weight d0 r h q))
                                else Cx(&0))
                           D t (Cx(drop x) + ii * Cx y))
             has_integral
             (if D = &d0 pow 2
              then (if (h == r) (mod &64) then Cx(&1)
                    else if (h == --r) (mod &64) then --Cx(&1)
                    else Cx(&0)) *
                   vsum (0..d0 - 1)
                        (\x. Cx(real_of_int(jacobi(x,d0))) *
                             cexp(Cx(&2) * Cx pi * ii * Cx(&x) / Cx(&d0))) *
                   Cx(exp(--(t * &d0 pow 2)) * pi * sqrt pi / (t * sqrt t) *
                      (y / &d0) pow 3 *
                      exp(--(pi pow 2 * (y / &d0) pow 2 / t)))
              else Cx(&0)))
            (interval[lift(--(&1 / &2)),lift(&1 / &2)])`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LPOLE_7_MOD_8) THEN
  MP_TAC(SPECL [`d0:num`; `r:int`; `h:int`] LPOLE_SIGN_CLASSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LPOLE_KM_COEFF_DEGENERATE; IM_ADD; IM_CX; IM_MUL_II; RE_CX;
               RE_ADD; RE_MUL_II; REAL_ADD_LID; REAL_NEG_0;
               REAL_ADD_RID] THEN
  ABBREV_TAC
   `G = vsum (0..d0 - 1)
          (\x. Cx(real_of_int(jacobi(x,d0))) *
               cexp(Cx(&2) * Cx pi * ii * Cx(&x) / Cx(&d0)))` THEN
  MATCH_MP_TAC(MESON[]
   `!l'. ((f:real^1->complex) has_integral l') s /\ l' = l
         ==> (f has_integral l) s`) THEN
  EXISTS_TAC
   `Cx(exp(--(t * real_of_int D))) *
    vsum {b:int | b pow 2 = D}
      (\b. Cx(y / &d0) *
           (if (b == r * h) (mod &64)
            then (if b = &d0 then --Cx(&1)
                  else if b = -- &d0 then Cx(&1) else Cx(&0)) *
                 G *
                 Cx(pi * sqrt pi / (t * sqrt t) * (y / &d0) pow 2 *
                    exp(--(pi pow 2 * (y / &d0) pow 2 / t)))
            else Cx(&0)))` THEN
  CONJ_TAC THENL
   [GEN_REWRITE_TAC (RATOR_CONV o LAND_CONV o ABS_CONV)
     [COMPLEX_RING `a * b * c:complex = b * a * c`] THEN
    MATCH_MP_TAC HAS_INTEGRAL_COMPLEX_LMUL THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; TSL_FINITE_INT_SQUARE] THEN
    MATCH_MP_TAC HAS_INTEGRAL_VSUM THEN
    REWRITE_TAC[TSL_FINITE_INT_SQUARE] THEN
    X_GEN_TAC `b:int` THEN DISCH_TAC THEN
    GEN_REWRITE_TAC (RATOR_CONV o LAND_CONV o ABS_CONV)
     [COMPLEX_RING `a * b * c:complex = b * a * c`] THEN
    MATCH_MP_TAC HAS_INTEGRAL_COMPLEX_LMUL THEN
    EXPAND_TAC "G" THEN ASM_SIMP_TAC[LPOLE_SLICE_FOURIER];
    ALL_TAC] THEN
  ASM_CASES_TAC `D:int = &d0 pow 2` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `{b:int | b pow 2 = &d0 pow 2} = {&d0, -- &d0}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
      GEN_TAC THEN CONV_TAC INT_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(&d0:int = -- &d0) /\ ~(-- &d0:int = &d0)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    SIMP_TAC[VSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
             NOT_IN_EMPTY] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[int_pow_th; int_of_num_th; COMPLEX_VEC_0] THEN
    ASM_CASES_TAC `(h:int == r) (mod &64)` THEN
    ASM_CASES_TAC `(h:int == --r) (mod &64)` THEN
    ASM_REWRITE_TAC[] THEN
    TRY(UNDISCH_TAC
         `~((h:int == r) (mod &64) /\ (h == --r) (mod &64))` THEN
        ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    REWRITE_TAC[CX_MUL; CX_POW] THEN CONV_TAC COMPLEX_RING;
    REWRITE_TAC[COMPLEX_ENTIRE] THEN DISJ2_TAC THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `b:int` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(b:int = &d0) /\ ~(b:int = -- &d0)`
     (fun th -> REWRITE_TAC[th])
    THENL
     [UNDISCH_TAC `~(D:int = &d0 pow 2)` THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN CONV_TAC INT_RING;
      REWRITE_TAC[COMPLEX_MUL_LZERO; COND_ID; COMPLEX_MUL_RZERO;
                  COMPLEX_VEC_0]]]);;

(* ------------------------------------------------------------------------- *)
(* The first moment of a Gaussian on a half line: y exp(-c (y - m)^2) is     *)
(* integrable on every half line a <= y, and for m >= 2 its integral over    *)
(* 1 <= y differs from m sqrt(pi / c) by at most 5 / (2 c).                  *)
(* ------------------------------------------------------------------------- *)

let LPOLE_GAUSSIAN_MOMENT_INTEGRABLE = prove
 (`!c m a. &0 < c /\ &0 <= m
           ==> (\y. y * exp(--(c * (y - m) pow 2))) real_integrable_on
               {y | a <= y}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_ON_SUBINTERVAL_GEN THEN
  EXISTS_TAC `{y | min a m - &1 <= y}` THEN REPEAT CONJ_TAC THENL
   [MP_TAC(SPECL [`c:real`; `m:real`; `min a m - &1`]
      GAUSSIAN_MOMENT_HALFLINE) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REAL_ARITH_TAC;
    REWRITE_TAC[is_realinterval; IN_ELIM_THM] THEN REAL_ARITH_TAC]);;

let LPOLE_GAUSSIAN_MOMENT_BOUND = prove
 (`!c m. &0 < c /\ &2 <= m
         ==> abs(real_integral {y | &1 <= y}
                   (\y. y * exp(--(c * (y - m) pow 2))) -
                 m * sqrt(pi / c)) <= &5 / (&2 * c)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`c:real`; `m:real`; `&1`] GAUSSIAN_MOMENT_HALFLINE) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_EXP_0; REAL_EXP_MONO_LE; REAL_LE_MUL; REAL_LE_POW_2];
    ASM_SMT_TAC[REAL_LE_INV; REAL_LE_DIV; REAL_LE_MUL];
    SUBGOAL_THEN `m / (c * (m - &1)) <= &2 / c` MP_TAC THENL
     [SUBGOAL_THEN `&0 < c * (m - &1)` ASSUME_TAC THENL
       [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
      SUBGOAL_THEN `&2 / c * c * (m - &1) = &2 * (m - &1)` SUBST1_TAC THENL
       [UNDISCH_TAC `&0 < c` THEN CONV_TAC REAL_FIELD;
        ASM_REAL_ARITH_TAC];
      SUBGOAL_THEN `inv(&2 * c) = &1 / (&2 * c) /\ &2 / c = &4 / (&2 * c) /\
                    &5 / (&2 * c) = &1 / (&2 * c) + &4 / (&2 * c)`
       (fun th -> REWRITE_TAC[th]) THENL
       [UNDISCH_TAC `&0 < c` THEN CONV_TAC REAL_FIELD;
        REAL_ARITH_TAC]]]);;

(* ------------------------------------------------------------------------- *)
(* The Gaussian integral of the main term. With c = pi^2 / (d^2 t) and       *)
(* m = t d^2 / pi the exponent is -c (y - m)^2, sqrt(pi / c) is              *)
(* d sqrt(t) / sqrt(pi), and the factor before the integral is the inverse   *)
(* of m sqrt(pi / c).                                                        *)
(* ------------------------------------------------------------------------- *)

let LPOLE_EXPONENT_SQUARE = prove
 (`!d t y. &0 < d /\ &0 < t
           ==> &2 * pi * y - pi pow 2 * y pow 2 / (d pow 2 * t) - t * d pow 2 =
               --(pi pow 2 / (d pow 2 * t) * (y - t * d pow 2 / pi) pow 2)`,
  REPEAT GEN_TAC THEN MP_TAC PI_POS THEN CONV_TAC REAL_FIELD);;

let LPOLE_POLE_INTEGRABLE = prove
 (`!d t. &0 < d /\ &0 < t
         ==> (\y. y * exp(&2 * pi * y -
                          pi pow 2 * y pow 2 / (d pow 2 * t) -
                          t * d pow 2)) real_integrable_on {y | &1 <= y}`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[LPOLE_EXPONENT_SQUARE] THEN
  MATCH_MP_TAC LPOLE_GAUSSIAN_MOMENT_INTEGRABLE THEN ASM_SMT_TAC[REAL_LT_DIV;
    PI_POS; REAL_LT_MUL]);;

let LPOLE_GAUSSIAN_LIMIT_BOUND = prove
 (`!d t. &0 < d /\ &2 * pi / d pow 2 <= t
         ==> abs(pi * sqrt pi / (t * sqrt t * d pow 3) *
                 real_integral {y | &1 <= y}
                   (\y. y * exp(&2 * pi * y -
                                pi pow 2 * y pow 2 / (d pow 2 * t) -
                                t * d pow 2)) - &1)
             <= &5 / (&2 * sqrt pi * d) / sqrt t`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < t` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
     `a <= t ==> &0 < a ==> &0 < t`)) THEN
    MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_OF_NUM_LT; ARITH] THEN
    MATCH_MP_TAC REAL_LT_DIV THEN ASM_SIMP_TAC[REAL_POW_LT; PI_POS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LPOLE_EXPONENT_SQUARE] THEN
  MP_TAC(SPECL [`pi pow 2 / (d pow 2 * t)`; `t * d pow 2 / pi`]
    LPOLE_GAUSSIAN_MOMENT_BOUND) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_DIV; REAL_POW_LT; PI_POS; REAL_LT_MUL];
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `(&2 * pi / d pow 2) * d pow 2 / pi` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_EQ_IMP_LE THEN MP_TAC PI_POS THEN
        UNDISCH_TAC `&0 < d` THEN CONV_TAC REAL_FIELD;
        ASM_SMT_TAC[REAL_LE_RMUL; REAL_LE_DIV; REAL_POW_LE; PI_POS]]];
    ALL_TAC] THEN
  ABBREV_TAC
   `J = real_integral {y | &1 <= y}
          (\y. y * exp(--(pi pow 2 / (d pow 2 * t) *
                          (y - t * d pow 2 / pi) pow 2)))` THEN
  SUBGOAL_THEN
   `sqrt(pi / (pi pow 2 / (d pow 2 * t))) = d * sqrt t / sqrt pi`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SQRT_UNIQUE THEN CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_DIV; SQRT_POS_LE;
       PI_POS];
      ASM_SIMP_TAC[REAL_POW_MUL; REAL_POW_DIV; SQRT_POW_2; REAL_LT_IMP_LE;
        PI_POS] THEN
      MP_TAC PI_POS THEN
      MAP_EVERY UNDISCH_TAC [`&0 < t`; `&0 < d`] THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < sqrt t /\ sqrt t pow 2 = t /\ &0 < sqrt pi /\ sqrt pi pow 2 = pi`
  MP_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_LT_IMP_LE; PI_POS];
    ALL_TAC] THEN
  SPEC_TAC(`sqrt t`,`s:real`) THEN SPEC_TAC(`sqrt pi`,`p:real`) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_THEN `s pow 2 = t` (SUBST_ALL_TAC o SYM) THEN
  UNDISCH_THEN `p pow 2 = pi` (SUBST_ALL_TAC o SYM) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `p pow 2 * p / (s pow 2 * s * d pow 3) * J - &1 =
    (p pow 3 / (s pow 3 * d pow 3)) *
    (J - (s pow 2 * d pow 2 / p pow 2) * d * s / p)`
  SUBST1_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`&0 < p`; `&0 < s`; `&0 < d`] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < p pow 3 / (s pow 3 * d pow 3)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_SIMP_TAC[REAL_POW_LT; REAL_LT_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&5 / (&2 * p * d) / s =
    p pow 3 / (s pow 3 * d pow 3) *
    &5 / (&2 * (p pow 2) pow 2 / (d pow 2 * s pow 2))`
  SUBST1_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`&0 < p`; `&0 < s`; `&0 < d`] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ABS_MUL; REAL_ARITH `&0 < x ==> abs x = x`] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]);;

let KM_POLE_GAUSSIAN_LIMIT = prove
 (`!d. &0 < d
       ==> ((\t. pi * sqrt pi / (t * sqrt t * d pow 3) *
                 real_integral {y | &1 <= y}
                   (\y. y * exp(&2 * pi * y -
                                pi pow 2 * y pow 2 / (d pow 2 * t) -
                                t * d pow 2)))
            ---> &1) at_posinfinity`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REALLIM_AT_POSINFINITY] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  ABBREV_TAC `K = &5 / (&2 * sqrt pi * d)` THEN
  EXISTS_TAC `max (&2 * pi / d pow 2) ((K / e) pow 2 + &1)` THEN
  X_GEN_TAC `t:real` THEN REWRITE_TAC[real_ge; REAL_MAX_LE] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL LPOLE_GAUSSIAN_LIMIT_BOUND) THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `b < e ==> a <= b ==> a < e`) THEN
  ASM_SMT_TAC[REAL_LT_RSQRT; REAL_LT_LDIV_EQ; REAL_LT_MUL;
    PI_POS]);;

(* ------------------------------------------------------------------------- *)
(* A real integral as the integral of a complex function on the real line;   *)
(* if f = a g on s, the integral of f over s is a times the integral of g.   *)
(* ------------------------------------------------------------------------- *)

let LPOLE_HAS_INTEGRAL_CX = prove
 (`!f s l. (f has_real_integral l) s
           ==> ((\x. Cx(f(drop x))) has_integral Cx l) (IMAGE lift s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[has_real_integral] THEN
  DISCH_THEN(MP_TAC o ISPEC `Cx o drop` o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] HAS_INTEGRAL_LINEAR)) THEN
  REWRITE_TAC[o_DEF; LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[linear; DROP_ADD; DROP_CMUL; CX_ADD; COMPLEX_CMUL; CX_MUL]);;

let LPOLE_HAS_INTEGRAL_UNIQUE_LMUL = prove
 (`!(f:real^N->complex) g k l s.
        (g has_integral l) s /\ (f has_integral k) s
        ==> !a. (!x. x IN s ==> f x = a * g x) ==> k = a * l`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`f:real^N->complex`; `s:real^N->bool`]
    HAS_INTEGRAL_UNIQUE) THEN
  ASM_SMT_TAC[HAS_INTEGRAL_EQ; HAS_INTEGRAL_COMPLEX_LMUL]);;

(* ------------------------------------------------------------------------- *)
(* The half strip abs(x) <= 1/2, y >= 1. The integrand                       *)
(* e(-z) km_coeff W0 D t z / y^2 is absolutely integrable on it: the strip   *)
(* is a closed part of the standard fundamental domain, and                  *)
(* abs(e(-z)) = exp(2 pi y).                                                 *)
(* ------------------------------------------------------------------------- *)

let LPOLE_STRIP_INTEGRABLE = prove
 (`!d0 r h D t.
        ODD d0 /\ squarefree d0 /\ &0 < t
        ==> (\z. (cexp(--(Cx(&2) * Cx pi * ii * z)) *
                  km_coeff (\q. if FST q = &0
                                then Cx(real_of_int(km_weight d0 r h q))
                                else Cx(&0))
                           D t z) /
                 Cx(Im z pow 2)) absolutely_integrable_on
            {z | abs(Re z) <= &1 / &2 /\ &1 <= Im z}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(d0 = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ODD]; ALL_TAC] THEN
  MATCH_MP_TAC KM_COEFF_INTEGRABLE_FUNDAMENTAL_DOMAIN THEN
  MAP_EVERY EXISTS_TAC [`&2 * pi`; `&1`; `d0:num`] THEN
  ASM_SIMP_TAC[LPOLE_WEIGHT_SLICE] THEN
  REPEAT CONJ_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM o_DEF] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
    REWRITE_TAC[CONTINUOUS_ON_CEXP] THEN
    MATCH_MP_TAC CONTINUOUS_ON_NEG THEN
    ASM_SIMP_TAC[CONTINUOUS_ON_COMPLEX_LMUL; CONTINUOUS_ON_ID];
    ASM_SMT_TAC[NORM_CEXP; RE_NEG; RE_MUL_CX; RE_MUL_II];
    MATCH_MP_TAC LEBESGUE_MEASURABLE_CLOSED THEN
    SUBGOAL_THEN
     `{z | abs(Re z) <= &1 / &2 /\ &1 <= Im z} =
      {z | Re z <= &1 / &2} INTER {z | Re z >= --(&1 / &2)} INTER
      {z | Im z >= &1}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN REAL_ARITH_TAC;
      SIMP_TAC[CLOSED_INTER; CLOSED_HALFSPACE_RE_LE; CLOSED_HALFSPACE_RE_GE;
               CLOSED_HALFSPACE_IM_GE]];
    MP_TAC(SPEC `&1` MODULAR_FUNDAMENTAL_DOMAIN_ABOVE) THEN
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The integral over a horizontal segment: e(-z) = e(-x) exp(2 pi y), and    *)
(* the three exponentials combine to the exponential of                      *)
(* 2 pi y - pi^2 y^2 / (d0^2 t) - t d0^2.                                    *)
(* ------------------------------------------------------------------------- *)

let LPOLE_ROW_INTEGRAL = prove
 (`!d0 r h D t y.
        squarefree d0 /\ (d0 == 7) (mod 8) /\
        (r pow 2 == -- &d0) (mod &128) /\ &0 < t /\ &0 < y
        ==> integral (interval[lift(--(&1 / &2)),lift(&1 / &2)])
              (\x. (cexp(--(Cx(&2) * Cx pi * ii *
                            (Cx(drop x) + ii * Cx y))) *
                    km_coeff (\q. if FST q = &0
                                  then Cx(real_of_int(km_weight d0 r h q))
                                  else Cx(&0))
                             D t (Cx(drop x) + ii * Cx y)) /
                   Cx(Im(Cx(drop x) + ii * Cx y) pow 2)) =
            if D = &d0 pow 2
            then ((if (h == r) (mod &64) then Cx(&1)
                   else if (h == --r) (mod &64) then --Cx(&1)
                   else Cx(&0)) *
                  vsum (0..d0 - 1)
                       (\x. Cx(real_of_int(jacobi(x,d0))) *
                            cexp(Cx(&2) * Cx pi * ii * Cx(&x) / Cx(&d0)))) *
                 Cx((pi * sqrt pi / (t * sqrt t * &d0 pow 3)) *
                    y * exp(&2 * pi * y -
                            pi pow 2 * y pow 2 / (&d0 pow 2 * t) -
                            t * &d0 pow 2))
            else Cx(&0)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRAL_UNIQUE THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LPOLE_7_MOD_8) THEN
  REWRITE_TAC[IM_ADD; IM_CX; IM_MUL_II; RE_CX; REAL_ADD_LID] THEN
  SUBGOAL_THEN
   `!x:real^1 k.
        (cexp(--(Cx(&2) * Cx pi * ii * (Cx(drop x) + ii * Cx y))) * k) /
        Cx(y pow 2) =
        Cx(exp(&2 * pi * y) / y pow 2) *
        cexp(--(Cx(&2) * Cx pi * ii * Cx(drop x))) * k`
   (fun th -> REWRITE_TAC[th])
  THENL
   [REPEAT GEN_TAC THEN
    SUBGOAL_THEN
     `cexp(--(Cx(&2) * Cx pi * ii * (Cx(drop x) + ii * Cx y))) =
      cexp(--(Cx(&2) * Cx pi * ii * Cx(drop x))) * Cx(exp(&2 * pi * y))`
    SUBST1_TAC THENL
     [REWRITE_TAC[CX_EXP; CX_MUL; GSYM CEXP_ADD] THEN AP_TERM_TAC THEN
      MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_RING;
      REWRITE_TAC[CX_DIV; complex_div] THEN CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL KM_COEFF_POLE_FOURIER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `Cx(exp(&2 * pi * y) / y pow 2)` o
    MATCH_MP HAS_INTEGRAL_COMPLEX_LMUL) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
  MATCH_MP_TAC(COMPLEX_RING
   `a * b:complex = c ==> a * s * g * b = (s * g) * c`) THEN
  REWRITE_TAC[GSYM CX_MUL] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `&0 < &d0` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `&2 * pi * y - pi pow 2 * y pow 2 / (&d0 pow 2 * t) - t * &d0 pow 2 =
    &2 * pi * y + --(t * &d0 pow 2) + --(pi pow 2 * (y / &d0) pow 2 / t)`
  SUBST1_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`&0 < t`; `&0 < &d0`] THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_EXP_ADD] THEN
  SPEC_TAC(`exp(&2 * pi * y)`,`e1:real`) THEN
  SPEC_TAC(`exp(--(t * &d0 pow 2))`,`e2:real`) THEN
  SPEC_TAC(`exp(--(pi pow 2 * (y / &d0) pow 2 / t))`,`e3:real`) THEN
  MP_TAC(SPEC `t:real` SQRT_POS_LT) THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`sqrt t`,`s:real`) THEN SPEC_TAC(`sqrt pi`,`p:real`) THEN
  MAP_EVERY UNDISCH_TAC [`&0 < y`; `&0 < t`; `&0 < &d0`] THEN
  SPEC_TAC(`&d0`,`d:real`) THEN CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The integral over the half strip, for every Gaussian parameter t > 0 and  *)
(* every discriminant D: first over the horizontal segments, then over       *)
(* y >= 1.                                                                   *)
(* ------------------------------------------------------------------------- *)

let LPOLE_STRIP_INTEGRAL = prove
 (`!d0 r h D t.
        squarefree d0 /\ (d0 == 7) (mod 8) /\
        (r pow 2 == -- &d0) (mod &128) /\ &0 < t
        ==> integral {z | abs(Re z) <= &1 / &2 /\ &1 <= Im z}
              (\z. (cexp(--(Cx(&2) * Cx pi * ii * z)) *
                    km_coeff (\q. if FST q = &0
                                  then Cx(real_of_int(km_weight d0 r h q))
                                  else Cx(&0))
                             D t z) /
                   Cx(Im z pow 2)) =
            if D = &d0 pow 2
            then (if (h == r) (mod &64) then Cx(&1)
                  else if (h == --r) (mod &64) then --Cx(&1)
                  else Cx(&0)) *
                 vsum (0..d0 - 1)
                      (\x. Cx(real_of_int(jacobi(x,d0))) *
                           cexp(Cx(&2) * Cx pi * ii * Cx(&x) / Cx(&d0))) *
                 Cx(pi * sqrt pi / (t * sqrt t * &d0 pow 3) *
                    real_integral {y | &1 <= y}
                      (\y. y * exp(&2 * pi * y -
                                   pi pow 2 * y pow 2 / (&d0 pow 2 * t) -
                                   t * &d0 pow 2)))
            else Cx(&0)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LPOLE_7_MOD_8) THEN
  MP_TAC(ISPECL
   [`\z. (cexp(--(Cx(&2) * Cx pi * ii * z)) *
          km_coeff (\q. if FST q = &0
                        then Cx(real_of_int(km_weight d0 r h q))
                        else Cx(&0))
                   D t z) /
         Cx(Im z pow 2)`; `&1`] HAS_INTEGRAL_HALFSTRIP) THEN
  ASM_SIMP_TAC[LPOLE_STRIP_INTEGRABLE] THEN
  MP_TAC(SPECL [`&d0`; `t:real`] LPOLE_POLE_INTEGRABLE) THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ] THEN
  DISCH_THEN(MP_TAC o MATCH_MP LPOLE_HAS_INTEGRAL_CX o
    SPEC `pi * sqrt pi / (t * sqrt t * &d0 pow 3)` o
    MATCH_MP HAS_REAL_INTEGRAL_LMUL o MATCH_MP REAL_INTEGRABLE_INTEGRAL) THEN
  SUBGOAL_THEN `IMAGE lift {y | &1 <= y} = {y | &1 <= drop y}` SUBST1_TAC
  THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE_LIFT_DROP; IN_ELIM_THM]; ALL_TAC] THEN
  REWRITE_TAC[IMP_IMP; GSYM REAL_MUL_ASSOC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP LPOLE_HAS_INTEGRAL_UNIQUE_LMUL) THEN
  ASM_CASES_TAC `D:int = &d0 pow 2` THEN ASM_REWRITE_TAC[] THENL
   [GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [COMPLEX_MUL_ASSOC] THEN
    DISCH_THEN MATCH_MP_TAC;
    DISCH_THEN(MP_TAC o SPEC `Cx(&0)`) THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO] THEN DISCH_THEN MATCH_MP_TAC] THEN
  ASM_SIMP_TAC[IN_ELIM_THM; LPOLE_ROW_INTEGRAL;
               REAL_ARITH `&1 <= y ==> &0 < y`; GSYM REAL_MUL_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* The main term of the coefficient of index n of the lift at the height v:  *)
(* D = -d0 n and t = pi v / (32 d0), and D = d0^2 if and only if n = -d0.    *)
(* ------------------------------------------------------------------------- *)

let HEEGNER_LIFT_POLE_INTEGRAL = prove
 (`!d0 r h n v.
        squarefree d0 /\ (d0 == 7) (mod 8) /\
        (r pow 2 == -- &d0) (mod &128) /\ n <= &0 /\ &0 < v
        ==> integral {z | abs(Re z) <= &1 / &2 /\ &1 <= Im z}
              (\z. (cexp(--(Cx(&2) * Cx pi * ii * z)) *
                    km_coeff (\q. if FST q = &0
                                  then Cx(real_of_int(km_weight d0 r h q))
                                  else Cx(&0))
                             (--(&d0 * n)) (pi * v / (&32 * &d0)) z) /
                   Cx(Im z pow 2)) =
            if n = -- &d0
            then (if (h == r) (mod &64) then Cx(&1)
                  else if (h == --r) (mod &64) then --Cx(&1)
                  else Cx(&0)) *
                 vsum (0..d0 - 1)
                      (\x. Cx(real_of_int(jacobi(x,d0))) *
                           cexp(Cx(&2) * Cx pi * ii * Cx(&x) / Cx(&d0))) *
                 Cx(pi * sqrt pi /
                    ((pi * v / (&32 * &d0)) * sqrt(pi * v / (&32 * &d0)) *
                     &d0 pow 3) *
                    real_integral {y | &1 <= y}
                      (\y. y * exp(&2 * pi * y -
                                   pi pow 2 * y pow 2 /
                                   (&d0 pow 2 * (pi * v / (&32 * &d0))) -
                                   (pi * v / (&32 * &d0)) * &d0 pow 2)))
            else Cx(&0)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LPOLE_7_MOD_8) THEN
  MP_TAC(SPECL
   [`d0:num`; `r:int`; `h:int`; `--(&d0 * n):int`; `pi * v / (&32 * &d0)`]
   LPOLE_STRIP_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[REAL_LT_MUL; PI_POS; REAL_LT_DIV];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `--(&d0 * n):int = &d0 pow 2 <=> n = -- &d0`
   (fun th -> REWRITE_TAC[th]) THEN
  UNDISCH_TAC `~(d0 = 0)` THEN REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
  CONV_TAC INT_RING);;

(* ------------------------------------------------------------------------- *)
(* Limits for v --> +oo: a function may be replaced by one that agrees with  *)
(* it for v > 0, and a limit for t --> +oo is a limit for v --> +oo with     *)
(* t = pi v / d.                                                             *)
(* ------------------------------------------------------------------------- *)

let LPOLE_LIM_TRANSFORM = prove
 (`!f g:real->real^N l.
        (!v. &0 < v ==> f v = g v) /\ (g --> l) at_posinfinity
        ==> (f --> l) at_posinfinity`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC `g:real->real^N` THEN
  ASM_REWRITE_TAC[EVENTUALLY_AT_POSINFINITY] THEN EXISTS_TAC `&1` THEN
  ASM_SMT_TAC[]);;

let LPOLE_LIM_PARAMETER = prove
 (`!f:real->real^N l d.
        &0 < d /\ (f --> l) at_posinfinity
        ==> ((\v. f(pi * v / d)) --> l) at_posinfinity`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LIM_AT_POSINFINITY] THEN STRIP_TAC THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN
  EXISTS_TAC `b * d / pi` THEN X_GEN_TAC `v:real` THEN
  REWRITE_TAC[real_ge] THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[real_ge] THEN
  SUBGOAL_THEN `b = pi * (b * d / pi) / d` SUBST1_TAC THENL
   [MP_TAC PI_POS THEN UNDISCH_TAC `&0 < d` THEN CONV_TAC REAL_FIELD;
    ASM_SMT_TAC[REAL_LE_LMUL; PI_POS; REAL_LE_DIV2_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* Its limit for v --> +oo.                                                  *)
(* ------------------------------------------------------------------------- *)

let HEEGNER_LIFT_POLE_LIMIT = prove
 (`!d0 r h n.
        squarefree d0 /\ (d0 == 7) (mod 8) /\
        (r pow 2 == -- &d0) (mod &128) /\ n <= &0
        ==> ((\v. integral {z | abs(Re z) <= &1 / &2 /\ &1 <= Im z}
                    (\z. (cexp(--(Cx(&2) * Cx pi * ii * z)) *
                          km_coeff (\q. if FST q = &0
                                        then Cx(real_of_int
                                                 (km_weight d0 r h q))
                                        else Cx(&0))
                                   (--(&d0 * n)) (pi * v / (&32 * &d0)) z) /
                         Cx(Im z pow 2)))
             -->
             (if n = -- &d0
              then (if (h == r) (mod &64) then Cx(&1)
                    else if (h == --r) (mod &64) then --Cx(&1)
                    else Cx(&0)) *
                   vsum (0..d0 - 1)
                        (\x. Cx(real_of_int(jacobi(x,d0))) *
                             cexp(Cx(&2) * Cx pi * ii * Cx(&x) / Cx(&d0)))
              else Cx(&0)))
            at_posinfinity`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LPOLE_7_MOD_8) THEN
  MP_TAC(SPECL [`d0:num`; `r:int`; `h:int`; `n:int`]
    HEEGNER_LIFT_POLE_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP
   (REWRITE_RULE[IMP_CONJ] LPOLE_LIM_TRANSFORM)) THEN
  ASM_CASES_TAC `n:int = -- &d0` THEN ASM_REWRITE_TAC[LIM_CONST] THEN
  GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV o RAND_CONV)
   [GSYM COMPLEX_MUL_RID] THEN
  REPEAT(MATCH_MP_TAC LIM_COMPLEX_LMUL) THEN
  MP_TAC(SPEC `&d0` KM_POLE_GAUSSIAN_LIMIT) THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ; REALLIM_COMPLEX; o_DEF] THEN
  DISCH_THEN(MP_TAC o SPEC `&32 * &d0` o MATCH_MP
   (ONCE_REWRITE_RULE[IMP_CONJ_ALT] LPOLE_LIM_PARAMETER)) THEN
  ASM_SIMP_TAC[REAL_LT_MUL; REAL_OF_NUM_LT; ARITH; LT_NZ]);;
