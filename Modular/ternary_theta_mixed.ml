(* ========================================================================= *)
(* The theta kernel on the lattice of binary quadratic forms after Poisson   *)
(* summation in the coefficient c alone: the "mixed model".                  *)
(*                                                                           *)
(* Notation: q = (a,b,c) is an integral binary quadratic form with the       *)
(* discriminant D = b^2 - 4 a c; z = x + i y and w = u + i v are points of   *)
(* the upper half-plane; m > 0 is a real scale; e(t) = exp(2 pi i t). With   *)
(* Q = |a z^2 + b z + c|^2 / y^2, Modular/ternary_theta.ml defines the terms *)
(*                                                                           *)
(*   sg_term m q w z = e(-D w / m) exp(-(4 pi v / m) Q)                      *)
(*   km_term m q w z = ((4 v / m) (Q - D) - 1 / (2 pi)) sg_term m q w z      *)
(*                                                                           *)
(* of the Siegel theta kernel and of the theta kernel of Kudla and Millson   *)
(* for the lattice of these forms. Here the mixed terms are defined, for     *)
(* real al, b, kap:                                                          *)
(*                                                                           *)
(*   sg_mixed m al b kap w z = exp(-(pi m y^2 / (4 v)) |kap - al w|^2) *     *)
(*                             e(-cnj(w) (b + (m/2) al x)^2 / m) *           *)
(*                             e(kap ((m/4) al x^2 + b x))                   *)
(*   km_mixed m al b kap w z = -(m y^2 / (4 v)) (kap - al cnj(w))^2 *        *)
(*                             sg_mixed m al b kap w z                       *)
(*                                                                           *)
(* The variable al stands for 4 a / m, and kap is the variable dual to c.    *)
(*                                                                           *)
(* Main theorems (m > 0; w and z in the upper half-plane):                   *)
(*   KM_TERM_MIXED: Poisson summation in c on a progression, with a          *)
(*     character. For integers a, b, c0, an integer g >= 1 and a real        *)
(*     number th,                                                            *)
(*       sum_k e(th k) km_term m (a,b,c0 + g k) w z =                        *)
(*       (y / g) sqrt(m / (4 v)) *                                           *)
(*       sum_n e(kap_n c0) km_mixed m (4 a / m) b kap_n w z,                 *)
(*     where kap_n = (n - th) / g: the polynomial                            *)
(*     (4 v / m) (Q - D) - 1 / (2 pi) of Kudla and Millson becomes the       *)
(*     single square -(m y^2 / (4 v)) (kap - al cnj(w))^2.                   *)
(*   SG_MIXED_INVERSION, KM_MIXED_INVERSION: the sum over b at the point     *)
(*     -1 / w. For real al, b0, kap,                                         *)
(*       sum_j sg_mixed m al (b0 + (m/2) j) kap (-1 / w) z =                 *)
(*       csqrt(i cnj(w)) / sqrt(m / 2) *                                     *)
(*       sum_n e(-n b0 / (m/2)) sg_mixed m kap n (-al) w z,                  *)
(*     and for km_mixed the same with the further factor w / cnj(w).         *)
(*   KM_MIXED_SUMMABLE: for al, b, kap on progressions                       *)
(*     al0 + sa i, b0 + sb j, k0 + sk n (sa, sb, sk nonzero) and for         *)
(*     coefficients of absolute value at most 1, the family of the terms     *)
(*     km_mixed over the triples (i,j,n) of integers is summable.            *)
(*   CSQRT_II_CNJ: csqrt(i cnj(w)) = e(1/8) cnj(csqrt w) for Im w > 0 (the   *)
(*     root in the inversion formulas).                                      *)
(*                                                                           *)
(* The sums are sums of families in the sense of                             *)
(* Multivariate/family_sums.ml.                                              *)
(*                                                                           *)
(* On the way:                                                               *)
(*   SG_TERM_ADAPTED, KM_TERM_SG_TERM: the two terms in the coordinates      *)
(*     A = a y, B = 2 a x + b, C = (a x^2 + b x + c) / y, in which           *)
(*     Q = (A - C)^2 + B^2, Q - D = (A + C)^2 and D = B^2 - 4 A C:           *)
(*       sg_term m q w z = exp(-(4 pi v / m) (A^2 + C^2)) *                  *)
(*                         e((4 u / m) A C) e(-cnj(w) B^2 / m),              *)
(*       km_term m q w z = ((4 v / m) (A + C)^2 - 1 / (2 pi)) *              *)
(*                         sg_term m q w z.                                  *)
(*   SG_TERM_MIXED_WEIGHT: Poisson summation in c with a weight              *)
(*     d0 + d1 (k + s) + d2 (k + s)^2, where s = (a x^2 + b x + c0) / g.     *)
(*   SG_MIXED_NORM, KM_MIXED_NORM, KM_MIXED_NORM_BOUND: the absolute values  *)
(*     of the mixed terms and a Gaussian majorant of km_mixed.               *)
(*   FAMILY_SUM_REFLECT_UNIV, FAMILY_SUMMABLE_REFLECT_UNIV: a family over    *)
(*     the integers and its reflection i |-> -i have the same sum.           *)
(*   CSQRT_RE_POS: for Re z > 0, Re(csqrt z) > 0.                            *)
(*                                                                           *)
(* Method: in the adapted coordinates only C depends on c, and linearly, so  *)
(* the sum over c is the sum over a shifted lattice in one variable of a     *)
(* Gaussian with a polynomial weight of degree at most 2, to which the       *)
(* inversion formula for the theta function with characteristics applies     *)
(* (THETA_CHAR_INVERSION_REAL of Modular/theta_characteristics.ml); for the  *)
(* polynomial of Kudla and Millson the constant -1 / (2 pi) is cancelled by  *)
(* the constant that the inversion of the square term produces. In the       *)
(* mixed model b occurs in a Gaussian with the complex parameter             *)
(* -(m/2) cnj(w) and in a character, and the sum over b is transformed by    *)
(* THETA_CHAR_INVERSION. Summability follows by comparison with Gaussians    *)
(* in triangular coordinates over the triples of integers                    *)
(* (FAMILY_SUMMABLE_GAUSSIAN_INT_TRIPLES of Multivariate/gaussian_sums.ml).  *)
(*                                                                           *)
(* Sources: S. Kudla and J. Millson, "The theta correspondence and harmonic  *)
(* forms I" (the polynomial); J. Funke, "Heegner divisors and nonholomorphic *)
(* modular forms", and J. Bruinier and J. Funke, "Traces of CM values of     *)
(* modular functions" (the kernel on the lattice of binary quadratic forms   *)
(* and its mixed model); R. Borcherds, "Automorphic forms with singularities *)
(* on Grassmannians" (partial Poisson summation for Siegel theta functions). *)
(* ========================================================================= *)
(* Pruned for this repository: 34 of the 39 theorems of this file are kept.  *)

needs "Modular/theta_characteristics.ml";;
needs "Multivariate/gaussian_sums.ml";;
needs "Modular/ternary_theta.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The terms of the mixed model, and the square of the absolute value that   *)
(* occurs in their Gaussian factor.                                          *)
(* ------------------------------------------------------------------------- *)

let sg_mixed = new_definition
 `sg_mixed (m:real) (al:real) (b:real) (kap:real) (w:complex) (z:complex) =
        Cx(exp(--(pi * m * Im z pow 2 / (&4 * Im w) *
                  norm(Cx kap - Cx al * w) pow 2))) *
        cexp(--(Cx(&2) * Cx pi * ii * cnj w / Cx m *
                Cx(b + m / &2 * al * Re z) pow 2)) *
        cexp(Cx(&2) * Cx pi * ii *
             Cx(kap * (m / &4 * al * Re z pow 2 + b * Re z)))`;;

let km_mixed = new_definition
 `km_mixed (m:real) (al:real) (b:real) (kap:real) (w:complex) (z:complex) =
        --(Cx(m * Im z pow 2 / (&4 * Im w)) *
           (Cx kap - Cx al * cnj w) pow 2) *
        sg_mixed m al b kap w z`;;

let SG_MIXED_NORM_LEMMA = prove
 (`!kap al w. norm(Cx kap - Cx al * w) pow 2 =
              (kap - al * Re w) pow 2 + (al * Im w) pow 2`,
  REWRITE_TAC[COMPLEX_SQNORM; RE_SUB; IM_SUB; RE_MUL_CX; IM_MUL_CX; RE_CX;
              IM_CX] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* General lemmas: the sum of a family over the integers is invariant under  *)
(* the reflection i |-> -i; a constant factor in the middle of the terms of  *)
(* a family; principal square roots in the right half-plane, and the root    *)
(* csqrt(i cnj(w)) = e(1/8) cnj(csqrt w) for w in the upper half-plane.      *)
(* ------------------------------------------------------------------------- *)

let FAMILY_SUMMABLE_REFLECT_UNIV = prove
 (`!f:int->real^N.
        family_summable (:int) (\i. f(--i)) <=> family_summable (:int) f`,
  REWRITE_TAC[family_summable; FAMILY_SUMS_REFLECT_UNIV]);;

let FAMILY_SUM_REFLECT_UNIV = prove
 (`!f:int->real^N. family_sum (:int) (\i. f(--i)) = family_sum (:int) f`,
  REWRITE_TAC[family_sum; FAMILY_SUMS_REFLECT_UNIV]);;

let FAMILY_SUM_COMPLEX_MMUL = prove
 (`!s (e:A->complex) c f.
        family_summable s (\x. e x * f x)
        ==> family_sum s (\x. e x * c * f x) =
            c * family_sum s (\x. e x * f x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o SPEC `c:complex` o
    MATCH_MP FAMILY_SUM_COMPLEX_LMUL) THEN
  REWRITE_TAC[COMPLEX_MUL_AC]);;

let CSQRT_RE_POS = prove
 (`!z. &0 < Re z ==> &0 < Re(csqrt z)`,
  ASM_SMT_TAC[CSQRT_PRINCIPAL; CSQRT; COMPLEX_POW_2; complex_mul; RE;
    REAL_LE_SQUARE]);;

let CSQRT_II_CNJ = prove
 (`!w. &0 < Im w
       ==> csqrt(ii * cnj w) = cexp(Cx pi * ii / Cx(&4)) * cnj(csqrt w)`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `Cx pi * ii / Cx(&4) = ii * Cx(pi / &4)` SUBST1_TAC THENL
   [REWRITE_TAC[CX_DIV] THEN CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
  MATCH_MP_TAC CSQRT_UNIQUE THEN CONJ_TAC THENL
   [REWRITE_TAC[COMPLEX_POW_MUL; GSYM CNJ_POW; CSQRT; GSYM CEXP_N] THEN
    SUBGOAL_THEN `Cx(&2) * ii * Cx(pi / &4) = ii * Cx(pi / &2)`
    SUBST1_TAC THENL
     [REWRITE_TAC[CX_DIV] THEN CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
    REWRITE_TAC[CEXP_EULER; GSYM CX_COS; GSYM CX_SIN; COS_PI2; SIN_PI2] THEN
    CONV_TAC COMPLEX_RING;
    DISJ1_TAC THEN
    REWRITE_TAC[complex_mul; RE; RE_CNJ; IM_CNJ; RE_CEXP; IM_CEXP;
                RE_MUL_II; IM_MUL_II; RE_CX; IM_CX; REAL_NEG_0; REAL_EXP_0;
                REAL_MUL_LID] THEN
    ASM_SMT_TAC[RE_CSQRT; CSQRT; IM_POW_2; REAL_MUL_POS_LT;
      COS_POS_PI;
      SIN_POS_PI; PI_POS]]);;

(* ------------------------------------------------------------------------- *)
(* The two terms in the adapted coordinates A = a y, B = 2 a x + b and       *)
(* C = (a x^2 + b x + c) / y, where z = x + i y.                             *)
(* ------------------------------------------------------------------------- *)

let SG_TERM_ADAPTED = prove
 (`!m a b c w z.
        &0 < m /\ &0 < Im z
        ==> sg_term m (a,b,c) w z =
            Cx(exp(--(&4 * pi * Im w / m *
                      ((real_of_int a * Im z) pow 2 +
                       ((real_of_int a * Re z pow 2 + real_of_int b * Re z +
                         real_of_int c) / Im z) pow 2)))) *
            cexp(Cx(&2) * Cx pi * ii *
                 Cx(&4 * Re w / m * (real_of_int a * Im z) *
                    ((real_of_int a * Re z pow 2 + real_of_int b * Re z +
                      real_of_int c) / Im z))) *
            cexp(--(Cx(&2) * Cx pi * ii * cnj w / Cx m *
                    Cx(&2 * real_of_int a * Re z + real_of_int b) pow 2))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[sg_term; FORM_QZ; form_disc; int_sub_th;
    int_mul_th; int_pow_th; int_of_num_th; CX_EXP; GSYM CEXP_ADD] THEN
  AP_TERM_TAC THEN
  SUBGOAL_THEN `~(Cx m = Cx(&0)) /\ ~(Cx(Im z) = Cx(&0))` MP_TAC THENL
   [ASM_SIMP_TAC[CX_INJ; REAL_LT_IMP_NZ]; ALL_TAC] THEN
  SPEC_TAC(`w:complex`,`w:complex`) THEN
  REWRITE_TAC[FORALL_COMPLEX; RE; IM; cnj; COMPLEX_TRAD; CX_NEG; CX_ADD;
    CX_SUB; CX_MUL; CX_DIV; CX_POW] THEN
  MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD);;

let KM_TERM_SG_TERM = prove
 (`!m a b c w z.
        &0 < Im z
        ==> km_term m (a,b,c) w z =
            Cx(&4 * Im w / m *
               (real_of_int a * Im z +
                (real_of_int a * Re z pow 2 + real_of_int b * Re z +
                 real_of_int c) / Im z) pow 2 - inv(&2 * pi)) *
            sg_term m (a,b,c) w z`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[km_term; sg_term; km_schwartz;
    FORM_QZ_SUB_DISC] THEN
  SUBGOAL_THEN `(&4 * pi * Im w / m) / pi = &4 * Im w / m` SUBST1_TAC THENL
   [MP_TAC PI_NZ THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC; CX_MUL] THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Poisson summation in c for one pair (a,b): the sum over the progression   *)
(* c = c0 + g k against the character e(th k), with a polynomial weight of   *)
(* degree at most 2 in k + s, where s = (a x^2 + b x + c0) / g. The k-th     *)
(* term is a constant times                                                  *)
(*   exp(-pi T (k + s)^2) e((k + s) wc),  T = 4 v g^2 / (m y^2),             *)
(*                                        wc = 4 g u a / m + th,             *)
(* (w = u + i v), and the term of the mixed model at al = 4 a / m and        *)
(* kap = (n - th) / g, times e(kap c0), is the same constant times           *)
(*   exp(-pi (n - wc)^2 / T) e(n s),                                         *)
(* so that the two sums are related by the inversion formula for the theta   *)
(* function of one variable with characteristics. For the weight             *)
(*   (4 v / m) (A + C)^2 - 1 / (2 pi)                                        *)
(*     = d0 + d1 (k + s) + d2 (k + s)^2,  d0 = (4 v / m) A^2 - 1 / (2 pi),   *)
(*                                        d1 = 8 v a g / m,  d2 = T,         *)
(* of the kernel of Kudla and Millson the weight of the transformed sum,     *)
(*   d0 + d2 (1 / (2 pi T) - (n - wc)^2 / T^2) - i d1 (n - wc) / T,          *)
(* is -(m y^2 / (4 v)) (kap - al cnj(w))^2.                                  *)
(* ------------------------------------------------------------------------- *)

let SG_TERM_MIXED_LEFT = prove
 (`!m a b c0 g th w z p k.
        &0 < m /\ ~(g = 0) /\ &0 < Im w /\ &0 < Im z
        ==> cexp(Cx(&2) * Cx pi * ii * Cx(th * real_of_int k)) *
            Cx p * sg_term m (a,b,c0 + &g * k) w z =
            (Cx(exp(--(&4 * pi * Im w / m * (real_of_int a * Im z) pow 2))) *
             cexp(--(Cx(&2) * Cx pi * ii * cnj w / Cx m *
                     Cx(&2 * real_of_int a * Re z + real_of_int b) pow 2)) *
             cexp(--(Cx(&2) * Cx pi * ii *
                     Cx(th * (real_of_int a * Re z pow 2 +
                              real_of_int b * Re z + real_of_int c0) / &g)))) *
            Cx(p *
               exp(--(pi * (&4 * Im w * &g pow 2 / (m * Im z pow 2)) *
                      (real_of_int k +
                       (real_of_int a * Re z pow 2 +
                        real_of_int b * Re z + real_of_int c0) / &g) pow 2))) *
            cexp(Cx(&2) * Cx pi * ii *
                 Cx((real_of_int k +
                     (real_of_int a * Re z pow 2 +
                      real_of_int b * Re z + real_of_int c0) / &g) *
                    (&4 * &g * Re w * real_of_int a / m + th)))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[SG_TERM_ADAPTED; int_add_th; int_mul_th;
    int_of_num_th; CX_MUL] THEN
  MATCH_MP_TAC(COMPLEX_RING
   `e * s = k * x * c ==> e * p * s = k * (p * x) * c`) THEN
  REWRITE_TAC[CX_EXP; GSYM CEXP_ADD] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `~(Cx m = Cx(&0)) /\ ~(Cx(Im z) = Cx(&0)) /\ ~(Cx(&g) = Cx(&0))`
  MP_TAC THENL
   [ASM_SIMP_TAC[CX_INJ; REAL_LT_IMP_NZ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
  REWRITE_TAC[CX_NEG; CX_ADD; CX_MUL; CX_DIV; CX_POW] THEN
  CONV_TAC COMPLEX_FIELD);;

let SG_TERM_MIXED_RIGHT = prove
 (`!m a b c0 g th w z q n.
        &0 < m /\ ~(g = 0) /\ &0 < Im w /\ &0 < Im z
        ==> cexp(Cx(&2) * Cx pi * ii *
                 Cx((real_of_int n - th) / &g * real_of_int c0)) *
            q * sg_mixed m (&4 * real_of_int a / m) (real_of_int b)
                         ((real_of_int n - th) / &g) w z =
            (Cx(exp(--(&4 * pi * Im w / m * (real_of_int a * Im z) pow 2))) *
             cexp(--(Cx(&2) * Cx pi * ii * cnj w / Cx m *
                     Cx(&2 * real_of_int a * Re z + real_of_int b) pow 2)) *
             cexp(--(Cx(&2) * Cx pi * ii *
                     Cx(th * (real_of_int a * Re z pow 2 +
                              real_of_int b * Re z + real_of_int c0) / &g)))) *
            q *
            Cx(exp(--(pi * (real_of_int n -
                            (&4 * &g * Re w * real_of_int a / m + th)) pow 2 /
                      (&4 * Im w * &g pow 2 / (m * Im z pow 2))))) *
            cexp(Cx(&2) * Cx pi * ii *
                 Cx(real_of_int n *
                    (real_of_int a * Re z pow 2 +
                     real_of_int b * Re z + real_of_int c0) / &g))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sg_mixed; SG_MIXED_NORM_LEMMA] THEN
  MATCH_MP_TAC(COMPLEX_RING
   `e * s = k * x * c ==> e * q * s = k * q * x * c`) THEN
  REWRITE_TAC[CX_EXP; GSYM CEXP_ADD] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `~(Cx m = Cx(&0)) /\ ~(Cx(Im z) = Cx(&0)) /\ ~(Cx(&g) = Cx(&0)) /\
    ~(Cx(Im w) = Cx(&0))`
  MP_TAC THENL
   [ASM_SIMP_TAC[CX_INJ; REAL_LT_IMP_NZ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
  REWRITE_TAC[CX_NEG; CX_ADD; CX_SUB; CX_MUL; CX_DIV; CX_POW] THEN
  CONV_TAC COMPLEX_FIELD);;

let SG_MIXED_SQRT_LEMMA = prove
 (`!m v y G.
        &0 < m /\ &0 < v /\ &0 < y /\ &0 < G
        ==> inv(sqrt(&4 * v * G pow 2 / (m * y pow 2))) =
            y / G * sqrt(m / (&4 * v))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `&4 * v * G pow 2 / (m * y pow 2) = inv(m / (&4 * v)) * (G / y) pow 2`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < m` THEN UNDISCH_TAC `&0 < v` THEN
    UNDISCH_TAC `&0 < y` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_SIMP_TAC[SQRT_MUL; SQRT_INV; POW_2_SQRT; REAL_LT_DIV;
               REAL_LT_IMP_LE] THEN
  CONV_TAC REAL_FIELD);;

let SG_TERM_MIXED_WEIGHT = prove
 (`!m a b c0 g th w z d0 d1 d2 s T wc.
        &0 < m /\ ~(g = 0) /\ &0 < Im w /\ &0 < Im z /\
        s = (real_of_int a * Re z pow 2 + real_of_int b * Re z +
             real_of_int c0) / &g /\
        T = &4 * Im w * &g pow 2 / (m * Im z pow 2) /\
        wc = &4 * &g * Re w * real_of_int a / m + th
        ==> family_sum (:int)
              (\k. cexp(Cx(&2) * Cx pi * ii * Cx(th * real_of_int k)) *
                   Cx(d0 + d1 * (real_of_int k + s) +
                      d2 * (real_of_int k + s) pow 2) *
                   sg_term m (a,b,c0 + &g * k) w z) =
            Cx(Im z / &g * sqrt(m / (&4 * Im w))) *
            family_sum (:int)
              (\n. cexp(Cx(&2) * Cx pi * ii *
                        Cx((real_of_int n - th) / &g * real_of_int c0)) *
                   (Cx(d0 + d2 * (inv(&2 * pi * T) -
                                  (real_of_int n - wc) pow 2 / T pow 2)) -
                    ii * Cx(d1 * (real_of_int n - wc) / T)) *
                   sg_mixed m (&4 * real_of_int a / m) (real_of_int b)
                            ((real_of_int n - th) / &g) w z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
  ASM_SIMP_TAC[SG_TERM_MIXED_LEFT; SG_TERM_MIXED_RIGHT] THEN
  SUBGOAL_THEN `&0 < &4 * Im w * &g pow 2 / (m * Im z pow 2)` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_MUL; REAL_LT_DIV];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FAMILY_SUM_COMPLEX_LMUL; THETA_CHAR_REAL_SUMMABLE;
    THETA_CHAR_REAL_DUAL_SUMMABLE; THETA_CHAR_INVERSION_REAL;
    SG_MIXED_SQRT_LEMMA; REAL_OF_NUM_LT; LE_1] THEN
  MATCH_MP_TAC(COMPLEX_RING `s = s' ==> k * c * s = c * k * s'`) THEN
  REFL_TAC);;

let KM_TERM_MIXED = prove
 (`!m a b c0 g th w z.
        &0 < m /\ ~(g = 0) /\ w IN upper_halfplane /\ z IN upper_halfplane
        ==> family_sum (:int)
              (\k. cexp(Cx(&2) * Cx pi * ii * Cx(th * real_of_int k)) *
                   km_term m (a,b,c0 + &g * k) w z) =
            Cx(Im z / &g * sqrt(m / (&4 * Im w))) *
            family_sum (:int)
              (\n. cexp(Cx(&2) * Cx pi * ii *
                        Cx((real_of_int n - th) / &g * real_of_int c0)) *
                   km_mixed m (&4 * real_of_int a / m) (real_of_int b)
                            ((real_of_int n - th) / &g) w z)`,
  REWRITE_TAC[upper_halfplane; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`m:real`; `a:int`; `b:int`; `c0:int`; `g:num`; `th:real`; `w:complex`;
    `z:complex`;
    `&4 * Im w / m * (real_of_int a * Im z) pow 2 - inv(&2 * pi)`;
    `&8 * Im w * real_of_int a * &g / m`;
    `&4 * Im w * &g pow 2 / (m * Im z pow 2)`] SG_TERM_MIXED_WEIGHT) THEN
  ASM_REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_UNWIND_THM2] THEN
  ASM_SIMP_TAC[KM_TERM_SG_TERM] THEN REWRITE_TAC[km_mixed] THEN
  MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THENL
   [AP_TERM_TAC; AP_TERM_TAC THEN AP_TERM_TAC] THEN
  ABS_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THENL
   [AP_TERM_TAC THEN REWRITE_TAC[int_add_th; int_mul_th; int_of_num_th] THEN
    SUBGOAL_THEN `~(m = &0) /\ ~(Im z = &0) /\ ~(&g = &0)` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_IMP_NZ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
    CONV_TAC REAL_FIELD;
    SUBGOAL_THEN `cnj w = Cx(Re w) - ii * Cx(Im w)` SUBST1_TAC THENL
     [ASM_SMT_TAC[COMPLEX_EQ; RE_CNJ; IM_CNJ; RE_SUB; IM_SUB; RE_CX; IM_CX;
       RE_MUL_II; IM_MUL_II];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(Cx m = Cx(&0)) /\ ~(Cx(Im z) = Cx(&0)) /\ ~(Cx(&g) = Cx(&0)) /\
      ~(Cx(Im w) = Cx(&0)) /\ ~(Cx pi = Cx(&0))`
    MP_TAC THENL
     [ASM_SIMP_TAC[CX_INJ; REAL_LT_IMP_NZ; REAL_OF_NUM_EQ; PI_NZ];
      ALL_TAC] THEN
    REWRITE_TAC[CX_ADD; CX_SUB; CX_MUL; CX_DIV; CX_POW; CX_INV] THEN
    MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The sum over b in the mixed model, on the progression b = b0 + (m/2) j:   *)
(* with be = 2 b0 / m + al x the j-th term at the point w is a constant      *)
(* times                                                                     *)
(*   exp(pi i t (j + be)^2 + 2 pi i (j + be) ww),  t = -(m/2) cnj(w),        *)
(*                                                 ww = (m/2) kap x,         *)
(* and at the point -1 / w the theta function with these characteristics is  *)
(* transformed into a sum whose k-th term is the term of the mixed model     *)
(* with al, kap replaced by kap, -al, at b = -k and at the point w, times    *)
(* e(k b0 / (m/2)). The factor -(m y^2 / (4 v)) (kap - al cnj(w))^2 of       *)
(* km_mixed does not depend on b, and its value at -1 / w is w / cnj(w)      *)
(* times its value at w with al, kap replaced by kap, -al.                   *)
(* ------------------------------------------------------------------------- *)

let SG_MIXED_STEP_LEFT = prove
 (`!m al b0 kap w z j.
        ~(m = &0)
        ==> sg_mixed m al (b0 + m / &2 * real_of_int j) kap w z =
            (Cx(exp(--(pi * m * Im z pow 2 / (&4 * Im w) *
                       norm(Cx kap - Cx al * w) pow 2))) *
             cexp(--(Cx(&2) * Cx pi * ii *
                     Cx(m / &4 * kap * al * Re z pow 2)))) *
            cexp(Cx pi * ii * --(Cx(m / &2) * cnj w) *
                 (Cx(real_of_int j) + Cx(&2 * b0 / m + al * Re z)) pow 2 +
                 Cx(&2) * Cx pi * ii *
                 (Cx(real_of_int j) + Cx(&2 * b0 / m + al * Re z)) *
                 Cx(m / &2 * kap * Re z))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sg_mixed; GSYM COMPLEX_MUL_ASSOC] THEN
  AP_TERM_TAC THEN REWRITE_TAC[GSYM CEXP_ADD] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `~(Cx m = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ]; ALL_TAC] THEN
  REWRITE_TAC[CX_ADD; CX_MUL; CX_DIV; CX_POW] THEN
  CONV_TAC COMPLEX_FIELD);;

let SG_MIXED_STEP_RIGHT = prove
 (`!m al b0 kap w z k.
        ~(m = &0) /\ ~(w = Cx(&0))
        ==> cexp(--(Cx(&2) * Cx pi * ii *
                    Cx(real_of_int(--k) * b0 / (m / &2)))) *
            sg_mixed m kap (real_of_int(--k)) (--al) w z =
            (Cx(exp(--(pi * m * Im z pow 2 / (&4 * Im w) *
                       norm(Cx(--al) - Cx kap * w) pow 2))) *
             cexp(--(Cx(&2) * Cx pi * ii *
                     Cx(m / &4 * kap * al * Re z pow 2)))) *
            cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int k) *
                 Cx(&2 * b0 / m + al * Re z) -
                 Cx pi * ii *
                 (Cx(m / &2 * kap * Re z) - Cx(real_of_int k)) pow 2 /
                 --(Cx(m / &2) * cnj(--inv w)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sg_mixed; int_neg_th] THEN
  MATCH_MP_TAC(COMPLEX_RING
   `e * e2 * e3 = e4 * e5 ==> e * G * e2 * e3 = (G * e4) * e5`) THEN
  REWRITE_TAC[GSYM CEXP_ADD] THEN AP_TERM_TAC THEN
  REWRITE_TAC[CNJ_NEG; CNJ_INV] THEN
  SUBGOAL_THEN `~(Cx m = Cx(&0)) /\ ~(cnj w = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; CNJ_EQ_0]; ALL_TAC] THEN
  REWRITE_TAC[CX_NEG; CX_ADD; CX_MUL; CX_DIV; CX_POW] THEN
  CONV_TAC COMPLEX_FIELD);;

let SG_MIXED_GAUSSIAN_INV = prove
 (`!m al kap w z.
        &0 < Im w
        ==> pi * m * Im z pow 2 / (&4 * Im(--inv w)) *
            norm(Cx kap - Cx al * --inv w) pow 2 =
            pi * m * Im z pow 2 / (&4 * Im w) *
            norm(Cx(--al) - Cx kap * w) pow 2`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[SG_MIXED_NORM_LEMMA; RE_NEG; IM_NEG; complex_inv; RE; IM] THEN
  SUBGOAL_THEN `~(Im w = &0) /\ ~(Re w pow 2 + Im w pow 2 = &0)` MP_TAC THENL
   [ASM_SMT_TAC[REAL_POW_LT; REAL_LE_POW_2];
    ALL_TAC] THEN
  CONV_TAC REAL_FIELD);;

let SG_MIXED_CSQRT_LEMMA = prove
 (`!m w. &0 < m /\ &0 < Im w
         ==> inv(csqrt(--ii * --(Cx(m / &2) * cnj(--inv w)))) =
             csqrt(ii * cnj w) / Cx(sqrt(m / &2))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `--ii * --(Cx(m / &2) * cnj(--inv w)) = Cx(m / &2) * inv(ii * cnj w)`
  SUBST1_TAC THENL
   [REWRITE_TAC[CNJ_NEG; CNJ_INV; COMPLEX_INV_MUL; COMPLEX_INV_II] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `csqrt(Cx(m / &2) * inv(ii * cnj w)) =
    Cx(sqrt(m / &2)) * inv(csqrt(ii * cnj w))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC CSQRT_UNIQUE THEN
    SUBGOAL_THEN `&0 < m / &2` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[COMPLEX_POW_MUL; COMPLEX_POW_INV; CSQRT; GSYM CX_POW;
      SQRT_POW_2; REAL_LT_IMP_LE; RE_MUL_CX; REAL_LT_MUL; SQRT_POS_LT;
      RE_COMPLEX_INV_GT_0; CSQRT_RE_POS; RE_MUL_II; IM_CNJ; REAL_NEG_NEG];
    REWRITE_TAC[COMPLEX_INV_MUL; COMPLEX_INV_INV; complex_div;
      COMPLEX_MUL_AC]]);;

let SG_MIXED_THETA_SUMMABLE = prove
 (`!t s w.
        &0 < Im t
        ==> family_summable (:int)
              (\n. cexp(Cx pi * ii * t * (Cx(real_of_int n) + s) pow 2 +
                        Cx(&2) * Cx pi * ii * (Cx(real_of_int n) + s) * w))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`t:complex`; `s:complex`; `w:complex`; `0`]
    THETA_CHAR_SUMMABLE) THEN
  ASM_REWRITE_TAC[complex_pow; COMPLEX_MUL_LID]);;

let SG_MIXED_THETA_DUAL_SUMMABLE = prove
 (`!t s w.
        &0 < Im t
        ==> family_summable (:int)
              (\k. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int k) * s -
                        Cx pi * ii * (w - Cx(real_of_int k)) pow 2 / t))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`t:complex`; `s:complex`; `w:complex`; `0`]
    THETA_CHAR_DUAL_SUMMABLE) THEN
  ASM_REWRITE_TAC[complex_pow; COMPLEX_MUL_LID]);;

let SG_MIXED_IM_LEMMA = prove
 (`!m w. &0 < m /\ &0 < Im w ==> &0 < Im(--(Cx(m / &2) * cnj w))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[IM_NEG; IM_MUL_CX; IM_CNJ; REAL_MUL_RNEG; REAL_NEG_NEG] THEN
  MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC);;

let SG_MIXED_INVERSION = prove
 (`!m al b0 kap w z.
        &0 < m /\ w IN upper_halfplane /\ z IN upper_halfplane
        ==> family_sum (:int)
              (\j. sg_mixed m al (b0 + m / &2 * real_of_int j) kap
                            (--inv w) z) =
            csqrt(ii * cnj w) / Cx(sqrt(m / &2)) *
            family_sum (:int)
              (\n. cexp(--(Cx(&2) * Cx pi * ii *
                           Cx(real_of_int n * b0 / (m / &2)))) *
                   sg_mixed m kap (real_of_int n) (--al) w z)`,
  REWRITE_TAC[upper_halfplane; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(m = &0) /\ ~(w = Cx(&0)) /\ &0 < Im(--inv w)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[UPPER_HALF_NZ; IM_NEG; IM_COMPLEX_INV_LT_0];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [GSYM FAMILY_SUM_REFLECT_UNIV] THEN
  ASM_SIMP_TAC[SG_MIXED_STEP_LEFT; SG_MIXED_STEP_RIGHT;
    FAMILY_SUM_COMPLEX_LMUL; SG_MIXED_THETA_SUMMABLE;
    SG_MIXED_THETA_DUAL_SUMMABLE; THETA_CHAR_INVERSION; SG_MIXED_IM_LEMMA;
    SG_MIXED_GAUSSIAN_INV; SG_MIXED_CSQRT_LEMMA] THEN
  MATCH_MP_TAC(COMPLEX_RING `s = s' ==> k * c * s = c * k * s'`) THEN
  REFL_TAC);;

let SG_MIXED_SUMMABLE_LEFT = prove
 (`!m al b0 kap w z.
        &0 < m /\ &0 < Im w
        ==> family_summable (:int)
              (\j. sg_mixed m al (b0 + m / &2 * real_of_int j) kap w z)`,
  ASM_SIMP_TAC[SG_MIXED_STEP_LEFT; REAL_LT_IMP_NZ;
               FAMILY_SUMMABLE_COMPLEX_LMUL; SG_MIXED_THETA_SUMMABLE;
               SG_MIXED_IM_LEMMA]);;

let SG_MIXED_SUMMABLE_RIGHT = prove
 (`!m al b0 kap w z.
        &0 < m /\ &0 < Im w
        ==> family_summable (:int)
              (\n. cexp(--(Cx(&2) * Cx pi * ii *
                           Cx(real_of_int n * b0 / (m / &2)))) *
                   sg_mixed m kap (real_of_int n) (--al) w z)`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC I [GSYM FAMILY_SUMMABLE_REFLECT_UNIV] THEN
  SUBGOAL_THEN `~(m = &0) /\ ~(w = Cx(&0)) /\ &0 < Im(--inv w)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[UPPER_HALF_NZ; IM_NEG; IM_COMPLEX_INV_LT_0];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SG_MIXED_STEP_RIGHT; FAMILY_SUMMABLE_COMPLEX_LMUL;
               SG_MIXED_THETA_DUAL_SUMMABLE; SG_MIXED_IM_LEMMA]);;

let KM_MIXED_FACTOR_INV = prove
 (`!m al kap w y.
        &0 < Im w
        ==> --(Cx(m * y pow 2 / (&4 * Im(--inv w))) *
               (Cx kap - Cx al * cnj(--inv w)) pow 2) =
            w / cnj w *
            --(Cx(m * y pow 2 / (&4 * Im w)) *
               (Cx(--al) - Cx kap * cnj w) pow 2)`,
  REPEAT GEN_TAC THEN
  ASM_SIMP_TAC[IM_NEG; complex_inv; IM; CNJ_NEG] THEN
  SPEC_TAC(`w:complex`,`w:complex`) THEN
  REWRITE_TAC[FORALL_COMPLEX; RE; IM; cnj; COMPLEX_TRAD] THEN
  MAP_EVERY X_GEN_TAC [`u:real`; `v:real`] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `~(Cx v = Cx(&0)) /\ ~(Cx u pow 2 + Cx v pow 2 = Cx(&0))`
  MP_TAC THENL
   [ASM_SMT_TAC[CX_POW; CX_ADD; CX_INJ; REAL_POW_LT; REAL_LE_POW_2];
    ALL_TAC] THEN
  REWRITE_TAC[CX_NEG; CX_ADD; CX_MUL; CX_DIV; CX_POW] THEN
  MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD);;

let KM_MIXED_INVERSION = prove
 (`!m al b0 kap w z.
        &0 < m /\ w IN upper_halfplane /\ z IN upper_halfplane
        ==> family_sum (:int)
              (\j. km_mixed m al (b0 + m / &2 * real_of_int j) kap
                            (--inv w) z) =
            w / cnj w * csqrt(ii * cnj w) / Cx(sqrt(m / &2)) *
            family_sum (:int)
              (\n. cexp(--(Cx(&2) * Cx pi * ii *
                           Cx(real_of_int n * b0 / (m / &2)))) *
                   km_mixed m kap (real_of_int n) (--al) w z)`,
  REWRITE_TAC[upper_halfplane; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[km_mixed; FAMILY_SUM_COMPLEX_LMUL; SG_MIXED_SUMMABLE_LEFT;
    FAMILY_SUM_COMPLEX_MMUL; SG_MIXED_SUMMABLE_RIGHT; SG_MIXED_INVERSION;
    upper_halfplane; IN_ELIM_THM; KM_MIXED_FACTOR_INV; IM_NEG; REAL_NEG_GT0;
    IM_COMPLEX_INV_LT_0] THEN
  MATCH_MP_TAC(COMPLEX_RING
   `r = r' ==> (a * f) * c * r = a * c * f * r'`) THEN
  REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* Summability of the mixed terms on three progressions. With                *)
(*   X = (pi m y^2 / (4 v)) |kap - al w|^2,                                  *)
(*   Y = (2 pi v / m) (b + (m/2) al x)^2                                     *)
(* the absolute values are exp(-(X + Y)) and (X / pi) exp(-(X + Y)), and     *)
(* both are at most exp(-(X / 2 + Y)), which for al = al0 + sa i,            *)
(* b = b0 + sb j and kap = k0 + sk n is a Gaussian in triangular             *)
(* coordinates in (i,j,n).                                                   *)
(* ------------------------------------------------------------------------- *)

let SG_MIXED_NORM = prove
 (`!m al b kap w z.
        norm(sg_mixed m al b kap w z) =
        exp(--(pi * m * Im z pow 2 / (&4 * Im w) *
               ((kap - al * Re w) pow 2 + (al * Im w) pow 2) +
               &2 * pi * Im w / m * (b + m / &2 * al * Re z) pow 2))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[sg_mixed; COMPLEX_NORM_MUL; COMPLEX_NORM_CX; NORM_CEXP;
    REAL_ABS_EXP; SG_MIXED_NORM_LEMMA; GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN
  REWRITE_TAC[RE_NEG; RE_MUL_CX; RE_MUL_II; GSYM CX_POW; IM_MUL_CX; IM_DIV_CX;
    IM_CNJ; IM_CX; real_div] THEN REAL_ARITH_TAC);;

let KM_MIXED_NORM = prove
 (`!m al b kap w z.
        norm(km_mixed m al b kap w z) =
        abs(m * Im z pow 2 / (&4 * Im w)) *
        ((kap - al * Re w) pow 2 + (al * Im w) pow 2) *
        norm(sg_mixed m al b kap w z)`,
  REWRITE_TAC[km_mixed; COMPLEX_NORM_MUL; NORM_NEG; COMPLEX_NORM_CX;
              COMPLEX_NORM_POW; SG_MIXED_NORM_LEMMA; RE_CNJ; IM_CNJ] THEN
  ASM_REAL_ARITH_TAC);;

let KM_MIXED_BOUND_LEMMA = prove
 (`!x y. &0 <= x ==> x / pi * exp(--(x + y)) <= exp(--(x / &2 + y))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `--(x + y) = --(x / &2) + --(x / &2 + y)` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_EXP_ADD; REAL_MUL_ASSOC] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
  MP_TAC(SPECL [`1`; `x / &2`] REAL_POW_EXP_BOUND) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_1] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MATCH_MP_TAC(REAL_ARITH `a <= b ==> b <= &1 ==> a <= &1`) THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_EXP_POS_LE; real_div] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
  MP_TAC PI_APPROX_32 THEN REAL_ARITH_TAC);;

let SG_MIXED_EXPONENT_POS = prove
 (`!m al kap w z.
        &0 < m /\ &0 < Im w
        ==> &0 <= pi * m * Im z pow 2 / (&4 * Im w) *
                  ((kap - al * Re w) pow 2 + (al * Im w) pow 2)`,
  ASM_SMT_TAC[REAL_LE_MUL; PI_POS_LE; REAL_LE_DIV;
    REAL_LE_POW_2]);;

let KM_MIXED_NORM_BOUND = prove
 (`!m al b kap w z.
        &0 < m /\ &0 < Im w
        ==> norm(km_mixed m al b kap w z) <=
            exp(--((pi * m * Im z pow 2 / (&4 * Im w) *
                    ((kap - al * Re w) pow 2 + (al * Im w) pow 2)) / &2 +
                   &2 * pi * Im w / m * (b + m / &2 * al * Re z) pow 2))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[KM_MIXED_NORM; SG_MIXED_NORM] THEN
  MP_TAC(SPEC_ALL SG_MIXED_EXPONENT_POS) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `abs(m * Im z pow 2 / (&4 * Im w)) = m * Im z pow 2 / (&4 * Im w)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_DIV;
     REAL_LE_POW_2];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o
    SPEC `&2 * pi * Im w / m * (b + m / &2 * al * Re z) pow 2` o
    MATCH_MP KM_MIXED_BOUND_LEMMA) THEN
  MATCH_MP_TAC(REAL_ARITH `a = b ==> b <= c ==> a <= c`) THEN
  MP_TAC PI_NZ THEN CONV_TAC REAL_FIELD);;

let SG_MIXED_GAUSSIAN_SUMMABLE = prove
 (`!m al0 sa b0 sb k0 sk w z (f:int#int#int->complex).
        &0 < m /\ ~(sa = &0) /\ ~(sb = &0) /\ ~(sk = &0) /\
        &0 < Im w /\ &0 < Im z /\
        (!i j n. norm(f(i,j,n)) <=
                 exp(--((pi * m * Im z pow 2 / (&4 * Im w) *
                         (((k0 + sk * real_of_int n) -
                           (al0 + sa * real_of_int i) * Re w) pow 2 +
                          ((al0 + sa * real_of_int i) * Im w) pow 2)) / &2 +
                        &2 * pi * Im w / m *
                        ((b0 + sb * real_of_int j) +
                         m / &2 * (al0 + sa * real_of_int i) * Re z) pow 2)))
        ==> family_summable (:int#int#int) f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`f:int#int#int->complex`; `(:int#int#int)`; `&1`;
    `pi * m * Im z pow 2 * Im w * sa pow 2 / &8`;
    `&2 * pi * Im w * sb pow 2 / m`;
    `pi * m * Im z pow 2 * sk pow 2 / (&8 * Im w)`;
    `(al0:real) / sa`;
    `\i. (b0 + m / &2 * (al0 + sa * real_of_int i) * Re z) / sb`;
    `\(i:int) (j:int). (k0 - (al0 + sa * real_of_int i) * Re w) / sk`]
   FAMILY_SUMMABLE_GAUSSIAN_INT_TRIPLES) THEN
  REWRITE_TAC[IN_UNIV; REAL_POS; REAL_MUL_LID] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LT_MUL; PI_POS; REAL_LT_POW_2];
    ASM_SMT_TAC[REAL_LT_MUL; PI_POS; REAL_LT_DIV; REAL_LT_POW_2];
    ASM_SMT_TAC[REAL_LT_MUL; PI_POS; REAL_LT_DIV; REAL_LT_POW_2];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:int`; `j:int`; `k:int`]) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  UNDISCH_TAC `~(sa = &0)` THEN UNDISCH_TAC `~(sb = &0)` THEN
  UNDISCH_TAC `~(sk = &0)` THEN CONV_TAC REAL_FIELD);;

let KM_MIXED_SUMMABLE = prove
 (`!m al0 sa b0 sb k0 sk w z (c:int#int#int->complex).
        &0 < m /\ ~(sa = &0) /\ ~(sb = &0) /\ ~(sk = &0) /\
        (!q. norm(c q) <= &1) /\
        w IN upper_halfplane /\ z IN upper_halfplane
        ==> family_summable (:int#int#int)
              (\(i,j,n). c(i,j,n) *
                         km_mixed m (al0 + sa * real_of_int i)
                                    (b0 + sb * real_of_int j)
                                    (k0 + sk * real_of_int n) w z)`,
  REWRITE_TAC[upper_halfplane; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(SPECL
   [`m:real`; `al0:real`; `sa:real`; `b0:real`; `sb:real`; `k0:real`;
    `sk:real`; `w:complex`; `z:complex`] SG_MIXED_GAUSSIAN_SUMMABLE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_MUL] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
  ASM_SIMP_TAC[REAL_LE_MUL2; NORM_POS_LE; KM_MIXED_NORM_BOUND]);;
