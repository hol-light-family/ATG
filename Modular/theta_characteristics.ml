(* ========================================================================= *)
(* Theta series of one variable with characteristics and a polynomial        *)
(* weight, and their inversion formula.                                      *)
(*                                                                           *)
(* For t in the upper half-plane, complex numbers s and w and a natural      *)
(* number p let                                                              *)
(*                                                                           *)
(*   S_p = the sum over all integers n of                                    *)
(*         (n + s)^p exp(pi i t (n + s)^2 + 2 pi i (n + s) w),               *)
(*   E_p = the sum over all integers k of                                    *)
(*         (k - w)^p exp(2 pi i k s - pi i (w - k)^2 / t),                   *)
(*                                                                           *)
(* sums of families over (:int) in the sense of Multivariate/family_sums.ml. *)
(* S_0 is, up to the factor exp(pi i t s^2 + 2 pi i s w), the function       *)
(* jacobi_theta2 (w + s t) t of FLT/mg_theta2.ml: the theta series with      *)
(* the characteristic s and the argument w. No new constant is defined.      *)
(*                                                                           *)
(* Main theorems (&0 < Im t throughout; (-i t)^(-1/2) is                     *)
(* inv(csqrt(--ii * t)), the principal root):                                *)
(*   THETA_CHAR_SUMMABLE, THETA_CHAR_DUAL_SUMMABLE: the two families are     *)
(*     summable, for all complex s, w and all p.                             *)
(*   THETA_CHAR_INVERSION:    S_0 = (-i t)^(-1/2) E_0.                       *)
(*   THCH_INVERSION_1:        S_1 = (-i t)^(-1/2) E_1 / t.                   *)
(*   THCH_INVERSION_2:        S_2 = (-i t)^(-1/2) *                          *)
(*                                  (E_2 / t^2 + i / (2 pi t) E_0).          *)
(*     On the right-hand sides the terms have the weights 1, (k - w) / t     *)
(*     and (k - w)^2 / t^2 + i / (2 pi t):                                   *)
(*     the polynomial factors of the Fourier transforms of                   *)
(*     x^p exp(pi i t x^2) for p = 0, 1, 2. For w = 0 and s = r / N the      *)
(*     first formula is, when its right-hand side is grouped by the residue  *)
(*     classes of k modulo N, the inversion formula for the theta series of  *)
(*     a residue class (THETA_CLASS_INVERSION of Modular/theta_classes.ml).  *)
(*   THCH_INVERSION_WEIGHT (with THCH_WEIGHT_SUMMABLE and                    *)
(*   THCH_DUAL_WEIGHT_SUMMABLE): the same for the weight                     *)
(*     a0 + a1 (n + s) + a2 (n + s)^2 with complex coefficients; on the      *)
(*     right-hand side the weight is                                         *)
(*     a0 + a1 (k - w) / t + a2 ((k - w)^2 / t^2 + i / (2 pi t)).            *)
(*   THETA_CHAR_INVERSION_REAL (with THETA_CHAR_REAL_SUMMABLE and            *)
(*   THETA_CHAR_REAL_DUAL_SUMMABLE): the case t = i T with T > 0 and real s, *)
(*     w, c0, c1, c2, in real terms:                                         *)
(*       sum_n (c0 + c1 (n + s) + c2 (n + s)^2) exp(-pi T (n + s)^2)         *)
(*             exp(2 pi i (n + s) w)                                         *)
(*       = T^(-1/2) *                                                        *)
(*         sum_k (c0 + c2 (1 / (2 pi T) - (k - w)^2 / T^2)                   *)
(*                - i c1 (k - w) / T)                                        *)
(*               exp(-pi (k - w)^2 / T) exp(2 pi i k s).                     *)
(*     For c1 = c2 = 0 this is the Poisson summation formula for a shifted   *)
(*     Gaussian with a character.                                            *)
(*   THETA_CHAR_DERIVATIVE, THETA_CHAR_DUAL_DERIVATIVE_0,                    *)
(*   THETA_CHAR_DUAL_DERIVATIVE: as functions of w the sums have the         *)
(*     complex derivatives, taken term by term,                              *)
(*       S_p' = 2 pi i S_(p+1),   E_0' = (2 pi i / t) E_1,                   *)
(*       E_(p+1)' = (2 pi i / t) E_(p+2) - (p + 1) E_p                       *)
(*     (THCH_DUAL_DERIVATIVE: E_p' = (2 pi i / t) E_(p+1) - p E_(p-1) for    *)
(*     all p, where the last term is absent for p = 0).                      *)
(*                                                                           *)
(* General lemmas on the way:                                                *)
(*   THCH_TERM_BOUND, THCH_POLY_SUMMABLE: the terms                          *)
(*     (n + c)^p exp(2 pi i n z + pi i n^2 t) of a theta series with a       *)
(*     polynomial weight are bounded by a multiple of                        *)
(*     exp(2 pi B |n| - pi Im(t) n^2), uniformly for bounded c and Im z, and *)
(*     form a summable family.                                               *)
(*   THCH_FAMILY_DERIVATIVE: a family of the form                            *)
(*     e(w) (n + c(w))^p exp(2 pi i n z(w) + pi i n^2 t) with entire         *)
(*     functions e, c, z can be differentiated term by term in w, provided   *)
(*     the family of the derivatives is summable at every point.             *)
(*   THCH_LINCOMB: the sum of a linear combination of three summable         *)
(*     complex families.                                                     *)
(*                                                                           *)
(* Method. With z = w + s t the exponent of the term of S_0 is               *)
(* (pi i t s^2 + 2 pi i s w) + 2 pi i n z + pi i n^2 t, and the exponent of  *)
(* the term of E_0 is -pi i w^2 / t + 2 pi i k (s + w / t) - pi i k^2 / t,   *)
(* so that both sums are an exponential factor times a value of              *)
(* jacobi_theta2, and THETA_CHAR_INVERSION is                                *)
(* JACOBI_THETA2_FUNCTIONAL_EQUATION at z, since z / t = s + w / t and       *)
(* pi i t s^2 + 2 pi i s w - pi i z^2 / t = -pi i w^2 / t. In the same way   *)
(* the terms of S_p and E_p are polynomial weights times terms of theta      *)
(* series, which gives the summability and, by                               *)
(* HAS_COMPLEX_DERIVATIVE_FAMILY_SUM of Modular/weierstrass.ml with a        *)
(* Gaussian majorant on a closed disc, the derivatives term by term. The     *)
(* derivative of both sides of the formula for S_0 with respect to w is the  *)
(* formula for S_1, and the derivative of that one is the formula for S_2    *)
(* (a function has one complex derivative at a point). The real case is the  *)
(* combination with the coefficients c0, c1, c2 at t = i T, where            *)
(* (-i t)^(-1/2) = T^(-1/2), 1 / t = -i / T and i / (2 pi t) = 1 / (2 pi T). *)
(*                                                                           *)
(* Sources: D. Mumford, Tata Lectures on Theta I, chapter I, for the theta   *)
(* function of two variables, its functional equation and the theta          *)
(* functions with characteristics; G. Shimura, On modular forms of half      *)
(* integral weight (Annals of Mathematics 97, 1973), for the inversion of    *)
(* theta series on residue classes with the weights 1 and n; R. E.           *)
(* Borcherds, Automorphic forms with singularities on Grassmannians          *)
(* (Inventiones Mathematicae 132, 1998), for the Fourier transform of a      *)
(* polynomial times a Gaussian in any number of variables, of which the      *)
(* weights above are the case of one variable and degree at most 2.          *)
(* ========================================================================= *)
(* Pruned for this repository: 30 of the 32 theorems of this file are kept.  *)

needs "FLT/mg_theta2.ml";;
needs "Modular/weierstrass.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The terms of a theta series with a polynomial weight: a bound that is     *)
(* uniform for bounded c and Im z (from x <= exp x, so that                  *)
(* (|n| + K)^p <= exp(p (|n| + K))), and summability.                        *)
(* ------------------------------------------------------------------------- *)

let THCH_TERM_BOUND = prove
 (`!n c z t p K Bv c0.
        norm c <= K /\ abs(Im z) <= Bv /\ c0 <= Im t
        ==> norm((Cx(real_of_int n) + c) pow p *
                 cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int n) * z +
                      Cx pi * ii * Cx(real_of_int n) pow 2 * t)) <=
            exp(&p * K) *
            exp(&2 * pi * (Bv + &p / (&2 * pi)) * abs(real_of_int n) -
                pi * c0 * real_of_int n pow 2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `exp(&p * K) *
    exp(&2 * pi * (Bv + &p / (&2 * pi)) * abs(real_of_int n) -
        pi * c0 * real_of_int n pow 2) =
    exp(abs(real_of_int n) + K) pow p *
    exp(&2 * pi * Bv * abs(real_of_int n) - pi * c0 * real_of_int n pow 2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_EXP_N; GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN
    MP_TAC PI_POS THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_SMT_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW; REAL_LE_MUL2; NORM_POS_LE;
    REAL_POW_LE2; NORM_TRIANGLE; COMPLEX_NORM_CX; REAL_EXP_LE_X;
    JACOBI_THETA2_TERM_BOUND]);;

let THCH_MAJORANT_SUMMABLE = prove
 (`!B Bv c. &0 < c
            ==> family_summable (:int)
                  (\n. lift(B * exp(&2 * pi * Bv * abs(real_of_int n) -
                                    pi * c * real_of_int n pow 2)))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LIFT_CMUL; FAMILY_SUMMABLE_CMUL;
    FAMILY_SUMMABLE_GAUSSIAN_MAJORANT]);;

let THCH_POLY_SUMMABLE = prove
 (`!c z t p.
        &0 < Im t
        ==> family_summable (:int)
              (\n. (Cx(real_of_int n) + c) pow p *
                   cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int n) * z +
                        Cx pi * ii * Cx(real_of_int n) pow 2 * t))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUMMABLE_COMPARISON THEN
  EXISTS_TAC
   `\n. exp(&p * norm(c:complex)) *
        exp(&2 * pi * (abs(Im z) + &p / (&2 * pi)) * abs(real_of_int n) -
            pi * Im t * real_of_int n pow 2)` THEN
  ASM_SIMP_TAC[THCH_MAJORANT_SUMMABLE; THCH_TERM_BOUND; REAL_LE_REFL]);;

(* ------------------------------------------------------------------------- *)
(* The exponentials of the two families as terms of theta series, and the    *)
(* summability of the families.                                              *)
(* ------------------------------------------------------------------------- *)

let THCH_TERM = prove
 (`!t s w x.
        cexp(Cx pi * ii * t * (x + s) pow 2 +
             Cx(&2) * Cx pi * ii * (x + s) * w) =
        cexp(Cx pi * ii * t * s pow 2 + Cx(&2) * Cx pi * ii * s * w) *
        cexp(Cx(&2) * Cx pi * ii * x * (w + s * t) +
             Cx pi * ii * x pow 2 * t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM CEXP_ADD] THEN AP_TERM_TAC THEN
  CONV_TAC COMPLEX_RING);;

let THCH_DUAL_TERM = prove
 (`!t s w x.
        ~(t = Cx(&0))
        ==> cexp(Cx(&2) * Cx pi * ii * x * s -
                 Cx pi * ii * (w - x) pow 2 / t) =
            cexp(--(Cx pi * ii * w pow 2 / t)) *
            cexp(Cx(&2) * Cx pi * ii * x * (s + w / t) +
                 Cx pi * ii * x pow 2 * --inv t)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM CEXP_ADD] THEN AP_TERM_TAC THEN
  POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_FIELD);;

let THETA_CHAR_SUMMABLE = prove
 (`!t s w p.
        &0 < Im t
        ==> family_summable (:int)
              (\n. (Cx(real_of_int n) + s) pow p *
                   cexp(Cx pi * ii * t * (Cx(real_of_int n) + s) pow 2 +
                        Cx(&2) * Cx pi * ii * (Cx(real_of_int n) + s) * w))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[THCH_TERM] THEN
  ONCE_REWRITE_TAC[COMPLEX_RING
   `a * b * c:complex = b * a * c`] THEN
  ASM_SIMP_TAC[FAMILY_SUMMABLE_COMPLEX_LMUL; THCH_POLY_SUMMABLE]);;

let THETA_CHAR_DUAL_SUMMABLE = prove
 (`!t s w p.
        &0 < Im t
        ==> family_summable (:int)
              (\k. (Cx(real_of_int k) - w) pow p *
                   cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int k) * s -
                        Cx pi * ii * (w - Cx(real_of_int k)) pow 2 / t))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP UPPER_HALF_NZ) THEN
  ASM_SIMP_TAC[THCH_DUAL_TERM] THEN
  ONCE_REWRITE_TAC[COMPLEX_RING
   `a * b * c:complex = b * a * c`] THEN
  ASM_SIMP_TAC[FAMILY_SUMMABLE_COMPLEX_LMUL; complex_sub; THCH_POLY_SUMMABLE;
    IM_NEG; REAL_NEG_GT0; IM_COMPLEX_INV_LT_0]);;

let THCH_SUMMABLE_FORMS = prove
 (`!t s w.
        &0 < Im t
        ==> family_summable (:int)
              (\n. cexp(Cx pi * ii * t * (Cx(real_of_int n) + s) pow 2 +
                        Cx(&2) * Cx pi * ii * (Cx(real_of_int n) + s) * w)) /\
            family_summable (:int)
              (\n. (Cx(real_of_int n) + s) *
                   cexp(Cx pi * ii * t * (Cx(real_of_int n) + s) pow 2 +
                        Cx(&2) * Cx pi * ii * (Cx(real_of_int n) + s) * w)) /\
            family_summable (:int)
              (\k. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int k) * s -
                        Cx pi * ii * (w - Cx(real_of_int k)) pow 2 / t)) /\
            family_summable (:int)
              (\k. (Cx(real_of_int k) - w) *
                   cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int k) * s -
                        Cx pi * ii * (w - Cx(real_of_int k)) pow 2 / t))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [MP_TAC(SPECL [`t:complex`; `s:complex`; `w:complex`; `0`]
      THETA_CHAR_SUMMABLE);
    MP_TAC(SPECL [`t:complex`; `s:complex`; `w:complex`; `1`]
      THETA_CHAR_SUMMABLE);
    MP_TAC(SPECL [`t:complex`; `s:complex`; `w:complex`; `0`]
      THETA_CHAR_DUAL_SUMMABLE);
    MP_TAC(SPECL [`t:complex`; `s:complex`; `w:complex`; `1`]
      THETA_CHAR_DUAL_SUMMABLE)] THEN
  ASM_REWRITE_TAC[complex_pow; COMPLEX_POW_1; COMPLEX_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* Differentiation term by term of a family                                  *)
(*   e(w) (n + c(w))^p exp(2 pi i n z(w) + pi i n^2 t)                       *)
(* with entire functions e, c, z: on a closed disc the three functions are   *)
(* bounded, so that the family has a summable Gaussian majorant there.       *)
(* ------------------------------------------------------------------------- *)

let THCH_BOUNDED_CBALL = prove
 (`!g w0 d. g holomorphic_on (:complex)
            ==> ?B. !w. w IN cball(w0,d)
                        ==> norm((g:complex->complex) w) <= B`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`g:complex->complex`; `cball(w0:complex,d)`]
    COMPACT_CONTINUOUS_IMAGE) THEN
  REWRITE_TAC[COMPACT_CBALL] THEN ANTS_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:complex)` THEN
    ASM_SIMP_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON; SUBSET_UNIV];
    DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
    REWRITE_TAC[bounded; FORALL_IN_IMAGE]]);;

let THCH_INT_SEG_EXHAUSTS = prove
 (`!t:int->bool.
        FINITE t
        ==> ?N. !n. N <= n ==> t SUBSET {k | -- &n <= k /\ k <= &n}`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`\n:int. num_of_int(abs n)`; `t:int->bool`]
    UPPER_BOUND_FINITE_SET) THEN
  ASM_SMT_TAC[]);;

let THCH_FAMILY_DERIVATIVE = prove
 (`!e c z t p f f'.
        &0 < Im t /\
        e holomorphic_on (:complex) /\ c holomorphic_on (:complex) /\
        z holomorphic_on (:complex) /\
        (!n w. f n w =
               e w * (Cx(real_of_int n) + c w) pow p *
               cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int n) * z w +
                    Cx pi * ii * Cx(real_of_int n) pow 2 * t)) /\
        (!n w. (f n has_complex_derivative f' n w) (at w)) /\
        (!w. family_summable (:int) (\n. f' n w))
        ==> !w. ((\w. family_sum (:int) (\n. f n w)) has_complex_derivative
                 family_sum (:int) (\n. f' n w)) (at w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`f:int->complex->complex`; `f':int->complex->complex`; `(:complex)`;
    `(:int)`; `\n:num. {k:int | -- &n <= k /\ k <= &n}`]
   HAS_COMPLEX_DERIVATIVE_FAMILY_SUM) THEN
  REWRITE_TAC[OPEN_UNIV; IN_UNIV; SUBSET_UNIV; FINITE_INT_SEG] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[THCH_INT_SEG_EXHAUSTS] THEN
  X_GEN_TAC `w0:complex` THEN
  MP_TAC(ISPECL [`e:complex->complex`; `w0:complex`; `&1`]
    THCH_BOUNDED_CBALL) THEN
  MP_TAC(ISPECL [`c:complex->complex`; `w0:complex`; `&1`]
    THCH_BOUNDED_CBALL) THEN
  MP_TAC(ISPECL [`z:complex->complex`; `w0:complex`; `&1`]
    THCH_BOUNDED_CBALL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `Bv:real`) THEN
  DISCH_THEN(X_CHOOSE_TAC `K:real`) THEN
  DISCH_THEN(X_CHOOSE_TAC `Be:real`) THEN
  EXISTS_TAC `&1` THEN
  EXISTS_TAC
   `\n. (Be * exp(&p * K)) *
        exp(&2 * pi * (Bv + &p / (&2 * pi)) * abs(real_of_int n) -
            pi * Im t * real_of_int n pow 2)` THEN
  ASM_SIMP_TAC[REAL_LT_01; THCH_MAJORANT_SUMMABLE] THEN
  MAP_EVERY X_GEN_TAC [`n:int`; `w:complex`] THEN DISCH_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; GSYM REAL_MUL_ASSOC] THEN
  ASM_SMT_TAC[REAL_LE_MUL2; COMPLEX_NORM_MUL; THCH_TERM_BOUND;
    COMPLEX_NORM_GE_RE_IM]);;

(* ------------------------------------------------------------------------- *)
(* The derivatives of the two sums with respect to w.                        *)
(* ------------------------------------------------------------------------- *)

let THETA_CHAR_DERIVATIVE = prove
 (`!t s w p.
        &0 < Im t
        ==> ((\w. family_sum (:int)
                   (\n. (Cx(real_of_int n) + s) pow p *
                        cexp(Cx pi * ii * t * (Cx(real_of_int n) + s) pow 2 +
                             Cx(&2) * Cx pi * ii *
                             (Cx(real_of_int n) + s) * w)))
             has_complex_derivative
             Cx(&2) * Cx pi * ii *
             family_sum (:int)
               (\n. (Cx(real_of_int n) + s) pow (p + 1) *
                    cexp(Cx pi * ii * t * (Cx(real_of_int n) + s) pow 2 +
                         Cx(&2) * Cx pi * ii *
                         (Cx(real_of_int n) + s) * w))) (at w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\w:complex. cexp(Cx pi * ii * t * s pow 2 +
                      Cx(&2) * Cx pi * ii * s * w)`;
    `\w:complex. s:complex`; `\w:complex. w + s * t`; `t:complex`; `p:num`;
    `\n w. (Cx(real_of_int n) + s) pow p *
           cexp(Cx pi * ii * t * (Cx(real_of_int n) + s) pow 2 +
                Cx(&2) * Cx pi * ii * (Cx(real_of_int n) + s) * w)`;
    `\n w. (Cx(&2) * Cx pi * ii) *
           (Cx(real_of_int n) + s) pow (p + 1) *
           cexp(Cx pi * ii * t * (Cx(real_of_int n) + s) pow 2 +
                Cx(&2) * Cx pi * ii * (Cx(real_of_int n) + s) * w)`]
   THCH_FAMILY_DERIVATIVE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [HOLOMORPHIC_ARITH_TAC;
      HOLOMORPHIC_ARITH_TAC;
      HOLOMORPHIC_ARITH_TAC;
      REPEAT GEN_TAC THEN REWRITE_TAC[THCH_TERM] THEN
      CONV_TAC COMPLEX_RING;
      REPEAT GEN_TAC THEN COMPLEX_DIFF_TAC THEN
      REWRITE_TAC[GSYM ADD1; complex_pow] THEN CONV_TAC COMPLEX_RING;
      ASM_SIMP_TAC[FAMILY_SUMMABLE_COMPLEX_LMUL; THETA_CHAR_SUMMABLE]];
    ASM_SIMP_TAC[FAMILY_SUM_COMPLEX_LMUL; THETA_CHAR_SUMMABLE;
                 GSYM COMPLEX_MUL_ASSOC]]);;

let THCH_DUAL_DERIVATIVE = prove
 (`!t s w p.
        &0 < Im t
        ==> ((\w. family_sum (:int)
                   (\k. (Cx(real_of_int k) - w) pow p *
                        cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int k) * s -
                             Cx pi * ii * (w - Cx(real_of_int k)) pow 2 / t)))
             has_complex_derivative
             Cx(&2) * Cx pi * ii / t *
             family_sum (:int)
               (\k. (Cx(real_of_int k) - w) pow (p + 1) *
                    cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int k) * s -
                         Cx pi * ii * (w - Cx(real_of_int k)) pow 2 / t)) -
             Cx(&p) *
             family_sum (:int)
               (\k. (Cx(real_of_int k) - w) pow (p - 1) *
                    cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int k) * s -
                         Cx pi * ii * (w - Cx(real_of_int k)) pow 2 / t)))
            (at w)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP UPPER_HALF_NZ) THEN
  MP_TAC(ISPECL
   [`\w:complex. cexp(--(Cx pi * ii * w pow 2 / t))`;
    `\w:complex. --w`; `\w:complex. s + w / t`; `--inv t:complex`; `p:num`;
    `\k w. (Cx(real_of_int k) - w) pow p *
           cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int k) * s -
                Cx pi * ii * (w - Cx(real_of_int k)) pow 2 / t)`;
    `\k w. (Cx(&2) * Cx pi * ii / t) *
           (Cx(real_of_int k) - w) pow (p + 1) *
           cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int k) * s -
                Cx pi * ii * (w - Cx(real_of_int k)) pow 2 / t) -
           Cx(&p) *
           (Cx(real_of_int k) - w) pow (p - 1) *
           cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int k) * s -
                Cx pi * ii * (w - Cx(real_of_int k)) pow 2 / t)`]
   THCH_FAMILY_DERIVATIVE) THEN
  ASM_REWRITE_TAC[IM_NEG; REAL_NEG_GT0; IM_COMPLEX_INV_LT_0] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[complex_div] THEN HOLOMORPHIC_ARITH_TAC;
      HOLOMORPHIC_ARITH_TAC;
      REWRITE_TAC[complex_div] THEN HOLOMORPHIC_ARITH_TAC;
      REPEAT GEN_TAC THEN ASM_SIMP_TAC[THCH_DUAL_TERM; complex_sub] THEN
      CONV_TAC COMPLEX_RING;
      REPEAT GEN_TAC THEN COMPLEX_DIFF_TAC THEN
      UNDISCH_TAC `~(t = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      ASM_SIMP_TAC[FAMILY_SUMMABLE_SUB; FAMILY_SUMMABLE_COMPLEX_LMUL;
                   THETA_CHAR_DUAL_SUMMABLE]];
    ASM_SIMP_TAC[FAMILY_SUM_SUB; FAMILY_SUMMABLE_COMPLEX_LMUL;
                 FAMILY_SUM_COMPLEX_LMUL; THETA_CHAR_DUAL_SUMMABLE;
                 GSYM COMPLEX_MUL_ASSOC]]);;

let THETA_CHAR_DUAL_DERIVATIVE_0 = prove
 (`!t s w.
        &0 < Im t
        ==> ((\w. family_sum (:int)
                   (\k. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int k) * s -
                             Cx pi * ii * (w - Cx(real_of_int k)) pow 2 / t)))
             has_complex_derivative
             Cx(&2) * Cx pi * ii / t *
             family_sum (:int)
               (\k. (Cx(real_of_int k) - w) *
                    cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int k) * s -
                         Cx pi * ii * (w - Cx(real_of_int k)) pow 2 / t)))
            (at w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`t:complex`; `s:complex`; `w:complex`; `0`]
    THCH_DUAL_DERIVATIVE) THEN
  ASM_REWRITE_TAC[complex_pow; ADD_CLAUSES; COMPLEX_POW_1; COMPLEX_MUL_LID;
                  COMPLEX_MUL_LZERO; COMPLEX_SUB_RZERO]);;

let THETA_CHAR_DUAL_DERIVATIVE = prove
 (`!t s w p.
        &0 < Im t
        ==> ((\w. family_sum (:int)
                   (\k. (Cx(real_of_int k) - w) pow (p + 1) *
                        cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int k) * s -
                             Cx pi * ii * (w - Cx(real_of_int k)) pow 2 / t)))
             has_complex_derivative
             Cx(&2) * Cx pi * ii / t *
             family_sum (:int)
               (\k. (Cx(real_of_int k) - w) pow (p + 2) *
                    cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int k) * s -
                         Cx pi * ii * (w - Cx(real_of_int k)) pow 2 / t)) -
             Cx(&(p + 1)) *
             family_sum (:int)
               (\k. (Cx(real_of_int k) - w) pow p *
                    cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int k) * s -
                         Cx pi * ii * (w - Cx(real_of_int k)) pow 2 / t)))
            (at w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`t:complex`; `s:complex`; `w:complex`; `p + 1`]
    THCH_DUAL_DERIVATIVE) THEN
  ASM_REWRITE_TAC[ADD_SUB; ARITH_RULE `(p + 1) + 1 = p + 2`]);;

(* ------------------------------------------------------------------------- *)
(* The inversion formula without a weight: the functional equation of        *)
(* jacobi_theta2 at the argument w + s t.                                    *)
(* ------------------------------------------------------------------------- *)

let THETA_CHAR_INVERSION = prove
 (`!t s w.
        &0 < Im t
        ==> family_sum (:int)
              (\n. cexp(Cx pi * ii * t * (Cx(real_of_int n) + s) pow 2 +
                        Cx(&2) * Cx pi * ii * (Cx(real_of_int n) + s) * w)) =
            inv(csqrt(--ii * t)) *
            family_sum (:int)
              (\k. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int k) * s -
                        Cx pi * ii * (w - Cx(real_of_int k)) pow 2 / t))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP UPPER_HALF_NZ) THEN
  ASM_SIMP_TAC[THCH_TERM; THCH_DUAL_TERM; FAMILY_SUM_COMPLEX_LMUL;
    FAMILY_SUMMABLE_JACOBI_THETA2; IM_NEG; REAL_NEG_GT0; IM_COMPLEX_INV_LT_0;
    GSYM jacobi_theta2] THEN
  ASM_SIMP_TAC[JACOBI_THETA2_FUNCTIONAL_EQUATION] THEN
  SUBGOAL_THEN `(w + s * t) / t:complex = s + w / t` SUBST1_TAC THENL
   [UNDISCH_TAC `~(t = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_RING
   `a * b * c * d:complex = b * a' * d <=>
    (a * c) * (b * d) = a' * b * d`] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[GSYM CEXP_ADD] THEN
  AP_TERM_TAC THEN UNDISCH_TAC `~(t = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The formulas for the weights n + s and (n + s)^2, with the right-hand     *)
(* sides in terms of the sums E_0, E_1, E_2: the derivative with respect to  *)
(* w of the formula without a weight, and the derivative of the result.      *)
(* ------------------------------------------------------------------------- *)

let THCH_INVERSION_1 = prove
 (`!t s w.
        &0 < Im t
        ==> family_sum (:int)
              (\n. (Cx(real_of_int n) + s) *
                   cexp(Cx pi * ii * t * (Cx(real_of_int n) + s) pow 2 +
                        Cx(&2) * Cx pi * ii * (Cx(real_of_int n) + s) * w)) =
            inv(csqrt(--ii * t)) *
            family_sum (:int)
              (\k. (Cx(real_of_int k) - w) *
                   cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int k) * s -
                        Cx pi * ii * (w - Cx(real_of_int k)) pow 2 / t)) / t`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP UPPER_HALF_NZ) THEN
  MATCH_MP_TAC(COMPLEX_FIELD
   `~(t = Cx(&0)) /\ ~(Cx pi = Cx(&0)) /\ ii pow 2 = --Cx(&1) /\
    Cx(&2) * Cx pi * ii * a = c * Cx(&2) * Cx pi * ii / t * b
    ==> a = c * b / t`) THEN
  ASM_REWRITE_TAC[CX_INJ; PI_NZ; COMPLEX_POW_II_2] THEN
  MATCH_MP_TAC COMPLEX_DERIVATIVE_UNIQUE_AT THEN
  EXISTS_TAC
   `\w. family_sum (:int)
          (\n. cexp(Cx pi * ii * t * (Cx(real_of_int n) + s) pow 2 +
                    Cx(&2) * Cx pi * ii * (Cx(real_of_int n) + s) * w))` THEN
  EXISTS_TAC `w:complex` THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`t:complex`; `s:complex`; `w:complex`; `0`]
      THETA_CHAR_DERIVATIVE) THEN
    ASM_REWRITE_TAC[complex_pow; ADD_CLAUSES; COMPLEX_POW_1;
                    COMPLEX_MUL_LID];
    ASM_SIMP_TAC[THETA_CHAR_INVERSION;
      HAS_COMPLEX_DERIVATIVE_LMUL_AT; THETA_CHAR_DUAL_DERIVATIVE_0]]);;

let THCH_INVERSION_2 = prove
 (`!t s w.
        &0 < Im t
        ==> family_sum (:int)
              (\n. (Cx(real_of_int n) + s) pow 2 *
                   cexp(Cx pi * ii * t * (Cx(real_of_int n) + s) pow 2 +
                        Cx(&2) * Cx pi * ii * (Cx(real_of_int n) + s) * w)) =
            inv(csqrt(--ii * t)) *
            (family_sum (:int)
              (\k. (Cx(real_of_int k) - w) pow 2 *
                   cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int k) * s -
                        Cx pi * ii * (w - Cx(real_of_int k)) pow 2 / t)) /
             t pow 2 +
             ii / (Cx(&2) * Cx pi * t) *
             family_sum (:int)
              (\k. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int k) * s -
                        Cx pi * ii * (w - Cx(real_of_int k)) pow 2 / t)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP UPPER_HALF_NZ) THEN
  MATCH_MP_TAC(COMPLEX_FIELD
   `~(t = Cx(&0)) /\ ~(Cx pi = Cx(&0)) /\ ii pow 2 = --Cx(&1) /\
    Cx(&2) * Cx pi * ii * a =
    (c * inv t) * (Cx(&2) * Cx pi * ii / t * b2 - Cx(&1) * b0)
    ==> a = c * (b2 / t pow 2 + ii / (Cx(&2) * Cx pi * t) * b0)`) THEN
  ASM_REWRITE_TAC[CX_INJ; PI_NZ; COMPLEX_POW_II_2] THEN
  MATCH_MP_TAC COMPLEX_DERIVATIVE_UNIQUE_AT THEN
  EXISTS_TAC
   `\w. family_sum (:int)
          (\n. (Cx(real_of_int n) + s) *
               cexp(Cx pi * ii * t * (Cx(real_of_int n) + s) pow 2 +
                    Cx(&2) * Cx pi * ii * (Cx(real_of_int n) + s) * w))` THEN
  EXISTS_TAC `w:complex` THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`t:complex`; `s:complex`; `w:complex`; `1`]
      THETA_CHAR_DERIVATIVE) THEN
    ASM_REWRITE_TAC[COMPLEX_POW_1; ARITH_RULE `1 + 1 = 2`];
    SUBGOAL_THEN
     `(\w. family_sum (:int)
            (\n. (Cx(real_of_int n) + s) *
                 cexp(Cx pi * ii * t * (Cx(real_of_int n) + s) pow 2 +
                      Cx(&2) * Cx pi * ii * (Cx(real_of_int n) + s) * w))) =
      (\w. (inv(csqrt(--ii * t)) * inv t) *
           family_sum (:int)
            (\k. (Cx(real_of_int k) - w) *
                 cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int k) * s -
                      Cx pi * ii * (w - Cx(real_of_int k)) pow 2 / t)))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[FUN_EQ_THM; THCH_INVERSION_1; complex_div] THEN
      CONV_TAC COMPLEX_RING;
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_LMUL_AT THEN
      MP_TAC(SPECL [`t:complex`; `s:complex`; `w:complex`; `0`]
        THETA_CHAR_DUAL_DERIVATIVE) THEN
      ASM_REWRITE_TAC[complex_pow; ADD_CLAUSES; COMPLEX_POW_1;
                      COMPLEX_MUL_LID]]]);;

(* ------------------------------------------------------------------------- *)
(* A polynomial weight of degree at most 2 with complex coefficients: both   *)
(* families are combinations of the families with the weights 1, x, x^2.     *)
(* ------------------------------------------------------------------------- *)

let THCH_LINCOMB = prove
 (`!s (f0:A->complex) f1 f2 a0 a1 a2.
        family_summable s f0 /\ family_summable s f1 /\ family_summable s f2
        ==> family_summable s (\x. a0 * f0 x + a1 * f1 x + a2 * f2 x) /\
            family_sum s (\x. a0 * f0 x + a1 * f1 x + a2 * f2 x) =
            a0 * family_sum s f0 + a1 * family_sum s f1 +
            a2 * family_sum s f2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(MESON[FAMILY_SUMS_SUMMABLE; FAMILY_SUM_UNIQUE]
   `((f:A->complex) family_sums l) s
    ==> family_summable s f /\ family_sum s f = l`) THEN
  ASM_SIMP_TAC[FAMILY_SUMS_ADD; FAMILY_SUMS_COMPLEX_LMUL;
               FAMILY_SUMS_FAMILY_SUM]);;

let THCH_WEIGHT_SUM = prove
 (`!t s w a0 a1 a2.
        &0 < Im t
        ==> family_summable (:int)
              (\n. (a0 + a1 * (Cx(real_of_int n) + s) +
                    a2 * (Cx(real_of_int n) + s) pow 2) *
                   cexp(Cx pi * ii * t * (Cx(real_of_int n) + s) pow 2 +
                        Cx(&2) * Cx pi * ii * (Cx(real_of_int n) + s) * w)) /\
            family_sum (:int)
              (\n. (a0 + a1 * (Cx(real_of_int n) + s) +
                    a2 * (Cx(real_of_int n) + s) pow 2) *
                   cexp(Cx pi * ii * t * (Cx(real_of_int n) + s) pow 2 +
                        Cx(&2) * Cx pi * ii * (Cx(real_of_int n) + s) * w)) =
            a0 *
            family_sum (:int)
              (\n. cexp(Cx pi * ii * t * (Cx(real_of_int n) + s) pow 2 +
                        Cx(&2) * Cx pi * ii * (Cx(real_of_int n) + s) * w)) +
            a1 *
            family_sum (:int)
              (\n. (Cx(real_of_int n) + s) *
                   cexp(Cx pi * ii * t * (Cx(real_of_int n) + s) pow 2 +
                        Cx(&2) * Cx pi * ii * (Cx(real_of_int n) + s) * w)) +
            a2 *
            family_sum (:int)
              (\n. (Cx(real_of_int n) + s) pow 2 *
                   cexp(Cx pi * ii * t * (Cx(real_of_int n) + s) pow 2 +
                        Cx(&2) * Cx pi * ii * (Cx(real_of_int n) + s) * w))`,
  ASM_SIMP_TAC[COMPLEX_RING `(a0 + a1 * x + a2 * x pow 2) * e:complex = a0 * e
    + a1 * x * e + a2 * x pow 2 * e`; THCH_LINCOMB; THCH_SUMMABLE_FORMS;
    THETA_CHAR_SUMMABLE]);;

let THCH_DUAL_WEIGHT_SUM = prove
 (`!t s w a0 a1 a2.
        &0 < Im t
        ==> family_summable (:int)
              (\k. (a0 + a1 * (Cx(real_of_int k) - w) +
                    a2 * (Cx(real_of_int k) - w) pow 2) *
                   cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int k) * s -
                        Cx pi * ii * (w - Cx(real_of_int k)) pow 2 / t)) /\
            family_sum (:int)
              (\k. (a0 + a1 * (Cx(real_of_int k) - w) +
                    a2 * (Cx(real_of_int k) - w) pow 2) *
                   cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int k) * s -
                        Cx pi * ii * (w - Cx(real_of_int k)) pow 2 / t)) =
            a0 *
            family_sum (:int)
              (\k. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int k) * s -
                        Cx pi * ii * (w - Cx(real_of_int k)) pow 2 / t)) +
            a1 *
            family_sum (:int)
              (\k. (Cx(real_of_int k) - w) *
                   cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int k) * s -
                        Cx pi * ii * (w - Cx(real_of_int k)) pow 2 / t)) +
            a2 *
            family_sum (:int)
              (\k. (Cx(real_of_int k) - w) pow 2 *
                   cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int k) * s -
                        Cx pi * ii * (w - Cx(real_of_int k)) pow 2 / t))`,
  ASM_SIMP_TAC[COMPLEX_RING `(a0 + a1 * x + a2 * x pow 2) * e:complex = a0 * e
    + a1 * x * e + a2 * x pow 2 * e`; THCH_LINCOMB; THCH_SUMMABLE_FORMS;
    THETA_CHAR_DUAL_SUMMABLE]);;

let THCH_WEIGHT_SUMMABLE = prove
 (`!t s w a0 a1 a2.
        &0 < Im t
        ==> family_summable (:int)
              (\n. (a0 + a1 * (Cx(real_of_int n) + s) +
                    a2 * (Cx(real_of_int n) + s) pow 2) *
                   cexp(Cx pi * ii * t * (Cx(real_of_int n) + s) pow 2 +
                        Cx(&2) * Cx pi * ii * (Cx(real_of_int n) + s) * w))`,
  SIMP_TAC[THCH_WEIGHT_SUM]);;

let THCH_DUAL_WEIGHT = prove
 (`!t x a0 a1 a2 e.
        (a0 + a1 * x / t +
         a2 * (x pow 2 / t pow 2 + ii / (Cx(&2) * Cx pi * t))) * e =
        ((a0 + a2 * ii / (Cx(&2) * Cx pi * t)) + a1 / t * x +
         a2 / t pow 2 * x pow 2) * e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING);;

let THCH_DUAL_WEIGHT_SUMMABLE = prove
 (`!t s w a0 a1 a2.
        &0 < Im t
        ==> family_summable (:int)
              (\k. (a0 + a1 * (Cx(real_of_int k) - w) / t +
                    a2 * ((Cx(real_of_int k) - w) pow 2 / t pow 2 +
                          ii / (Cx(&2) * Cx pi * t))) *
                   cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int k) * s -
                        Cx pi * ii * (w - Cx(real_of_int k)) pow 2 / t))`,
  SIMP_TAC[THCH_DUAL_WEIGHT; THCH_DUAL_WEIGHT_SUM]);;

let THCH_INVERSION_WEIGHT = prove
 (`!t s w a0 a1 a2.
        &0 < Im t
        ==> family_sum (:int)
              (\n. (a0 + a1 * (Cx(real_of_int n) + s) +
                    a2 * (Cx(real_of_int n) + s) pow 2) *
                   cexp(Cx pi * ii * t * (Cx(real_of_int n) + s) pow 2 +
                        Cx(&2) * Cx pi * ii * (Cx(real_of_int n) + s) * w)) =
            inv(csqrt(--ii * t)) *
            family_sum (:int)
              (\k. (a0 + a1 * (Cx(real_of_int k) - w) / t +
                    a2 * ((Cx(real_of_int k) - w) pow 2 / t pow 2 +
                          ii / (Cx(&2) * Cx pi * t))) *
                   cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int k) * s -
                        Cx pi * ii * (w - Cx(real_of_int k)) pow 2 / t))`,
  ASM_SIMP_TAC[THCH_DUAL_WEIGHT; THCH_DUAL_WEIGHT_SUM; THCH_WEIGHT_SUM;
               THETA_CHAR_INVERSION; THCH_INVERSION_1; THCH_INVERSION_2] THEN
  REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The real case: t = i r with r > 0, and s, w and the coefficients of the   *)
(* weight real. The terms of the two real families are those of the complex  *)
(* families at t = ii * Cx r.                                                *)
(* ------------------------------------------------------------------------- *)

let THCH_REAL_TERM = prove
 (`!r s w c0 c1 c2 x.
        Cx((c0 + c1 * (x + s) + c2 * (x + s) pow 2) *
           exp(--(pi * r * (x + s) pow 2))) *
        cexp(Cx(&2) * Cx pi * ii * Cx((x + s) * w)) =
        (Cx c0 + Cx c1 * (Cx x + Cx s) + Cx c2 * (Cx x + Cx s) pow 2) *
        cexp(Cx pi * ii * (ii * Cx r) * (Cx x + Cx s) pow 2 +
             Cx(&2) * Cx pi * ii * (Cx x + Cx s) * Cx w)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[CX_MUL; CX_ADD; CX_POW; CX_EXP; CX_NEG;
              GSYM COMPLEX_MUL_ASSOC; GSYM CEXP_ADD] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_RING);;

let THCH_REAL_DUAL_TERM = prove
 (`!r s w c0 c1 c2 x.
        ~(r = &0)
        ==> (Cx(c0 + c2 * (inv(&2 * pi * r) - (x - w) pow 2 / r pow 2)) -
             ii * Cx(c1 * (x - w) / r)) *
            Cx(exp(--(pi * (x - w) pow 2 / r))) *
            cexp(Cx(&2) * Cx pi * ii * Cx(x * s)) =
            (Cx c0 + Cx c1 * (Cx x - Cx w) / (ii * Cx r) +
             Cx c2 * ((Cx x - Cx w) pow 2 / (ii * Cx r) pow 2 +
                      ii / (Cx(&2) * Cx pi * (ii * Cx r)))) *
            cexp(Cx(&2) * Cx pi * ii * Cx x * Cx s -
                 Cx pi * ii * (Cx w - Cx x) pow 2 / (ii * Cx r))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[CX_MUL; CX_ADD; CX_SUB; CX_POW; CX_EXP; CX_NEG; CX_DIV;
              CX_INV; GSYM CEXP_ADD] THEN
  SUBGOAL_THEN `~(Cx r = Cx(&0)) /\ ~(Cx pi = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; PI_NZ]; ALL_TAC] THEN
  STRIP_TAC THEN BINOP_TAC THENL
   [ALL_TAC; AP_TERM_TAC] THEN
  CONV_TAC COMPLEX_FIELD);;

let THETA_CHAR_REAL_SUMMABLE = prove
 (`!T s w c0 c1 c2.
        &0 < T
        ==> family_summable (:int)
              (\n. Cx((c0 + c1 * (real_of_int n + s) +
                       c2 * (real_of_int n + s) pow 2) *
                      exp(--(pi * T * (real_of_int n + s) pow 2))) *
                   cexp(Cx(&2) * Cx pi * ii * Cx((real_of_int n + s) * w)))`,
  ASM_SIMP_TAC[THCH_REAL_TERM; THCH_WEIGHT_SUMMABLE; IM_MUL_II; RE_CX]);;

let THETA_CHAR_REAL_DUAL_SUMMABLE = prove
 (`!T s w c0 c1 c2.
        &0 < T
        ==> family_summable (:int)
              (\k. (Cx(c0 + c2 * (inv(&2 * pi * T) -
                                  (real_of_int k - w) pow 2 / T pow 2)) -
                    ii * Cx(c1 * (real_of_int k - w) / T)) *
                   Cx(exp(--(pi * (real_of_int k - w) pow 2 / T))) *
                   cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int k * s)))`,
  ASM_SIMP_TAC[THCH_REAL_DUAL_TERM; REAL_LT_IMP_NZ; THCH_DUAL_WEIGHT_SUMMABLE;
               IM_MUL_II; RE_CX]);;

let THETA_CHAR_INVERSION_REAL = prove
 (`!T s w c0 c1 c2.
        &0 < T
        ==> family_sum (:int)
              (\n. Cx((c0 + c1 * (real_of_int n + s) +
                       c2 * (real_of_int n + s) pow 2) *
                      exp(--(pi * T * (real_of_int n + s) pow 2))) *
                   cexp(Cx(&2) * Cx pi * ii * Cx((real_of_int n + s) * w))) =
            Cx(inv(sqrt T)) *
            family_sum (:int)
              (\k. (Cx(c0 + c2 * (inv(&2 * pi * T) -
                                  (real_of_int k - w) pow 2 / T pow 2)) -
                    ii * Cx(c1 * (real_of_int k - w) / T)) *
                   Cx(exp(--(pi * (real_of_int k - w) pow 2 / T))) *
                   cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int k * s)))`,
  ASM_SIMP_TAC[THCH_REAL_TERM; THCH_REAL_DUAL_TERM; REAL_LT_IMP_NZ;
    THCH_INVERSION_WEIGHT; IM_MUL_II; RE_CX;
    COMPLEX_RING `--ii * ii * z = --(ii pow 2) * z`; COMPLEX_POW_II_2;
    COMPLEX_NEG_NEG; COMPLEX_MUL_LID; CSQRT_CX; REAL_LT_IMP_LE; CX_INV]);;
