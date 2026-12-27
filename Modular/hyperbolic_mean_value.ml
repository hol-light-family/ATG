(* ========================================================================= *)
(* The mean value property on the upper half-plane for a radial kernel.      *)
(*                                                                           *)
(* For two points z and w0 of the upper half-plane the number                *)
(*                                                                           *)
(*   &1 + norm(z - w0) pow 2 / (&2 * Im z * Im w0)                           *)
(*                                                                           *)
(* is the hyperbolic cosine of their hyperbolic distance (Beardon, The       *)
(* Geometry of Discrete Groups, Section 7.2), and a function of z is radial  *)
(* about w0 if it is k of this number, with k a function on [1,oo). The file *)
(* computes the integral of a radial function for the invariant area element *)
(* dx dy / y^2 of Modular/petersson.ml, and proves the mean value property:  *)
(* the integral of f times a radial function about w0 is f(w0) times the     *)
(* integral of the radial function, for every f that is H1 + cnj H2 on the   *)
(* half-plane with H1 and H2 holomorphic there (such functions are           *)
(* harmonic). This is the case of the eigenvalue 0 of Selberg's theorem that *)
(* an eigenfunction of the hyperbolic Laplace operator is an eigenfunction   *)
(* of every invariant integral operator (Iwaniec, Spectral Methods of        *)
(* Automorphic Forms, Chapter 1); here it is proved directly, in the disc    *)
(* model, from the mean value property of holomorphic functions on circles.  *)
(*                                                                           *)
(* The disc model with the centre w0 is the Cayley map of                    *)
(* Modular/modular_action.ml,                                                *)
(*                                                                           *)
(*   C(t) = (w0 - cnj w0 * t) / (Cx(&1) - t),                                *)
(*                                                                           *)
(* from the open unit disc onto the half-plane, with C(0) = w0. It turns the *)
(* radial functions about w0 into the functions of |t|, and the area element *)
(* into 4 du dv / (1 - |t|^2)^2 for t = u + i v.                             *)
(*                                                                           *)
(* Main results:                                                             *)
(*   CAYLEY_IM, CAYLEY_COSH_DIST: Im C(t) = Im(w0) (1 - |t|^2) / |1 - t|^2,  *)
(*     and the cosh of the distance from C(t) to w0 is                       *)
(*     (1 + |t|^2) / (1 - |t|^2).                                            *)
(*   HAS_ABSOLUTE_INTEGRAL_CAYLEY: h(z) / Im(z)^2 is absolutely integrable   *)
(*     over the half-plane iff 4 h(C(t)) / (1 - |t|^2)^2 is so over the      *)
(*     disc, and the integrals are equal (h with values in real^N). This is  *)
(*     the change of variables formula; HMV_CAYLEY_BIJ and                   *)
(*     HMV_CAYLEY_DERIVATIVE say that C is a bijection of the disc onto the  *)
(*     half-plane with the complex derivative (w0 - cnj w0) / (1 - t)^2.     *)
(*   HOLOMORPHIC_CIRCLE_MEAN_VALUE: for h holomorphic on the open disc of    *)
(*     radius R about z0 and 0 <= r < R, the integral of h(z0 + r e^(i t))   *)
(*     over 0 <= t <= 2 pi is 2 pi h(z0) (Cauchy's integral formula at the   *)
(*     centre). HMV_HARMONIC_CIRCLE_MEAN_VALUE: the same for H1 + cnj H2.    *)
(*   HMV_RADIAL_PLANE, HMV_RADIAL_DISC: the integral of g(|z|) over the      *)
(*     plane is 2 pi times the integral of x g(x) over x >= 0, and the same  *)
(*     over the unit disc and 0 <= x < 1 (polar coordinates: FUBINI_POLAR    *)
(*     and FUBINI_TONELLI_POLAR of Multivariate/transcendentals.ml).         *)
(*   HMV_RADIAL_SUBSTITUTION: the substitution c = (1 + x^2) / (1 - x^2)     *)
(*     between the integrals over [0,1) and over [1,oo).                     *)
(*   HYPERBOLIC_RADIAL_INTEGRAL_GEN (values in real^N) and                   *)
(*     HYPERBOLIC_RADIAL_INTEGRAL (complex values): for k continuous and     *)
(*     absolutely integrable on [1,oo), the radial function about w0 with    *)
(*     the profile k is absolutely integrable for dx dy / y^2 over the       *)
(*     half-plane, and its integral is 2 pi times the integral of k over     *)
(*     [1,oo).                                                               *)
(*   HMV_DISC_MEAN_VALUE: on the unit disc, the integral of u(t) m(|t|) is   *)
(*     u(0) times the integral of m(|t|), for u = H1 + cnj H2 with H1 and H2 *)
(*     holomorphic on the disc, when both integrands are absolutely          *)
(*     integrable.                                                           *)
(*   HYPERBOLIC_MEAN_VALUE: the mean value property on the half-plane, for   *)
(*     every profile k such that k and f k are absolutely integrable for     *)
(*     dx dy / y^2 over the half-plane.                                      *)
(* ========================================================================= *)

needs "Modular/modular_action.ml";;
needs "Algebra/matrix_modules.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The Cayley map of centre w0 on the open unit disc: the imaginary part of  *)
(* the image and the cosh of the distance from the image to w0.              *)
(* ------------------------------------------------------------------------- *)

let HMV_ONE_SUB_NZ = prove
 (`!t. norm t < &1 ==> &0 < (&1 - Re t) pow 2 + Im t pow 2`,
  ASM_SMT_TAC[REAL_LE_POW_2; REAL_POW_LT; COMPLEX_NORM_GE_RE_IM]);;

let HMV_ONE_SUB_NZ_COMPLEX = prove
 (`!t. norm t < &1 ==> ~(Cx(&1) - t = Cx(&0))`,
  ASM_SMT_TAC[COMPLEX_SUB_0; COMPLEX_NORM_CX]);;

let HMV_DISC_POS = prove
 (`!t. norm t < &1
       ==> norm t pow 2 < &1 /\ &0 < norm(Cx(&1) - t) pow 2`,
  ASM_SMT_TAC[REAL_POW_1_LT; NORM_POS_LE; REAL_POW_LT;
    COMPLEX_NORM_NZ; HMV_ONE_SUB_NZ_COMPLEX]);;

let HMV_SQNORM_SUB_CNJ = prove
 (`!w. norm(w - cnj w) pow 2 = &4 * Im w pow 2`,
  REWRITE_TAC[COMPLEX_SQNORM; RE_SUB; IM_SUB; RE_CNJ; IM_CNJ] THEN
  REAL_ARITH_TAC);;

let HMV_CAYLEY_SUB = prove
 (`!w0 t. norm t < &1
          ==> (w0 - cnj w0 * t) / (Cx(&1) - t) - w0 =
              t * (w0 - cnj w0) / (Cx(&1) - t) /\
              (w0 - cnj w0 * t) / (Cx(&1) - t) - cnj w0 =
              (w0 - cnj w0) / (Cx(&1) - t)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP HMV_ONE_SUB_NZ_COMPLEX) THEN
  CONV_TAC COMPLEX_FIELD);;

let CAYLEY_IM = prove
 (`!w0 t. norm t < &1
          ==> Im((w0 - cnj w0 * t) / (Cx(&1) - t)) =
              Im w0 * (&1 - norm t pow 2) / norm(Cx(&1) - t) pow 2`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP HMV_ONE_SUB_NZ) THEN
  REWRITE_TAC[COMPLEX_SQNORM; complex_div; complex_inv; complex_mul; RE; IM;
              RE_SUB; IM_SUB; RE_CX; IM_CX; RE_CNJ; IM_CNJ] THEN
  CONV_TAC REAL_FIELD);;

let CAYLEY_COSH_DIST = prove
 (`!w0 t. w0 IN upper_halfplane /\ norm t < &1
          ==> &1 + norm((w0 - cnj w0 * t) / (Cx(&1) - t) - w0) pow 2 /
                   (&2 * Im((w0 - cnj w0 * t) / (Cx(&1) - t)) * Im w0) =
              (&1 + norm t pow 2) / (&1 - norm t pow 2)`,
  REWRITE_TAC[IN_UPPER_HALFPLANE] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[CAYLEY_IM; HMV_CAYLEY_SUB; COMPLEX_NORM_MUL; COMPLEX_NORM_DIV;
    REAL_POW_MUL; REAL_POW_DIV; HMV_SQNORM_SUB_CNJ] THEN
  MATCH_MP_TAC(REAL_FIELD
   `&0 < y /\ n < &1 /\ &0 < d
    ==> &1 + (n * (&4 * y pow 2) / d) / (&2 * (y * (&1 - n) / d) * y) =
        (&1 + n) / (&1 - n)`) THEN
  ASM_SIMP_TAC[HMV_DISC_POS]);;

(* ------------------------------------------------------------------------- *)
(* The Cayley map is a bijection of the disc onto the half-plane, and it is  *)
(* holomorphic with the derivative (w0 - cnj w0) / (1 - t)^2.                *)
(* ------------------------------------------------------------------------- *)

let HMV_CAYLEY_BIJ = prove
 (`!w0. w0 IN upper_halfplane
        ==> IMAGE (\t. (w0 - cnj w0 * t) / (Cx(&1) - t)) (ball(Cx(&0),&1)) =
            upper_halfplane /\
            (!s t. norm s < &1 /\ norm t < &1 /\
                   (w0 - cnj w0 * s) / (Cx(&1) - s) =
                   (w0 - cnj w0 * t) / (Cx(&1) - t)
                   ==> s = t)`,
  GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; COMPLEX_IN_BALL_0] THEN
    X_GEN_TAC `z:complex` THEN EQ_TAC THENL
     [ASM_MESON_TAC[CAYLEY_DISC_IN_UPPER_HALFPLANE];
      ASM_SMT_TAC[CAYLEY_UPPER_HALFPLANE_IN_DISC]];
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(w0 - cnj w0 = Cx(&0))` MP_TAC THENL
     [ASM_SMT_TAC[COMPLEX_SUB_0; IN_UPPER_HALFPLANE; IM_CNJ];
      ALL_TAC] THEN
    UNDISCH_TAC `(w0 - cnj w0 * s) / (Cx(&1) - s) =
                 (w0 - cnj w0 * t) / (Cx(&1) - t)` THEN
    MP_TAC(SPEC `s:complex` HMV_ONE_SUB_NZ_COMPLEX) THEN
    MP_TAC(SPEC_ALL HMV_ONE_SUB_NZ_COMPLEX) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_FIELD]);;

let HMV_CAYLEY_DERIVATIVE = prove
 (`!w0 t. ~(t = Cx(&1))
          ==> ((\t. (w0 - cnj w0 * t) / (Cx(&1) - t)) has_complex_derivative
               (w0 - cnj w0) / (Cx(&1) - t) pow 2) (at t)`,
  REPEAT STRIP_TAC THEN COMPLEX_DIFF_TAC THEN
  POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_FIELD);;

let HMV_CAYLEY_HOLOMORPHIC_COMPOSE = prove
 (`!w0 h. w0 IN upper_halfplane /\ h holomorphic_on upper_halfplane
          ==> (\t. h((w0 - cnj w0 * t) / (Cx(&1) - t)))
              holomorphic_on ball(Cx(&0),&1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\t. (h:complex->complex)((w0 - cnj w0 * t) / (Cx(&1) - t))) =
    h o (\t. (w0 - cnj w0 * t) / (Cx(&1) - t))`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_COMPOSE_GEN THEN
  EXISTS_TAC `upper_halfplane` THEN
  ASM_SIMP_TAC[COMPLEX_IN_BALL_0; CAYLEY_DISC_IN_UPPER_HALFPLANE;
    HOLOMORPHIC_ON_OPEN; OPEN_BALL] THEN
  ASM_SMT_TAC[HMV_CAYLEY_DERIVATIVE; COMPLEX_NORM_CX]);;

(* ------------------------------------------------------------------------- *)
(* The area element dx dy / y^2 in the disc model: the real Jacobian of the  *)
(* Cayley map is |C'(t)|^2 = 4 Im(w0)^2 / |1 - t|^4, and Im(C(t))^2 is       *)
(* Im(w0)^2 (1 - |t|^2)^2 / |1 - t|^4.                                       *)
(* ------------------------------------------------------------------------- *)

let HMV_ABSOLUTE_INTEGRAL_EQ = prove
 (`!(f:real^M->real^N) g s b.
        (!x. x IN s ==> f x = g x)
        ==> (f absolutely_integrable_on s /\ integral s f = b <=>
             g absolutely_integrable_on s /\ integral s g = b)`,
  ASM_SMT_TAC[INTEGRAL_EQ; ABSOLUTELY_INTEGRABLE_EQ]);;

let HMV_ABSOLUTE_INTEGRAL_EQ_IMP = prove
 (`!(f:real^M->real^N) g s b.
        (!x. x IN s ==> f x = g x) /\
        f absolutely_integrable_on s /\ integral s f = b
        ==> g absolutely_integrable_on s /\ integral s g = b`,
  MESON_TAC[HMV_ABSOLUTE_INTEGRAL_EQ]);;

let HAS_ABSOLUTE_INTEGRAL_CAYLEY = prove
 (`!w0 (h:complex->real^N) b.
      w0 IN upper_halfplane
      ==> ((\t. (&4 / (&1 - norm t pow 2) pow 2) %
                h((w0 - cnj w0 * t) / (Cx(&1) - t)))
           absolutely_integrable_on ball(Cx(&0),&1) /\
           integral (ball(Cx(&0),&1))
             (\t. (&4 / (&1 - norm t pow 2) pow 2) %
                  h((w0 - cnj w0 * t) / (Cx(&1) - t))) = b <=>
           (\z. inv(Im z pow 2) % h z)
           absolutely_integrable_on upper_halfplane /\
           integral upper_halfplane (\z. inv(Im z pow 2) % h z) = b)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\z. inv(Im z pow 2) % (h:complex->real^N) z`;
    `\t. (w0 - cnj w0 * t) / (Cx(&1) - t)`;
    `\t z. (w0 - cnj w0) / (Cx(&1) - t) pow 2 * z`;
    `ball(Cx(&0),&1)`; `b:real^N`]
    HAS_ABSOLUTE_INTEGRAL_CHANGE_OF_VARIABLES) THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[COMPLEX_IN_BALL_0; MATCH_MP HMV_CAYLEY_BIJ th]) THEN
  SIMP_TAC[LEBESGUE_MEASURABLE_OPEN; OPEN_BALL] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[HAS_DERIVATIVE_AT_WITHIN; has_complex_derivative;
     HMV_CAYLEY_DERIVATIVE; COMPLEX_NORM_CX];
    ALL_TAC] THEN
  REWRITE_TAC[DET_MATRIX_COMPLEX_MUL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC HMV_ABSOLUTE_INTEGRAL_EQ THEN
  REWRITE_TAC[COMPLEX_IN_BALL_0] THEN X_GEN_TAC `t:complex` THEN
  DISCH_TAC THEN REWRITE_TAC[VECTOR_MUL_ASSOC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[CAYLEY_IM; COMPLEX_NORM_DIV; COMPLEX_NORM_POW; REAL_POW_DIV;
    REAL_ABS_POW; REAL_ABS_NORM; HMV_SQNORM_SUB_CNJ] THEN
  MATCH_MP_TAC(REAL_FIELD
   `&0 < y /\ n < &1 /\ &0 < d
    ==> &4 / (&1 - n) pow 2 =
        (&4 * y pow 2) / d pow 2 * inv((y * (&1 - n) / d) pow 2)`) THEN
  ASM_SIMP_TAC[HMV_DISC_POS; GSYM IN_UPPER_HALFPLANE]);;

(* ------------------------------------------------------------------------- *)
(* The mean of a holomorphic function over a circle is its value at the      *)
(* centre (Cauchy's integral formula at the centre, with the circle          *)
(* parametrized by the angle), and so is the mean of H1 + cnj H2.            *)
(* ------------------------------------------------------------------------- *)

let HOLOMORPHIC_CIRCLE_MEAN_VALUE = prove
 (`!h z0 R r.
      h holomorphic_on ball(z0,R) /\ &0 <= r /\ r < R
      ==> ((\t. h(z0 + Cx r * cexp(ii * Cx(drop t)))) has_integral
           Cx(&2 * pi) * h z0) (interval[vec 0,lift(&2 * pi)])`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &2 * pi` ASSUME_TAC THENL
   [MP_TAC PI_POS THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `r = &0` THENL
   [ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_RID] THEN
    ASM_SMT_TAC[HAS_INTEGRAL_CONST; CONTENT_1; DROP_VEC; LIFT_DROP;
      REAL_SUB_RZERO; COMPLEX_CMUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:complex->complex`; `z0:complex`; `r:real`; `z0:complex`]
    CAUCHY_INTEGRAL_CIRCLEPATH_SIMPLE) THEN
  ASM_REWRITE_TAC[CENTRE_IN_BALL] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[HOLOMORPHIC_ON_SUBSET; IN_BALL; IN_CBALL];
    ALL_TAC] THEN
  REWRITE_TAC[has_path_integral] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `((\x. (Cx(&2) * Cx pi * ii) *
          h(z0 + Cx r * cexp(Cx(&2) * Cx pi * ii * Cx(drop x))))
     has_integral (Cx(&2) * Cx pi * ii) * h z0) (interval[vec 0,vec 1])`
  MP_TAC THENL
   [MATCH_MP_TAC HAS_INTEGRAL_EQ THEN
    EXISTS_TAC
     `\x. h(circlepath(z0,r) x) / (circlepath(z0,r) x - z0) *
          vector_derivative (circlepath(z0,r))
                            (at x within interval[vec 0,vec 1])` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC]] THEN
    X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN BETA_TAC THEN
    SUBGOAL_THEN
     `vector_derivative (circlepath(z0,r))
                        (at x within interval[vec 0,vec 1]) =
      Cx(&2) * Cx pi * ii * Cx r * cexp(Cx(&2) * Cx pi * ii * Cx(drop x))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC VECTOR_DERIVATIVE_WITHIN_CLOSED_INTERVAL THEN
      ASM_SMT_TAC[DROP_VEC; HAS_VECTOR_DERIVATIVE_AT_WITHIN;
        HAS_VECTOR_DERIVATIVE_CIRCLEPATH];
      ALL_TAC] THEN
    REWRITE_TAC[CIRCLEPATH; COMPLEX_RING `(c + z) - c:complex = z`] THEN
    MATCH_MP_TAC(COMPLEX_FIELD
     `~(R = Cx(&0)) /\ ~(E = Cx(&0))
      ==> G / (R * E) * (A * B * C * R * E) = (A * B * C) * G`) THEN
    ASM_REWRITE_TAC[CEXP_NZ; CX_INJ];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `inv(Cx(&2) * Cx pi * ii)` o
    MATCH_MP HAS_INTEGRAL_COMPLEX_LMUL) THEN
  SUBGOAL_THEN
   `!z. inv(Cx(&2) * Cx pi * ii) * ((Cx(&2) * Cx pi * ii) * z) = z`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN MATCH_MP_TAC(COMPLEX_FIELD
     `~(p = Cx(&0)) /\ ~(i = Cx(&0))
      ==> inv(Cx(&2) * p * i) * ((Cx(&2) * p * i) * z) = z`) THEN
    REWRITE_TAC[CX_INJ; PI_NZ; II_NZ];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`inv(&2 * pi)`; `vec 0:real^1`] o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] HAS_INTEGRAL_AFFINITY)) THEN
  ASM_SIMP_TAC[REAL_INV_EQ_0; REAL_LT_IMP_NZ; IMAGE_AFFINITY_INTERVAL;
    UNIT_INTERVAL_NONEMPTY; REAL_INV_INV; REAL_LT_IMP_LE; DIMINDEX_1;
    REAL_POW_1; REAL_ABS_INV; REAL_ARITH `&0 < x ==> abs x = x`;
    VECTOR_MUL_RZERO; VECTOR_NEG_0; VECTOR_ADD_RID; DROP_CMUL;
    COMPLEX_CMUL] THEN
  SUBGOAL_THEN `(&2 * pi) % vec 1:real^1 = lift(&2 * pi)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM DROP_EQ; DROP_CMUL; DROP_VEC; LIFT_DROP; REAL_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. Cx(&2) * Cx pi * ii * Cx(inv(&2 * pi) * x) = ii * Cx x`
  (fun th -> REWRITE_TAC[th]) THEN
  GEN_TAC THEN REWRITE_TAC[CX_MUL; CX_INV] THEN
  MATCH_MP_TAC(COMPLEX_FIELD
   `~(p = Cx(&0))
    ==> Cx(&2) * p * i * inv(Cx(&2) * p) * x = i * x`) THEN
  REWRITE_TAC[CX_INJ; PI_NZ]);;

let HMV_HARMONIC_CIRCLE_MEAN_VALUE = prove
 (`!u H1 H2 z0 R r.
      H1 holomorphic_on ball(z0,R) /\ H2 holomorphic_on ball(z0,R) /\
      (!z. z IN ball(z0,R) ==> u z = H1 z + cnj(H2 z)) /\
      &0 <= r /\ r < R
      ==> ((\t. u(z0 + Cx r * cexp(ii * Cx(drop t)))) has_integral
           Cx(&2 * pi) * u z0) (interval[vec 0,lift(&2 * pi)])`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`H2:complex->complex`; `z0:complex`; `R:real`; `r:real`]
    HOLOMORPHIC_CIRCLE_MEAN_VALUE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o ISPEC `cnj` o MATCH_MP
   (REWRITE_RULE[IMP_CONJ] HAS_INTEGRAL_LINEAR)) THEN
  REWRITE_TAC[LINEAR_CNJ; o_DEF; CNJ_MUL; CNJ_CX] THEN
  MP_TAC(ISPECL [`H1:complex->complex`; `z0:complex`; `R:real`; `r:real`]
    HOLOMORPHIC_CIRCLE_MEAN_VALUE) THEN
  ASM_REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP HAS_INTEGRAL_ADD) THEN
  REWRITE_TAC[GSYM COMPLEX_ADD_LDISTRIB] THEN
  SUBGOAL_THEN `!t. z0 + Cx r * cexp(ii * Cx t) IN ball(z0,R)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    REWRITE_TAC[IN_BALL; NORM_ARITH `dist(z0:complex,z0 + w) = norm w`;
                COMPLEX_NORM_MUL; COMPLEX_NORM_CX; NORM_CEXP_II] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `z0 IN ball(z0:complex,R)` ASSUME_TAC THENL
   [REWRITE_TAC[CENTRE_IN_BALL] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The integral of a radial function over the plane and over the unit disc,  *)
(* in polar coordinates.                                                     *)
(* ------------------------------------------------------------------------- *)

let HMV_NORM_POLAR = prove
 (`!r t. &0 <= r ==> norm(Cx r * cexp(ii * Cx t)) = r`,
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; NORM_CEXP_II] THEN
  REAL_ARITH_TAC);;

let HMV_CONTENT_2PI = prove
 (`content(interval[vec 0:real^1,lift(&2 * pi)]) = &2 * pi`,
  SIMP_TAC[CONTENT_1; DROP_VEC; LIFT_DROP; REAL_SUB_RZERO;
           REAL_ARITH `&0 < p ==> &0 <= &2 * p`; PI_POS]);;

let HMV_RADIAL_PLANE = prove
 (`!g:real->real^N.
        (\z:complex. g(norm z)) measurable_on (:complex) /\
        (\x. drop x % g(drop x)) absolutely_integrable_on
        {x | &0 <= drop x}
        ==> (\z:complex. g(norm z)) absolutely_integrable_on (:complex) /\
            integral (:complex) (\z. g(norm z)) =
            (&2 * pi) %
            integral {x | &0 <= drop x} (\x. drop x % g(drop x))`,
  GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[FUBINI_TONELLI_POLAR] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN EXISTS_TAC `{}:real^1->bool` THEN
      REWRITE_TAC[NEGLIGIBLE_EMPTY; SUBSET; IN_ELIM_THM; NOT_IN_EMPTY] THEN
      X_GEN_TAC `r:real^1` THEN
      SIMP_TAC[TAUT `~(p /\ ~q) <=> p ==> q`; HMV_NORM_POLAR;
        ABSOLUTELY_INTEGRABLE_CONST];
      MATCH_MP_TAC INTEGRABLE_EQ THEN
      EXISTS_TAC
       `\r. (&2 * pi) % lift(norm(drop r % (g:real->real^N)(drop r)))` THEN
      CONJ_TAC THENL
       [X_GEN_TAC `r:real^1` THEN SIMP_TAC[IN_ELIM_THM; HMV_NORM_POLAR;
          INTEGRAL_CONST; HMV_CONTENT_2PI] THEN
        SIMP_TAC[NORM_MUL; LIFT_CMUL; REAL_ARITH `&0 <= x ==> abs x = x`];
        ASM_SMT_TAC[INTEGRABLE_CMUL; absolutely_integrable_on]]];
    ALL_TAC] THEN
  ASM_SMT_TAC[FUBINI_POLAR; INTEGRAL_EQ; HMV_NORM_POLAR;
    INTEGRAL_CONST; HMV_CONTENT_2PI; INTEGRAL_CMUL;
    ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE]);;

let HMV_RADIAL_DISC = prove
 (`!m:real->real^N.
        (\t:complex. m(norm t)) measurable_on ball(Cx(&0),&1) /\
        (\x. drop x % m(drop x)) absolutely_integrable_on
        {x | &0 <= drop x /\ drop x < &1}
        ==> (\t:complex. m(norm t)) absolutely_integrable_on
            ball(Cx(&0),&1) /\
            integral (ball(Cx(&0),&1)) (\t. m(norm t)) =
            (&2 * pi) %
            integral {x | &0 <= drop x /\ drop x < &1}
                     (\x. drop x % m(drop x))`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `\x. if x < &1 then (m:real->real^N) x else vec 0`
    HMV_RADIAL_PLANE) THEN
  REWRITE_TAC[GSYM COMPLEX_IN_BALL_0; MEASURABLE_ON_UNIV;
    ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV; INTEGRAL_RESTRICT_UNIV] THEN
  SUBGOAL_THEN
   `(\x. drop x % (if drop x < &1 then (m:real->real^N)(drop x) else vec 0)) =
    (\x. if x IN {x | drop x < &1} then drop x % m(drop x) else vec 0)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[VECTOR_MUL_RZERO];
    ALL_TAC] THEN
  REWRITE_TAC[ABSOLUTELY_INTEGRABLE_RESTRICT_INTER;
              INTEGRAL_RESTRICT_INTER] THEN
  SUBGOAL_THEN
   `{x | drop x < &1} INTER {x | &0 <= drop x} =
    {x | &0 <= drop x /\ drop x < &1}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; CONJ_ACI]; ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The substitution c = (1 + x^2) / (1 - x^2), which maps [0,1) onto         *)
(* [1,oo) with the derivative 4 x / (1 - x^2)^2.                             *)
(* ------------------------------------------------------------------------- *)

let HMV_RADIAL_MAP_DERIVATIVE = prove
 (`!x. abs x < &1
       ==> ((\x. lift((&1 + drop x pow 2) / (&1 - drop x pow 2)))
            has_vector_derivative
            lift(&4 * x / (&1 - x pow 2) pow 2)) (at (lift x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(&1 - x pow 2 = &0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_POW2_ABS; REAL_POW_1_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\t. (&1 + t pow 2) / (&1 - t pow 2)) has_real_derivative
     &4 * x / (&1 - x pow 2) pow 2) (atreal x)`
  MP_TAC THENL
   [REAL_DIFF_TAC THEN POP_ASSUM MP_TAC THEN CONV_TAC REAL_FIELD;
    REWRITE_TAC[HAS_REAL_VECTOR_DERIVATIVE_AT; o_DEF]]);;

let HMV_RADIAL_SUBSTITUTION = prove
 (`!(k:real->real^N) b.
      (\x. (&4 * drop x / (&1 - drop x pow 2) pow 2) %
           k((&1 + drop x pow 2) / (&1 - drop x pow 2)))
      absolutely_integrable_on {x | &0 <= drop x /\ drop x < &1} /\
      integral {x | &0 <= drop x /\ drop x < &1}
        (\x. (&4 * drop x / (&1 - drop x pow 2) pow 2) %
             k((&1 + drop x pow 2) / (&1 - drop x pow 2))) = b <=>
      (\x. k(drop x)) absolutely_integrable_on {x | &1 <= drop x} /\
      integral {x | &1 <= drop x} (\x. k(drop x)) = b`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `!x. &0 <= x /\ x < &1 ==> &0 <= x pow 2 /\ x pow 2 < &1`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_POW_2; REAL_POW_1_LT];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\x. (k:real->real^N)(drop x)`;
    `\x. lift((&1 + drop x pow 2) / (&1 - drop x pow 2))`;
    `\x. &4 * x / (&1 - x pow 2) pow 2`;
    `{x | &0 <= drop x /\ drop x < &1}`; `b:real^N`]
   HAS_ABSOLUTE_INTEGRAL_CHANGE_OF_VARIABLES_1) THEN
  REWRITE_TAC[IN_ELIM_THM; LIFT_DROP] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[LEBESGUE_MEASURABLE_CONVEX; IS_INTERVAL_CONVEX_1;
       IS_INTERVAL_1];
      REPEAT GEN_TAC THEN
      REWRITE_TAC[LIFT_EQ; GSYM DROP_EQ] THEN STRIP_TAC THEN
      MATCH_MP_TAC REAL_POW_EQ THEN EXISTS_TAC `2` THEN
      ASM_REWRITE_TAC[ARITH_EQ] THEN
      FIRST_X_ASSUM(let tm1 = `drop x` and tm2 = `drop y` in fun th ->
        MP_TAC(SPEC tm1 th) THEN MP_TAC(SPEC tm2 th)) THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(&1 + drop x pow 2) / (&1 - drop x pow 2) =
                   (&1 + drop y pow 2) / (&1 - drop y pow 2)` THEN
      CONV_TAC REAL_FIELD;
      ASM_SMT_TAC[HAS_VECTOR_DERIVATIVE_AT_WITHIN; HMV_RADIAL_MAP_DERIVATIVE;
        LIFT_DROP]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\x. lift((&1 + drop x pow 2) / (&1 - drop x pow 2)))
          {x | &0 <= drop x /\ drop x < &1} = {x | &1 <= drop x}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `c:real^1` THEN EQ_TAC THENL
     [ASM_SMT_TAC[LIFT_DROP; REAL_LE_RDIV_EQ];
      DISCH_TAC THEN
      EXISTS_TAC `lift(sqrt((drop c - &1) / (drop c + &1)))` THEN
      REWRITE_TAC[LIFT_DROP] THEN
      SUBGOAL_THEN `&0 <= (drop c - &1) / (drop c + &1) /\
                    (drop c - &1) / (drop c + &1) < &1`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[REAL_LE_DIV; REAL_LT_LDIV_EQ];
        ALL_TAC] THEN
      ASM_SIMP_TAC[SQRT_POW_2; SQRT_POS_LE] THEN CONJ_TAC THENL
       [REWRITE_TAC[GSYM DROP_EQ; LIFT_DROP] THEN
        UNDISCH_TAC `&1 <= drop c` THEN CONV_TAC REAL_FIELD;
        ASM_SIMP_TAC[REAL_LT_LSQRT; REAL_POS; REAL_POW_ONE]]];
    ALL_TAC] THEN
  ASM_SMT_TAC[HMV_ABSOLUTE_INTEGRAL_EQ; REAL_LE_DIV; REAL_LE_POW_2]);;

(* ------------------------------------------------------------------------- *)
(* The integral of a radial function over the upper half-plane: with c the   *)
(* cosh of the hyperbolic distance from w0, dx dy / y^2 is 2 pi dc.          *)
(* ------------------------------------------------------------------------- *)

let HMV_RADIAL_KERNEL_CONTINUOUS = prove
 (`!k:real->real^N.
        (\x. k(drop x)) continuous_on {x | &1 <= drop x}
        ==> (\t:complex. (&4 / (&1 - norm t pow 2) pow 2) %
                         k((&1 + norm t pow 2) / (&1 - norm t pow 2)))
            continuous_on ball(Cx(&0),&1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!t:complex. t IN ball(Cx(&0),&1) ==> norm t pow 2 < &1`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[COMPLEX_IN_BALL_0; REAL_POW_1_LT; NORM_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t:complex. t IN ball(Cx(&0),&1)
                ==> ~(Cx(&1) - Cx(norm t) pow 2 = Cx(&0))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[CX_POW; CX_SUB; CX_INJ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\t:complex. Cx(&1) - Cx(norm t) pow 2) continuous_on ball(Cx(&0),&1)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_SUB THEN ASM_SMT_TAC[CONTINUOUS_ON_CONST;
     CONTINUOUS_ON_COMPLEX_POW; CONTINUOUS_ON_CX_NORM];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_MUL THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[o_DEF; GSYM CONTINUOUS_ON_CX_LIFT; CX_DIV; CX_SUB; CX_POW;
      CONTINUOUS_ON_COMPLEX_DIV; CONTINUOUS_ON_CONST; COMPLEX_POW_EQ_0;
      CONTINUOUS_ON_COMPLEX_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\t:complex. (k:real->real^N)((&1 + norm t pow 2) / (&1 - norm t pow 2))) =
    (\x. k(drop x)) o
    (\t. lift((&1 + norm t pow 2) / (&1 - norm t pow 2)))`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF; LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM CONTINUOUS_ON_CX_LIFT; CX_DIV; CX_SUB; CX_ADD; CX_POW;
      CONTINUOUS_ON_COMPLEX_DIV; CONTINUOUS_ON_ADD; CONTINUOUS_ON_CONST;
      CONTINUOUS_ON_COMPLEX_POW; CONTINUOUS_ON_CX_NORM];
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `{x:real^1 | &1 <= drop x}` THEN ASM_REWRITE_TAC[SUBSET;
      FORALL_IN_IMAGE; IN_ELIM_THM; LIFT_DROP] THEN
    ASM_SMT_TAC[REAL_LE_RDIV_EQ; REAL_LE_POW_2]]);;

let HMV_SCALE = prove
 (`!x d (v:real^N). x % (&4 / d) % v = (&4 * x / d) % v`,
  ASM_SMT_TAC[VECTOR_MUL_ASSOC]);;

let HYPERBOLIC_RADIAL_INTEGRAL_GEN = prove
 (`!(k:real->real^N) w0.
      w0 IN upper_halfplane /\
      (\x. k(drop x)) continuous_on {x | &1 <= drop x} /\
      (\x. k(drop x)) absolutely_integrable_on {x | &1 <= drop x}
      ==> (\z. inv(Im z pow 2) %
               k(&1 + norm(z - w0) pow 2 / (&2 * Im z * Im w0)))
          absolutely_integrable_on upper_halfplane /\
          integral upper_halfplane
            (\z. inv(Im z pow 2) %
                 k(&1 + norm(z - w0) pow 2 / (&2 * Im z * Im w0))) =
          (&2 * pi) % integral {x | &1 <= drop x} (\x. k(drop x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM HAS_ABSOLUTE_INTEGRAL_CAYLEY] THEN
  MATCH_MP_TAC HMV_ABSOLUTE_INTEGRAL_EQ_IMP THEN
  EXISTS_TAC
   `\t:complex.
        (&4 / (&1 - norm t pow 2) pow 2) %
        (k:real->real^N)((&1 + norm t pow 2) / (&1 - norm t pow 2))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[COMPLEX_IN_BALL_0; CAYLEY_COSH_DIST];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:real->real^N`;
    `integral {x | &1 <= drop x} (\x. (k:real->real^N)(drop x))`]
   HMV_RADIAL_SUBSTITUTION) THEN
  ASM_SIMP_TAC[HMV_RADIAL_DISC; HMV_SCALE;
    CONTINUOUS_IMP_MEASURABLE_ON_LEBESGUE_MEASURABLE_SUBSET;
    HMV_RADIAL_KERNEL_CONTINUOUS; LEBESGUE_MEASURABLE_OPEN; OPEN_BALL]);;

let HMV_DIV_CX_POW_2 = prove
 (`!w y. w / Cx(y pow 2) = inv(y pow 2) % w`,
  REWRITE_TAC[COMPLEX_CMUL; CX_INV; complex_div] THEN
  MATCH_ACCEPT_TAC COMPLEX_MUL_SYM);;

let HYPERBOLIC_RADIAL_INTEGRAL = prove
 (`!(k:real->complex) w0.
      w0 IN upper_halfplane /\
      (\x. k(drop x)) continuous_on {x | &1 <= drop x} /\
      (\x. k(drop x)) absolutely_integrable_on {x | &1 <= drop x}
      ==> (\z. k(&1 + norm(z - w0) pow 2 / (&2 * Im z * Im w0)) /
               Cx(Im z pow 2))
          absolutely_integrable_on upper_halfplane /\
          integral upper_halfplane
            (\z. k(&1 + norm(z - w0) pow 2 / (&2 * Im z * Im w0)) /
                 Cx(Im z pow 2)) =
          Cx(&2 * pi) * integral {x | &1 <= drop x} (\x. k(drop x))`,
  REWRITE_TAC[HMV_DIV_CX_POW_2; GSYM COMPLEX_CMUL] THEN
  MATCH_ACCEPT_TAC HYPERBOLIC_RADIAL_INTEGRAL_GEN);;

(* ------------------------------------------------------------------------- *)
(* The mean value property on the unit disc: the integral of u against a     *)
(* radial weight is u(0) times the integral of the weight, for u = H1 +      *)
(* cnj H2 with H1 and H2 holomorphic on the disc. In polar coordinates the   *)
(* inner integral, over the circle of radius x, is 2 pi u(0) x m(x).         *)
(* ------------------------------------------------------------------------- *)

let HMV_DISC_MEAN_VALUE = prove
 (`!u H1 H2 (m:real->complex).
        H1 holomorphic_on ball(Cx(&0),&1) /\
        H2 holomorphic_on ball(Cx(&0),&1) /\
        (!t. t IN ball(Cx(&0),&1) ==> u t = H1 t + cnj(H2 t)) /\
        (\t. m(norm t)) absolutely_integrable_on ball(Cx(&0),&1) /\
        (\t. u t * m(norm t)) absolutely_integrable_on ball(Cx(&0),&1)
        ==> integral (ball(Cx(&0),&1)) (\t. u t * m(norm t)) =
            u(Cx(&0)) * integral (ball(Cx(&0),&1)) (\t. m(norm t))`,
  REPEAT GEN_TAC THEN
  ONCE_REWRITE_TAC[GSYM ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV;
                   GSYM INTEGRAL_RESTRICT_UNIV] THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o MATCH_MP FUBINI_POLAR)) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2 o CONJUNCT2) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE) THEN
  DISCH_THEN(MP_TAC o SPEC `(u:complex->complex)(Cx(&0))` o
    MATCH_MP HAS_INTEGRAL_COMPLEX_LMUL o MATCH_MP INTEGRABLE_INTEGRAL) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MATCH_MP_TAC INTEGRAL_UNIQUE THEN MP_TAC th) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] HAS_INTEGRAL_EQ) THEN
  X_GEN_TAC `r:real^1` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[COMPLEX_IN_BALL_0; MATCH_MP HMV_NORM_POLAR th]) THEN
  COND_CASES_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[VECTOR_MUL_RZERO; INTEGRAL_0] THEN
    REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_RZERO]] THEN
  REWRITE_TAC[INTEGRAL_CONST; HMV_CONTENT_2PI] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC INTEGRAL_UNIQUE THEN
  MP_TAC(ISPECL
   [`u:complex->complex`; `H1:complex->complex`; `H2:complex->complex`;
    `Cx(&0)`; `&1`; `drop r`] HMV_HARMONIC_CIRCLE_MEAN_VALUE) THEN
  ASM_REWRITE_TAC[COMPLEX_ADD_LID] THEN
  DISCH_THEN(MP_TAC o SPEC `(m:real->complex)(drop r)` o
    MATCH_MP HAS_INTEGRAL_COMPLEX_RMUL) THEN
  DISCH_THEN(MP_TAC o SPEC `drop r` o MATCH_MP HAS_INTEGRAL_CMUL) THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[COMPLEX_CMUL; CX_MUL] THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The mean value property on the upper half-plane. In the disc model the    *)
(* function h k, with k radial about w0, becomes h(C(t)) m(|t|) with         *)
(* m(x) = 4 k((1 + x^2) / (1 - x^2)) / (1 - x^2)^2, and C(0) = w0.           *)
(* ------------------------------------------------------------------------- *)

let HMV_CAYLEY_KERNEL = prove
 (`!w0 h (k:real->complex).
        w0 IN upper_halfplane /\
        (\z. (h z * k(&1 + norm(z - w0) pow 2 / (&2 * Im z * Im w0))) /
             Cx(Im z pow 2))
        absolutely_integrable_on upper_halfplane
        ==> (\t. h((w0 - cnj w0 * t) / (Cx(&1) - t)) *
                 (Cx(&4 / (&1 - norm t pow 2) pow 2) *
                  k((&1 + norm t pow 2) / (&1 - norm t pow 2))))
            absolutely_integrable_on ball(Cx(&0),&1) /\
            integral (ball(Cx(&0),&1))
              (\t. h((w0 - cnj w0 * t) / (Cx(&1) - t)) *
                   (Cx(&4 / (&1 - norm t pow 2) pow 2) *
                    k((&1 + norm t pow 2) / (&1 - norm t pow 2)))) =
            integral upper_halfplane
              (\z. (h z * k(&1 + norm(z - w0) pow 2 / (&2 * Im z * Im w0))) /
                   Cx(Im z pow 2))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HMV_DIV_CX_POW_2] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`w0:complex`;
    `\z. (h:complex->complex) z *
         (k:real->complex)(&1 + norm(z - w0) pow 2 / (&2 * Im z * Im w0))`;
    `integral upper_halfplane
      (\z. inv(Im z pow 2) %
           ((h:complex->complex) z *
            (k:real->complex)
              (&1 + norm(z - w0) pow 2 / (&2 * Im z * Im w0))))`]
   HAS_ABSOLUTE_INTEGRAL_CAYLEY) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN
  MATCH_MP_TAC HMV_ABSOLUTE_INTEGRAL_EQ THEN
  REWRITE_TAC[COMPLEX_IN_BALL_0] THEN X_GEN_TAC `t:complex` THEN
  DISCH_TAC THEN ASM_SIMP_TAC[CAYLEY_COSH_DIST; COMPLEX_CMUL] THEN
  CONV_TAC COMPLEX_RING);;

let HYPERBOLIC_MEAN_VALUE = prove
 (`!f H1 H2 (k:real->complex) w0.
      w0 IN upper_halfplane /\
      H1 holomorphic_on upper_halfplane /\
      H2 holomorphic_on upper_halfplane /\
      (!z. z IN upper_halfplane ==> f z = H1 z + cnj(H2 z)) /\
      (\z. k(&1 + norm(z - w0) pow 2 / (&2 * Im z * Im w0)) /
           Cx(Im z pow 2))
      absolutely_integrable_on upper_halfplane /\
      (\z. (f z * k(&1 + norm(z - w0) pow 2 / (&2 * Im z * Im w0))) /
           Cx(Im z pow 2))
      absolutely_integrable_on upper_halfplane
      ==> integral upper_halfplane
            (\z. (f z * k(&1 + norm(z - w0) pow 2 / (&2 * Im z * Im w0))) /
                 Cx(Im z pow 2)) =
          f w0 *
          integral upper_halfplane
            (\z. k(&1 + norm(z - w0) pow 2 / (&2 * Im z * Im w0)) /
                 Cx(Im z pow 2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`w0:complex`; `f:complex->complex`; `k:real->complex`]
    HMV_CAYLEY_KERNEL) THEN
  MP_TAC(ISPECL [`w0:complex`; `\z:complex. Cx(&1)`; `k:real->complex`]
    HMV_CAYLEY_KERNEL) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LID] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  MP_TAC(ISPECL
   [`\t. (f:complex->complex)((w0 - cnj w0 * t) / (Cx(&1) - t))`;
    `\t. (H1:complex->complex)((w0 - cnj w0 * t) / (Cx(&1) - t))`;
    `\t. (H2:complex->complex)((w0 - cnj w0 * t) / (Cx(&1) - t))`;
    `\x. Cx(&4 / (&1 - x pow 2) pow 2) *
         (k:real->complex)((&1 + x pow 2) / (&1 - x pow 2))`]
   HMV_DISC_MEAN_VALUE) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_SUB_RZERO; COMPLEX_DIV_1] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[HMV_CAYLEY_HOLOMORPHIC_COMPOSE; COMPLEX_IN_BALL_0;
               CAYLEY_DISC_IN_UPPER_HALFPLANE]);;
