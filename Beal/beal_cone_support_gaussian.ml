(* ========================================================================= *)
(* Support file of the measurement calculus: the slope measure against the   *)
(* Gaussian of the plane.                                                    *)
(*                                                                           *)
(* The slope measure is defined by its density with respect to Lebesgue      *)
(* measure,                                                                  *)
(*   beal_cone_slope_density s = 1 / (2 (1 + s^2) sqrt (1 + s^2))            *)
(* (Beal/beal_cone_sector.ml). This file proves that it is the image of the  *)
(* weighted Gaussian of the plane under g |-> g$1 / g$2, in this form: for   *)
(* EVERY function f,                                                         *)
(*   f is integrable for the slope measure iff                               *)
(*   g |-> max (sqrt (2 pi) * g$2) 0 * f (g$1 / g$2)                         *)
(*   is integrable for the standard Gaussian of the plane, and then the      *)
(*   integrals are equal (BEAL_CONE_SLOPE_VOL_GAUSSIAN).                     *)
(* The Gaussian of the plane is not a constant: as in                        *)
(* Tensor/tr_tensor_flat_geometry.ml, integrals against it are               *)
(* oai_linear_algebra_spectral_books_std_gaussian_integral f and             *)
(* integrability is                                                          *)
(* oai_linear_algebra_spectral_books_std_gaussian_integrable f               *)
(* (Tensor/oai_linear_algebra_spectral_books_gaussian_absolute.ml: density   *)
(* exp(-(norm u)^2 / 2) / (2 pi) on real^2). The coordinates of g are g$1,   *)
(* g$2; the positive part of x is max x 0.                                   *)
(*                                                                           *)
(*   BEAL_CONE_SLOPE_DENSITY_POS         the density is positive             *)
(*   BEAL_CONE_SLOPE_DENSITY_CONTINUOUS  and continuous                      *)
(*   BEAL_CONE_SLOPE_DENSITY_ANTIDERIV   s / (2 sqrt(1 + s^2)) is an         *)
(*                                       antiderivative of it                *)
(*   BEAL_CONE_SLOPE_VOL_GAUSSIAN        the statement above                 *)
(*                                                                           *)
(* Why the main statement holds, also for functions that are not             *)
(* measurable: on the half plane g$2 > 0 substitute g = (s * y, y), of       *)
(* Jacobian y; the integrand becomes sqrt(2 pi) / (2 pi) * y^2 *             *)
(* exp(-(1 + s^2) y^2 / 2) * f s, and the integral over y > 0 of             *)
(* y^2 exp(-a y^2 / 2) is sqrt(pi / 2) / (a sqrt a). From right to left      *)
(* Fubini gives the absolute integrability of f * density with no            *)
(* measurability hypothesis on f; from left to right f is measurable         *)
(* because f * density is and the density is positive and continuous, and    *)
(* Tonelli applies.                                                          *)
(* Proof of the main statement (lemmas BEAL_CONE_SUPPORT_GAUSSIAN_...):      *)
(* the weighted integrand vanishes off the half plane g$2 > 0; the           *)
(* substitution g = (s * y, y) there                                         *)
(* (HAS_ABSOLUTE_INTEGRAL_CHANGE_OF_VARIABLES, an equivalence without        *)
(* measurability hypothesis: _SHEAR) turns it into                           *)
(* sqrt(2 pi) * y^2 * exp(-(1 + s^2) y^2 / 2) * f s on the half plane y > 0  *)
(* (written with max y 0, so that the kernel is continuous on the plane);    *)
(* real^2 is exchanged for real^(1,1)finite_sum (_TWIZZLE); the integral of  *)
(* the kernel over y is 2 pi times the slope density (_KERNEL, by the        *)
(* scaling BEAL_MEAS_INTEGRAL_SCALING of the second moment of the Gaussian   *)
(* on the half line; _SECTION, _SECTION_ABS); then                           *)
(* FUBINI_HAS_ABSOLUTE_INTEGRAL from right to left and for the value, and    *)
(* FUBINI_TONELLI from left to right, where f is measurable because          *)
(* f * density is and the density is continuous and positive (_FUBINI).      *)
(*                                                                           *)
(* Inputs: Beal/beal_cone_sector.ml (beal_cone_slope_density,                *)
(* beal_cone_slope_integrable, beal_cone_slope_integral);                    *)
(* Beal/beal_lib_meas.ml (BEAL_MEAS_INTEGRAL_SCALING);                       *)
(* Tensor/tr_tensor_flat_geometry.ml and the files it needs, through         *)
(* Beal/beal_prelude.ml.                                                     *)
(* Used in Beal/beal_cone_geometry.ml (BEAL_CONE_INTEGRABLE_TOP_TEMP,        *)
(* BEAL_CONE_INTEGRAL_HALF).                                                 *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cone_sector.ml";;
needs "Beal/beal_lib_meas.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The density.                                                              *)
(* ------------------------------------------------------------------------- *)

let BEAL_CONE_SLOPE_DENSITY_POS = prove
 (`!s. &0 < beal_cone_slope_density s`,
  ASM_SMT_TAC[beal_cone_slope_density; REAL_LT_INV_EQ; REAL_LE_POW_2; REAL_LT_MUL;
    SQRT_POS_LT]);;

let BEAL_CONE_SLOPE_DENSITY_CONTINUOUS = prove
 (`beal_cone_slope_density real_continuous_on (:real)`,
  SUBGOAL_THEN
   `beal_cone_slope_density =
    \s. inv(&2 * (&1 + s pow 2) * sqrt(&1 + s pow 2))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; beal_cone_slope_density]; ALL_TAC] THEN
  SUBGOAL_THEN `(\s. &1 + s pow 2) real_continuous_on (:real)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_CONTINUOUS_ON_ADD; REAL_CONTINUOUS_ON_CONST;
      REAL_CONTINUOUS_ON_POW; REAL_CONTINUOUS_ON_ID];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_CONTINUOUS_ON_INV THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN ASM_SMT_TAC[REAL_CONTINUOUS_ON_COMPOSE;
      REAL_CONTINUOUS_ON_SQRT; o_DEF];
    ASM_SMT_TAC[BEAL_CONE_SLOPE_DENSITY_POS; beal_cone_slope_density;
      REAL_LT_INV_EQ]]);;

(* the distribution function: s / (2 sqrt(1 + s^2)) is an antiderivative of  *)
(* the density (used for BEAL_CONE_SLOPE_VOL_INTERVAL and                    *)
(* BEAL_CONE_SECTOR_MASS_MVT of Beal/beal_cone_geometry.ml)                  *)
let BEAL_CONE_SLOPE_DENSITY_ANTIDERIV = prove
 (`!s. ((\x. x / (&2 * sqrt(&1 + x pow 2))) has_real_derivative
        beal_cone_slope_density s) (atreal s)`,
  GEN_TAC THEN REWRITE_TAC[beal_cone_slope_density] THEN
  SUBGOAL_THEN `&0 < &1 + s pow 2` ASSUME_TAC THENL
   [MP_TAC(SPEC `s:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SQRT_POS_LT) THEN
  REAL_DIFF_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `&1 + s pow 2` SQRT_POW_2) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `&0 < sqrt(&1 + s pow 2)` THEN
  SPEC_TAC(`sqrt(&1 + s pow 2)`,`r:real`) THEN GEN_TAC THEN
  CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Lemmas of the proof.                                                      *)
(* ------------------------------------------------------------------------- *)

let BEAL_CONE_SUPPORT_GAUSSIAN_KERNEL = prove
 (`!a. &0 < a
       ==> ((\y. sqrt(&2 * pi) * (max y (&0)) pow 2 *
                 exp(--(a * y pow 2 / &2))) has_real_integral
            pi / (a * sqrt a)) (:real)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `t = sqrt a` THEN
  SUBGOAL_THEN `&0 < t /\ t pow 2 = a` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN
    ASM_SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`t:real`; `\x. x pow 2 * exp(--(x pow 2 / &2))`;
                 `{x | &0 <= x}`] BEAL_MEAS_INTEGRAL_SCALING) THEN
  ASM_SIMP_TAC[IN_ELIM_THM; NONNEGATIVE_ABSOLUTELY_REAL_INTEGRABLE; REAL_LE_MUL;
    REAL_LE_POW_2; REAL_EXP_POS_LE; real_integrable_on;
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_RADIAL_2; REAL_LE_MUL_EQ;
    MATCH_MP REAL_INTEGRAL_UNIQUE
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_RADIAL_2] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `((\x. t * (t * x) pow 2 * exp(--((t * x) pow 2 / &2))) has_real_integral
     sqrt(&2 * pi) / &2) {x | &0 <= x}`
  MP_TAC THENL
   [ASM_SMT_TAC[HAS_REAL_INTEGRAL_INTEGRAL;
     ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `sqrt(&2 * pi) / (t * a)` o
    MATCH_MP HAS_REAL_INTEGRAL_LMUL) THEN
  SUBGOAL_THEN `sqrt(&2 * pi) / (t * a) * sqrt(&2 * pi) / &2 = pi / (a * t)`
  SUBST1_TAC THENL
   [MP_TAC(SPEC `&2 * pi` SQRT_POW_2) THEN
    ANTS_TAC THENL [MP_TAC PI_POS THEN REAL_ARITH_TAC; ALL_TAC] THEN
    SPEC_TAC(`sqrt(&2 * pi)`,`r:real`) THEN GEN_TAC THEN
    UNDISCH_TAC `&0 < t` THEN UNDISCH_TAC `&0 < a` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  DISCH_TAC THEN
  ONCE_REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_RESTRICT_UNIV] THEN
  FIRST_X_ASSUM(MP_TAC o
    GEN_REWRITE_RULE I [GSYM HAS_REAL_INTEGRAL_RESTRICT_UNIV]) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; IN_ELIM_THM; IN_UNIV] THEN X_GEN_TAC `y:real` THEN
  ASM_CASES_TAC `&0 <= y` THEN ASM_REWRITE_TAC[] THENL
   [ASM_SIMP_TAC[REAL_ARITH `&0 <= y ==> max y (&0) = y`; REAL_POW_MUL;
      REAL_ARITH `(a * b) / &2 = a * b / &2`] THEN
    SPEC_TAC(`exp(--(a * y pow 2 / &2))`,`e:real`) THEN GEN_TAC THEN
    UNDISCH_TAC `&0 < t` THEN UNDISCH_TAC `&0 < a` THEN
    CONV_TAC REAL_FIELD;
    ASM_SIMP_TAC[REAL_ARITH `~(&0 <= y) ==> max y (&0) = &0`] THEN
    REAL_ARITH_TAC]);;

let BEAL_CONE_SUPPORT_GAUSSIAN_SECTION = prove
 (`!x c. ((\y:real^1. lift((sqrt(&2 * pi) * (max (drop y) (&0)) pow 2 *
                          exp(--((&1 + x pow 2) * drop y pow 2 / &2))) * c))
          has_integral lift((&2 * pi) * (c * beal_cone_slope_density x)))
         (:real^1)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `&0 < &1 + x pow 2` ASSUME_TAC THENL
   [MP_TAC(SPEC `x:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `&1 + x pow 2` BEAL_CONE_SUPPORT_GAUSSIAN_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `c:real` o MATCH_MP HAS_REAL_INTEGRAL_RMUL) THEN
  REWRITE_TAC[has_real_integral; IMAGE_LIFT_UNIV; o_DEF] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[beal_cone_slope_density] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SQRT_POS_LT) THEN
  SPEC_TAC(`sqrt(&1 + x pow 2)`,`r:real`) THEN GEN_TAC THEN
  UNDISCH_TAC `&0 < &1 + x pow 2` THEN
  SPEC_TAC(`&1 + x pow 2`,`a:real`) THEN GEN_TAC THEN
  CONV_TAC REAL_FIELD);;

let BEAL_CONE_SUPPORT_GAUSSIAN_TWIZZLE = prove
 (`!h:real^2->real^1 b.
     (h absolutely_integrable_on (:real^2) /\ integral (:real^2) h = b <=>
      (\z:real^(1,1)finite_sum. h(vector[drop(fstcart z); drop(sndcart z)]))
      absolutely_integrable_on (:real^(1,1)finite_sum) /\
      integral (:real^(1,1)finite_sum)
        (\z. h(vector[drop(fstcart z); drop(sndcart z)])) = b)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`h:real^2->real^1`; `(:real^(1,1)finite_sum)`; `\n:num. n`]
    INTEGRAL_TWIZZLE_EQ) THEN
  MP_TAC(ISPECL [`h:real^2->real^1`; `(:real^(1,1)finite_sum)`; `\n:num. n`]
    ABSOLUTELY_INTEGRABLE_TWIZZLE_EQ) THEN
  REWRITE_TAC[PERMUTES_ID; DIMINDEX_FINITE_SUM; DIMINDEX_1; DIMINDEX_2] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SUBGOAL_THEN
   `IMAGE (\x:real^(1,1)finite_sum. (lambda i. x$i):real^2) (:real^(1,1)finite_sum) =
    (:real^2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN X_GEN_TAC `y:real^2` THEN
    EXISTS_TAC `(lambda i. (y:real^2)$i):real^(1,1)finite_sum` THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_FINITE_SUM; DIMINDEX_2;
             ARITH; DIMINDEX_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:real^(1,1)finite_sum.
       (lambda i. x$i):real^2 = vector[drop(fstcart x); drop(sndcart x)]`
   (fun th -> REWRITE_TAC[th])
  THENL
   [ASM_SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2; VECTOR_2; ARITH; drop;
      fstcart; sndcart; DIMINDEX_1];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

let BEAL_CONE_SUPPORT_GAUSSIAN_MUL_DERIV = prove
 (`!z:real^2. ((\x:real^2. lift(x$1 * x$2)) has_derivative
               (\h. lift(z$2 * h$1 + z$1 * h$2))) (at z)`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`\x:real^2. x$1`; `\h:real^2. h$1`; `\x:real^2. lift(x$2)`;
                 `\h:real^2. lift(h$2)`; `z:real^2`] HAS_DERIVATIVE_MUL_AT) THEN
  REWRITE_TAC[o_DEF] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[HAS_DERIVATIVE_LINEAR; LINEAR_LIFT_COMPONENT];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM LIFT_CMUL; GSYM LIFT_ADD] THEN
  ASM_SMT_TAC[FUN_EQ_THM]);;

let BEAL_CONE_SUPPORT_GAUSSIAN_SHEAR = prove
 (`!h:real^2->real^1 b.
      (!u. u$2 <= &0 ==> h u = vec 0)
      ==> (h absolutely_integrable_on (:real^2) /\ integral (:real^2) h = b <=>
           (\z. if &0 < z$2 then z$2 % h(vector[z$1 * z$2; z$2]) else vec 0)
           absolutely_integrable_on (:real^2) /\
           integral (:real^2)
            (\z. if &0 < z$2 then z$2 % h(vector[z$1 * z$2; z$2]) else vec 0) =
           b)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`h:real^2->real^1`; `\z:real^2. (vector[z$1 * z$2; z$2]):real^2`;
    `\(z:real^2) (k:real^2).
        (vector[vector[z$2; z$1]; vector[&0; &1]]:real^2^2) ** k`;
    `{z:real^2 | &0 < z$2}`; `b:real^1`]
   HAS_ABSOLUTE_INTEGRAL_CHANGE_OF_VARIABLES) THEN
  REWRITE_TAC[MATRIX_OF_MATRIX_VECTOR_MUL; DET_2; VECTOR_2; IN_ELIM_THM] THEN
  SUBGOAL_THEN
   `IMAGE (\z:real^2. (vector[z$1 * z$2; z$2]):real^2) {z | &0 < z$2} =
    {z | &0 < z$2}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `u:real^2` THEN EQ_TAC THENL
     [ASM_SMT_TAC[VECTOR_2];
      DISCH_TAC THEN EXISTS_TAC `(vector[(u:real^2)$1 / u$2; u$2]):real^2` THEN
      ASM_SMT_TAC[VECTOR_2; CART_EQ; DIMINDEX_2; REAL_DIV_RMUL]];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LEBESGUE_MEASURABLE_CONVEX THEN
      REWRITE_TAC[REWRITE_RULE[real_gt] CONVEX_HALFSPACE_COMPONENT_GT];
      X_GEN_TAC `z:real^2` THEN DISCH_TAC THEN
      MATCH_MP_TAC HAS_DERIVATIVE_AT_WITHIN THEN
      ONCE_REWRITE_TAC[HAS_DERIVATIVE_COMPONENTWISE_AT] THEN
      ASM_SIMP_TAC[DIMINDEX_2; FORALL_2; VECTOR_2; matrix_vector_mul; LAMBDA_BETA;
        SUM_2; BEAL_CONE_SUPPORT_GAUSSIAN_MUL_DERIV; REAL_MUL_LZERO;
        REAL_ADD_LID; REAL_MUL_LID; HAS_DERIVATIVE_LIFT_COMPONENT];
      REPEAT GEN_TAC THEN
      SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2] THEN
      CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV;
                   GSYM INTEGRAL_RESTRICT_UNIV] THEN
  REWRITE_TAC[IN_ELIM_THM; IN_UNIV; ETA_AX] THEN
  SUBGOAL_THEN
   `(\x:real^2. if &0 < x$2 then (h:real^2->real^1) x else vec 0) = h`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[FUN_EQ_THM]);;

let BEAL_CONE_SUPPORT_GAUSSIAN_SECTION_ABS = prove
 (`!x c. (\y:real^1. lift((sqrt(&2 * pi) * (max (drop y) (&0)) pow 2 *
                          exp(--((&1 + x pow 2) * drop y pow 2 / &2))) * c))
         absolutely_integrable_on (:real^1) /\
         integral (:real^1)
          (\y:real^1. lift(norm(lift((sqrt(&2 * pi) *
                          (max (drop y) (&0)) pow 2 *
                          exp(--((&1 + x pow 2) * drop y pow 2 / &2))) *
                         c)))) =
         lift((&2 * pi) * (abs c * beal_cone_slope_density x))`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `!y:real^1.
      norm(lift((sqrt(&2 * pi) * (max (drop y) (&0)) pow 2 *
                 exp(--((&1 + x pow 2) * drop y pow 2 / &2))) * c)) =
      (sqrt(&2 * pi) * (max (drop y) (&0)) pow 2 *
       exp(--((&1 + x pow 2) * drop y pow 2 / &2))) * abs c`
   (fun th -> REWRITE_TAC[absolutely_integrable_on; th])
  THENL
   [ASM_SMT_TAC[NORM_LIFT; REAL_ABS_MUL; REAL_LE_MUL; REAL_LE_POW_2;
     REAL_EXP_POS_LE; SQRT_POS_LE; PI_POS];
    ALL_TAC] THEN
  REWRITE_TAC[integrable_on] THEN
  REPEAT CONJ_TAC THENL
   [EXISTS_TAC `lift((&2 * pi) * (c * beal_cone_slope_density x))` THEN
    REWRITE_TAC[BEAL_CONE_SUPPORT_GAUSSIAN_SECTION];
    EXISTS_TAC `lift((&2 * pi) * (abs c * beal_cone_slope_density x))` THEN
    REWRITE_TAC[BEAL_CONE_SUPPORT_GAUSSIAN_SECTION];
    MATCH_MP_TAC INTEGRAL_UNIQUE THEN
    REWRITE_TAC[BEAL_CONE_SUPPORT_GAUSSIAN_SECTION]]);;

let BEAL_CONE_SUPPORT_GAUSSIAN_KERNEL_MEASURABLE = prove
 (`(\z:real^(1,1)finite_sum.
       lift(sqrt(&2 * pi) * (max (drop(sndcart z)) (&0)) pow 2 *
            exp(--((&1 + drop(fstcart z) pow 2) *
                   drop(sndcart z) pow 2 / &2))))
   measurable_on (:real^(1,1)finite_sum)`,
  MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON THEN
  MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
  X_GEN_TAC `z:real^(1,1)finite_sum` THEN DISCH_THEN(K ALL_TAC) THEN
  SUBGOAL_THEN
   `(\z:real^(1,1)finite_sum. drop(fstcart z)) real_continuous at z /\
    (\z:real^(1,1)finite_sum. drop(sndcart z)) real_continuous at z`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[REAL_CONTINUOUS_CONTINUOUS1; o_DEF; LIFT_DROP; ETA_AX;
      LINEAR_CONTINUOUS_AT; LINEAR_FSTCART; LINEAR_SNDCART];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM o_DEF] THEN
  REWRITE_TAC[GSYM REAL_CONTINUOUS_CONTINUOUS1] THEN
  MATCH_MP_TAC REAL_CONTINUOUS_LMUL THEN
  MATCH_MP_TAC REAL_CONTINUOUS_MUL THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_CONTINUOUS_POW; REAL_CONTINUOUS_MAX; REAL_CONTINUOUS_CONST];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[o_DEF] REAL_CONTINUOUS_AT_COMPOSE) THEN
  SIMP_TAC[REAL_CONTINUOUS_ATREAL_WITHINREAL; REAL_CONTINUOUS_AT_EXP] THEN
  MATCH_MP_TAC REAL_CONTINUOUS_NEG THEN
  ASM_SIMP_TAC[REAL_CONTINUOUS_MUL; REAL_CONTINUOUS_ADD; REAL_CONTINUOUS_CONST;
    REAL_CONTINUOUS_POW; real_div]);;

let BEAL_CONE_SUPPORT_GAUSSIAN_FUBINI = prove
 (`!f. ((\z:real^(1,1)finite_sum.
           lift((sqrt(&2 * pi) * (max (drop(sndcart z)) (&0)) pow 2 *
                 exp(--((&1 + drop(fstcart z) pow 2) *
                        drop(sndcart z) pow 2 / &2))) *
                f(drop(fstcart z))))
        absolutely_integrable_on (:real^(1,1)finite_sum) <=>
        (\s. f s * beal_cone_slope_density s) absolutely_real_integrable_on
        (:real)) /\
       ((\s. f s * beal_cone_slope_density s) absolutely_real_integrable_on
        (:real)
        ==> integral (:real^(1,1)finite_sum)
             (\z. lift((sqrt(&2 * pi) * (max (drop(sndcart z)) (&0)) pow 2 *
                        exp(--((&1 + drop(fstcart z) pow 2) *
                               drop(sndcart z) pow 2 / &2))) *
                       f(drop(fstcart z)))) =
            lift((&2 * pi) *
                 real_integral (:real)
                   (\s. f s * beal_cone_slope_density s)))`,
  GEN_TAC THEN
  MATCH_MP_TAC(TAUT
   `(g ==> p /\ i) /\ (p ==> g) ==> (g <=> p) /\ (p ==> i)`) THEN
  CONJ_TAC THENL
   [DISCH_THEN(MP_TAC o MATCH_MP FUBINI_HAS_ABSOLUTE_INTEGRAL) THEN
    REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART;
      MATCH_MP INTEGRAL_UNIQUE (SPEC_ALL BEAL_CONE_SUPPORT_GAUSSIAN_SECTION)] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
      (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
    SUBGOAL_THEN
     `(\s. (&2 * pi) * (f s * beal_cone_slope_density s))
      absolutely_real_integrable_on (:real)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[ABSOLUTELY_REAL_INTEGRABLE_ON; IMAGE_LIFT_UNIV; o_DEF];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(\s. f s * beal_cone_slope_density s) absolutely_real_integrable_on
      (:real)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `inv(&2 * pi)` o
        MATCH_MP ABSOLUTELY_REAL_INTEGRABLE_LMUL) THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
      MP_TAC PI_POS THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(\s. (&2 * pi) * (f s * beal_cone_slope_density s))
      real_integrable_on (:real)`
     (MP_TAC o MATCH_MP REAL_INTEGRAL)
    THENL
     [ASM_SIMP_TAC[ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE]; ALL_TAC] THEN
    ASM_SIMP_TAC[IMAGE_LIFT_UNIV; o_DEF; REAL_INTEGRAL_LMUL;
      ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE; LIFT_DROP];
    DISCH_TAC THEN
    SUBGOAL_THEN `f real_measurable_on (:real)` ASSUME_TAC THENL
     [SUBGOAL_THEN
       `f = \s. (f s * beal_cone_slope_density s) *
                inv(beal_cone_slope_density s)`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `s:real` THEN
        MP_TAC(SPEC `s:real` BEAL_CONE_SLOPE_DENSITY_POS) THEN
        CONV_TAC REAL_FIELD;
        ALL_TAC] THEN
      ASM_SMT_TAC[REAL_MEASURABLE_ON_MUL; ABSOLUTELY_REAL_INTEGRABLE_REAL_MEASURABLE;
        CONTINUOUS_IMP_REAL_MEASURABLE_ON; REAL_CONTINUOUS_ON_INV;
        BEAL_CONE_SLOPE_DENSITY_CONTINUOUS; BEAL_CONE_SLOPE_DENSITY_POS];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(\z:real^(1,1)finite_sum.
           lift((sqrt(&2 * pi) * (max (drop(sndcart z)) (&0)) pow 2 *
                 exp(--((&1 + drop(fstcart z) pow 2) *
                        drop(sndcart z) pow 2 / &2))) *
                f(drop(fstcart z))))
      measurable_on (:real^(1,1)finite_sum)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MEASURABLE_ON_LIFT_MUL THEN
      REWRITE_TAC[BEAL_CONE_SUPPORT_GAUSSIAN_KERNEL_MEASURABLE] THEN
      MP_TAC(ISPEC `lift o (f:real->real) o drop`
        (INST_TYPE [`:1`,`:M`; `:1`,`:N`; `:1`,`:P`]
          MEASURABLE_ON_COMPOSE_FSTCART)) THEN
      REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
      UNDISCH_TAC `f real_measurable_on (:real)` THEN
      REWRITE_TAC[real_measurable_on; IMAGE_LIFT_UNIV; o_DEF];
      ALL_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP FUBINI_TONELLI) THEN
    REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART;
      BEAL_CONE_SUPPORT_GAUSSIAN_SECTION_ABS; EMPTY_GSPEC; NEGLIGIBLE_EMPTY] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP ABSOLUTELY_REAL_INTEGRABLE_ABS) THEN
    DISCH_THEN(MP_TAC o SPEC `&2 * pi` o
      MATCH_MP ABSOLUTELY_REAL_INTEGRABLE_LMUL) THEN
    DISCH_THEN(MP_TAC o MATCH_MP ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE) THEN
    REWRITE_TAC[REAL_INTEGRABLE_ON; IMAGE_LIFT_UNIV; o_DEF] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    SIMP_TAC[REAL_ABS_MUL; BEAL_CONE_SLOPE_DENSITY_POS;
      REAL_ARITH `&0 < d ==> abs d = d`]]);;

let BEAL_CONE_SUPPORT_GAUSSIAN_PRODUCT = prove
 (`!f. ((\u:real^2. lift(exp(--(norm u pow 2 / &2)) *
                        max (sqrt(&2 * pi) * u$2) (&0) * f (u$1 / u$2)))
        absolutely_integrable_on (:real^2) <=>
        (\z:real^(1,1)finite_sum.
           lift((sqrt(&2 * pi) * (max (drop(sndcart z)) (&0)) pow 2 *
                 exp(--((&1 + drop(fstcart z) pow 2) *
                        drop(sndcart z) pow 2 / &2))) *
                f(drop(fstcart z))))
        absolutely_integrable_on (:real^(1,1)finite_sum)) /\
       ((\u:real^2. lift(exp(--(norm u pow 2 / &2)) *
                        max (sqrt(&2 * pi) * u$2) (&0) * f (u$1 / u$2)))
        absolutely_integrable_on (:real^2)
        ==> integral (:real^2)
             (\u:real^2. lift(exp(--(norm u pow 2 / &2)) *
                        max (sqrt(&2 * pi) * u$2) (&0) * f (u$1 / u$2))) =
            integral (:real^(1,1)finite_sum)
             (\z. lift((sqrt(&2 * pi) * (max (drop(sndcart z)) (&0)) pow 2 *
                        exp(--((&1 + drop(fstcart z) pow 2) *
                               drop(sndcart z) pow 2 / &2))) *
                       f(drop(fstcart z)))))`,
  GEN_TAC THEN
  MATCH_MP_TAC(MESON[]
   `(!b:real^1. (a /\ i = b <=> g /\ j = b))
    ==> (a <=> g) /\ (a ==> i = j)`) THEN
  X_GEN_TAC `b:real^1` THEN
  MP_TAC(ISPECL
   [`\u:real^2. lift(exp(--(norm u pow 2 / &2)) *
                     max (sqrt(&2 * pi) * u$2) (&0) * f (u$1 / u$2))`;
    `b:real^1`] BEAL_CONE_SUPPORT_GAUSSIAN_SHEAR) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `u:real^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN `max (sqrt(&2 * pi) * (u:real^2)$2) (&0) = &0`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `x <= &0 ==> max x (&0) = &0`) THEN
      ONCE_REWRITE_TAC[REAL_ARITH `a * b <= &0 <=> &0 <= a * --b`] THEN
      ASM_SMT_TAC[REAL_LE_MUL; SQRT_POS_LE; PI_POS];
      REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO; LIFT_NUM]];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`\z:real^2. lift((sqrt(&2 * pi) * (max (z$2) (&0)) pow 2 *
                      exp(--((&1 + z$1 pow 2) * z$2 pow 2 / &2))) * f(z$1))`;
    `b:real^1`] BEAL_CONE_SUPPORT_GAUSSIAN_TWIZZLE) THEN
  REWRITE_TAC[VECTOR_2] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC(MESON[]
   `s = t
    ==> (s absolutely_integrable_on (:real^2) /\
         integral (:real^2) s = (b:real^1) <=>
         t absolutely_integrable_on (:real^2) /\ integral (:real^2) t = b)`) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:real^2` THEN
  COND_CASES_TAC THENL
   [ASM_SIMP_TAC[GSYM LIFT_CMUL; LIFT_EQ; NORM_POW_2; DOT_2; VECTOR_2;
      REAL_FIELD `&0 < y ==> (x * y) / y = x`] THEN
    SUBGOAL_THEN
     `max (sqrt(&2 * pi) * (z:real^2)$2) (&0) = sqrt(&2 * pi) * z$2 /\
      max (z$2) (&0) = z$2`
     (CONJUNCTS_THEN SUBST1_TAC)
    THENL
     [ASM_SMT_TAC[REAL_LE_MUL; SQRT_POS_LE; PI_POS];
      ALL_TAC] THEN
    ASM_SMT_TAC[];
    ASM_SMT_TAC[LIFT_NUM; SQRT_POS_LE]]);;

(* ------------------------------------------------------------------------- *)
(* The slope measure is the image of the weighted Gaussian of the plane.     *)
(* ------------------------------------------------------------------------- *)

let BEAL_CONE_SLOPE_VOL_GAUSSIAN = prove
 (`!f. (beal_cone_slope_integrable (:real) f <=>
        oai_linear_algebra_spectral_books_std_gaussian_integrable
          (\g:real^2. max (sqrt(&2 * pi) * g$2) (&0) * f (g$1 / g$2))) /\
       (beal_cone_slope_integrable (:real) f
        ==> beal_cone_slope_integral (:real) f =
            oai_linear_algebra_spectral_books_std_gaussian_integral
              (\g:real^2. max (sqrt(&2 * pi) * g$2) (&0) * f (g$1 / g$2)))`,
GEN_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CONE_SUPPORT_GAUSSIAN_PRODUCT) THEN
  MP_TAC(SPEC_ALL BEAL_CONE_SUPPORT_GAUSSIAN_FUBINI) THEN
  REWRITE_TAC[beal_cone_slope_integrable; beal_cone_slope_integral] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(p <=> q) /\ (p /\ q ==> r) ==> (p <=> q) /\ (p ==> r)`) THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[oai_linear_algebra_spectral_books_std_gaussian_integrable];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP
      OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_INTEGRAL_SCALE) THEN
    REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I
     [oai_linear_algebra_spectral_books_std_gaussian_integrable]) THEN
    REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[LIFT_DROP] THEN
    MP_TAC PI_POS THEN CONV_TAC REAL_FIELD]);;

type_invention_error := false;;
