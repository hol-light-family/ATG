(* ========================================================================= *)
(* Radial integrals on C and the Mellin transform of the Gaussian.           *)
(*                                                                           *)
(* A complex constant factor comes out of a measure_integral, with no        *)
(* hypothesis of integrability (MEASURE_INTEGRAL_COMPLEX_LMUL_NZ,            *)
(* MEASURE_INTEGRAL_COMPLEX_LMUL_ALL). The integral over C of a radial       *)
(* function G(|z|) is 2 pi times the integral over t > 0 of t G(t)           *)
(* (COMPLEX_RADIAL_INTEGRAL, by polar coordinates; its helpers are local     *)
(* lets with an SC_ prefix). For c > 0 and Re s > 0 the integral over t > 0  *)
(* of t^(2s-1) exp(-c t^2) is cgamma s / (2 c^s) (COMPLEX_GAUSS_MELLIN).     *)
(* COMPLEX_TEST_RADIAL_POINT: for t > 0, t (t^n e t^(2w-2)) =                *)
(* t^(2(w+n/2)-1) e.                                                         *)
(*                                                                           *)
(* The loads run with type_invention_error off; it is set back on before the *)
(* theorems of this file.                                                    *)
(* ========================================================================= *)
(* Pruned for this repository: 24 of the 75 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Multivariate/measure.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/gamma.ml";;
needs "Probability/measure.ml";;
needs "Multivariate/lpspaces.ml";;
needs "FLT/adele_ring.ml";;
needs "FLT/tatelocal_fourier.ml";;
needs "FLT/haarquotient.ml";;
needs "FLT/haarconstruct.ml";;
needs "FLT/measureproduct.ml";;
type_invention_error := false;;
needs "FLT/mf_theta.ml";;
type_invention_error := true;;

let COMPLEX_CAST_PASTECART = prove
(`!x y:real^1.
      (lambda i. (pastecart x y)$i):complex = complex(drop x,drop y)`,
ASM_SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2; complex; VECTOR_2;
  pastecart; DIMINDEX_FINITE_SUM; DIMINDEX_1; ARITH; drop]);;

let COMPLEX_CAST_SURJ = prove
(`IMAGE (\w:real^(1,1)finite_sum. (lambda i. w$i):complex)
       (:real^(1,1)finite_sum) = (:complex)`,
REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN X_GEN_TAC `z:complex` THEN
EXISTS_TAC `pastecart (lift(Re z)) (lift(Im z))` THEN
REWRITE_TAC[COMPLEX_CAST_PASTECART; LIFT_DROP;
            COMPLEX_EQ; RE; IM]);;

let COMPLEX_CAST_LINEAR = prove
(`linear (\w:real^(1,1)finite_sum. (lambda i. w$i):complex) /\
 (!w w':real^(1,1)finite_sum.
      (lambda i. w$i):complex = (lambda i. w'$i) ==> w = w')`,
ASM_SIMP_TAC[linear; CART_EQ; LAMBDA_BETA; VECTOR_ADD_COMPONENT;
  VECTOR_MUL_COMPONENT; DIMINDEX_2; DIMINDEX_FINITE_SUM; DIMINDEX_1; ARITH]);;

let COMPLEX_CAST_DIMINDEX = prove
(`dimindex(:(1,1)finite_sum) = dimindex(:2)`,
REWRITE_TAC[DIMINDEX_FINITE_SUM; DIMINDEX_1; DIMINDEX_2] THEN ARITH_TAC);;

let COMPLEX_FUBINI_RE_IM = prove
(`!h:complex->real^N.
      h absolutely_integrable_on (:complex)
      ==> negligible {y | ~((\x. h(complex(drop x,drop y)))
                            absolutely_integrable_on (:real^1))} /\
          (\y. integral (:real^1) (\x. h(complex(drop x,drop y))))
          absolutely_integrable_on (:real^1) /\
          integral (:real^1)
            (\y. integral (:real^1) (\x. h(complex(drop x,drop y)))) =
          integral (:complex) h`,
GEN_TAC THEN DISCH_TAC THEN
MP_TAC(ISPEC `\w:real^(1,1)finite_sum. (h:complex->real^N)(lambda i. w$i)`
  FUBINI_HAS_ABSOLUTE_INTEGRAL_ALT) THEN
REWRITE_TAC[COMPLEX_CAST_PASTECART] THEN ANTS_TAC
  THENL
 [MP_TAC(ISPECL [`h:complex->real^N`; `(:real^(1,1)finite_sum)`;
                 `I:num->num`] ABSOLUTELY_INTEGRABLE_TWIZZLE_EQ) THEN
  REWRITE_TAC[COMPLEX_CAST_DIMINDEX; PERMUTES_I;
              I_THM; COMPLEX_CAST_SURJ] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
  ALL_TAC] THEN
STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
MP_TAC(ISPECL [`h:complex->real^N`; `(:real^(1,1)finite_sum)`;
               `I:num->num`] INTEGRAL_TWIZZLE_EQ) THEN
REWRITE_TAC[COMPLEX_CAST_DIMINDEX; PERMUTES_I; I_THM;
            COMPLEX_CAST_SURJ] THEN
DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]);;

let COMPLEX_TONELLI_RE_IM = prove
(`!h:complex->real^N.
      h measurable_on (:complex)
      ==> (h absolutely_integrable_on (:complex) <=>
           negligible {y | ~((\x. h(complex(drop x,drop y)))
                             absolutely_integrable_on (:real^1))} /\
           (\y. integral (:real^1)
                  (\x. lift(norm(h(complex(drop x,drop y))))))
           integrable_on (:real^1))`,
GEN_TAC THEN DISCH_TAC THEN
MP_TAC(ISPEC `\w:real^(1,1)finite_sum. (h:complex->real^N)(lambda i. w$i)`
  FUBINI_TONELLI_ALT) THEN
REWRITE_TAC[COMPLEX_CAST_PASTECART] THEN ANTS_TAC
  THENL
 [ASM_SMT_TAC[MEASURABLE_ON_LINEAR_IMAGE_EQ_GEN; COMPLEX_CAST_DIMINDEX;
   COMPLEX_CAST_LINEAR; COMPLEX_CAST_SURJ; o_DEF];
  DISCH_THEN(SUBST1_TAC o SYM)] THEN
MP_TAC(ISPECL [`h:complex->real^N`; `(:real^(1,1)finite_sum)`;
               `I:num->num`] ABSOLUTELY_INTEGRABLE_TWIZZLE_EQ) THEN
REWRITE_TAC[COMPLEX_CAST_DIMINDEX; PERMUTES_I; I_THM;
            COMPLEX_CAST_SURJ]);;

(* Copy of MEASURE_REAL_INTEGRAL_MEASURE_SCALE of FLT/measureintegral.ml. *)
let TATEFOURIER_COMPLEXTESTFUN_ZERO_SELF_SC_MEASURE_REAL_INTEGRAL_MEASURE_SCALE
  = prove
(`!(m:A measure_space) (f:A->real) (c:real).
  &0 < c
  ==> measure_real_integral (measure_scale c m) f =
      c * measure_real_integral m f`,
MATCH_ACCEPT_TAC MEASURE_SCALE_REAL_INTEGRAL);;

let TATEFOURIER_COMPLEXTESTFUN_ZERO_SELF_INT_2 = prove
 (`!(m:A measure_space) (c:real) (g:A->real).
     &0 < c
     ==> (measure_real_integrable (measure_scale c m) g <=>
          measure_real_integrable m g)`,
  MATCH_ACCEPT_TAC MEASURE_SCALE_REAL_INTEGRABLE);;

let TATEFOURIER_COMPLEXTESTFUN_ZERO_SELF_SC_MEASURE_INTEGRAL_SCALE = prove
(`!(m:A measure_space) (f:A->real^N) (c:real).
   &0 < c
   ==> measure_integral (measure_scale c m) f = c % measure_integral m f`,
ASM_SMT_TAC[measure_integral; measure_integrable;
  TATEFOURIER_COMPLEXTESTFUN_ZERO_SELF_INT_2; CART_EQ; LAMBDA_BETA; VECTOR_MUL_COMPONENT;
  VEC_COMPONENT;
  TATEFOURIER_COMPLEXTESTFUN_ZERO_SELF_SC_MEASURE_REAL_INTEGRAL_MEASURE_SCALE]);;

let MEASURE_INTEGRAL_COMPLEX_LMUL_NZ = prove
 (`!(m:A measure_space) (f:A->complex) (c:complex).
     ~(c = Cx(&0))
     ==> measure_integral m (\x. c * f x) = c * measure_integral m f`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `measure_integrable (m:A measure_space) (f:A->complex)` THEN
  ASM_SIMP_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL] THEN
  SUBGOAL_THEN `~measure_integrable (m:A measure_space)
                  (\x. (c:complex) * (f:A->complex) x)`
  ASSUME_TAC THENL
   [DISCH_THEN(MP_TAC o SPEC `inv c:complex` o
      MATCH_MP MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
    ASM_SIMP_TAC[COMPLEX_MUL_ASSOC; COMPLEX_MUL_LINV; COMPLEX_MUL_LID;
                 ETA_AX];
    ASM_REWRITE_TAC[measure_integral; COMPLEX_VEC_0; COMPLEX_MUL_RZERO]]);;

let MEASURE_INTEGRAL_COMPLEX_LMUL_ALL = prove
 (`!(m:A measure_space) (f:A->complex) (c:complex).
     measure_integral m (\x. c * f x) = c * measure_integral m f`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `c = Cx(&0)` THEN
  ASM_SIMP_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_NZ] THEN
  REWRITE_TAC[COMPLEX_MUL_LZERO; GSYM COMPLEX_VEC_0; MEASURE_INTEGRAL_0]);;

let COMPLEX_RADIAL_INTEGRAL_SC_POLAR_DERIV = prove
(`!x:complex.
   ((\x. Cx(Re x) * cexp(ii * Cx(Im x))) has_derivative
    (\h. Cx(Re x) * (cexp(ii * Cx(Im x)) * (ii * Cx(Im h))) +
         Cx(Re h) * cexp(ii * Cx(Im x)))) (at x)`,
GEN_TAC THEN
SUBGOAL_THEN `((\x:complex. Cx(Re x)) has_derivative (\h. Cx(Re h))) (at x)`
ASSUME_TAC THENL
 [MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN
  REWRITE_TAC[linear; RE_ADD; RE_CMUL; CX_ADD; CX_MUL; COMPLEX_CMUL];
  ALL_TAC] THEN
SUBGOAL_THEN
 `((\x:complex. cexp(ii * Cx(Im x))) has_derivative
   (\h. cexp(ii * Cx(Im x)) * (ii * Cx(Im h)))) (at x)`
ASSUME_TAC THENL
 [SUBGOAL_THEN
   `((\x:complex. ii * Cx(Im x)) has_derivative (\h. ii * Cx(Im h))) (at x)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN
    REWRITE_TAC[linear; IM_ADD; IM_CMUL; CX_ADD; CX_MUL; COMPLEX_CMUL] THEN
    CONJ_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MP_TAC(SPEC `ii * Cx(Im(x:complex))` HAS_COMPLEX_DERIVATIVE_CEXP) THEN
  REWRITE_TAC[has_complex_derivative] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`\x:complex. ii * Cx(Im x)`; `cexp`;
                 `\h:complex. ii * Cx(Im h)`;
                 `\h:complex. cexp(ii * Cx(Im x)) * h`; `x:complex`]
         DIFF_CHAIN_AT) THEN
  ASM_SIMP_TAC[o_DEF];
  ALL_TAC] THEN
MP_TAC(ISPECL [`( * ):complex->complex->complex`;
               `\x:complex. Cx(Re x)`; `\x:complex. cexp(ii * Cx(Im x))`;
               `\h:complex. Cx(Re h)`;
               `\h:complex. cexp(ii * Cx(Im x)) * (ii * Cx(Im h))`;
               `x:complex`]
       HAS_DERIVATIVE_BILINEAR_AT) THEN
ASM_SIMP_TAC[BILINEAR_COMPLEX_MUL]);;

let COMPLEX_RADIAL_INTEGRAL_SC_POLAR_DET = prove
(`!x:complex.
   det(matrix(\h:complex. Cx(Re x) * (cexp(ii * Cx(Im x)) * (ii * Cx(Im h))) +
                          Cx(Re h) * cexp(ii * Cx(Im x)))) = Re x`,
GEN_TAC THEN
SIMP_TAC[DET_2; matrix; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
REWRITE_TAC[COMPLEX_BASIS; GSYM RE_DEF; GSYM IM_DEF] THEN
REWRITE_TAC[CEXP_EULER; GSYM CX_COS; GSYM CX_SIN] THEN
REWRITE_TAC[complex_mul; complex_add; RE; IM; RE_CX; IM_CX; RE_II; IM_II] THEN
MP_TAC(SPEC `Im(x:complex)` SIN_CIRCLE) THEN CONV_TAC REAL_RING);;

let COMPLEX_RADIAL_INTEGRAL_SC_POLAR_INJ = prove
(`!x y:complex.
   &0 < Re x /\ --pi < Im x /\ Im x <= pi /\
   &0 < Re y /\ --pi < Im y /\ Im y <= pi /\
   Cx(Re x) * cexp(ii * Cx(Im x)) = Cx(Re y) * cexp(ii * Cx(Im y))
   ==> x = y`,
REPEAT STRIP_TAC THEN
SUBGOAL_THEN `cexp(ii * Cx(Im x)) = cexp(ii * Cx(Im y))` MP_TAC THENL
 [MATCH_MP_TAC(COMPLEX_RING
   `!a b c:complex. ~(c = Cx(&0)) /\ c * a = c * b ==> a = b`) THEN
  ASM_SMT_TAC[COMPLEX_NORM_MUL; NORM_CEXP_II; COMPLEX_NORM_CX];
  ALL_TAC] THEN
ASM_SMT_TAC[CLOG_CEXP; IM_MUL_II; RE_CX; COMPLEX_EQ; COMPLEX_NORM_MUL;
  NORM_CEXP_II; COMPLEX_NORM_CX]);;

let COMPLEX_RADIAL_INTEGRAL_SC_POLAR_IMAGE = prove
(`IMAGE (\x:complex. Cx(Re x) * cexp(ii * Cx(Im x)))
       {x:complex | &0 < Re x /\ --pi < Im x /\ Im x <= pi} =
 (:complex) DIFF {Cx(&0)}`,
REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; IN_DIFF; IN_UNIV; IN_SING] THEN
X_GEN_TAC `z:complex` THEN EQ_TAC THENL
 [ASM_SMT_TAC[COMPLEX_ENTIRE; CX_INJ; CEXP_NZ];
  DISCH_TAC THEN EXISTS_TAC `complex(norm(z:complex), Im(clog z))` THEN
  ASM_SMT_TAC[RE; IM; CLOG_WORKS; COMPLEX_NORM_NZ; COMPLEX_EXPAND; CEXP_ADD;
    RE_CLOG; CX_EXP; EXP_LOG]]);;

let COMPLEX_RADIAL_INTEGRAL_SC_POLAR_CHANGE = prove
(`!(f:complex->real^N) b.
   (\x. Re x % f(Cx(Re x) * cexp(ii * Cx(Im x)))) absolutely_integrable_on
     {x:complex | &0 < Re x /\ --pi < Im x /\ Im x <= pi} /\
   integral {x:complex | &0 < Re x /\ --pi < Im x /\ Im x <= pi}
     (\x. Re x % f(Cx(Re x) * cexp(ii * Cx(Im x)))) = b <=>
   f absolutely_integrable_on (:complex) /\ integral (:complex) f = b`,
REPEAT GEN_TAC THEN
MP_TAC(ISPECL [`f:complex->real^N`;
  `\x:complex. Cx(Re x) * cexp(ii * Cx(Im x))`;
  `\x h:complex. Cx(Re x) * (cexp(ii * Cx(Im x)) * (ii * Cx(Im h))) +
                 Cx(Re h) * cexp(ii * Cx(Im x))`;
  `{x:complex | &0 < Re x /\ --pi < Im x /\ Im x <= pi}`; `b:real^N`]
  HAS_ABSOLUTE_INTEGRAL_CHANGE_OF_VARIABLES) THEN
CONV_TAC(DEPTH_CONV BETA_CONV) THEN
REWRITE_TAC[COMPLEX_RADIAL_INTEGRAL_SC_POLAR_IMAGE;
            COMPLEX_RADIAL_INTEGRAL_SC_POLAR_DET] THEN
ANTS_TAC THENL
 [REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SET_RULE `{x:complex | P x /\ Q x /\ R x} =
            {x:complex | P x} INTER {x:complex | Q x} INTER {x | R x}`] THEN
    REPEAT(MATCH_MP_TAC LEBESGUE_MEASURABLE_INTER THEN CONJ_TAC) THEN
    SIMP_TAC[RE_DEF; IM_DEF; LEBESGUE_MEASURABLE_OPEN;
      LEBESGUE_MEASURABLE_CLOSED; OPEN_HALFSPACE_COMPONENT_GT;
      CLOSED_HALFSPACE_COMPONENT_LE; GSYM real_gt];
    ASM_SMT_TAC[HAS_DERIVATIVE_AT_WITHIN; COMPLEX_RADIAL_INTEGRAL_SC_POLAR_DERIV];
    REWRITE_TAC[IN_ELIM_THM] THEN
      MESON_TAC[COMPLEX_RADIAL_INTEGRAL_SC_POLAR_INJ]];
  ALL_TAC] THEN
SUBGOAL_THEN
 `!x:complex. x IN {x:complex | &0 < Re x /\ --pi < Im x /\ Im x <= pi}
    ==> abs(Re x) % (f:complex->real^N)(Cx(Re x) * cexp(ii * Cx(Im x))) =
        Re x % f(Cx(Re x) * cexp(ii * Cx(Im x)))`
ASSUME_TAC THENL
 [SIMP_TAC[IN_ELIM_THM; REAL_ARITH `&0 < (x:real) ==> abs x = x`]; ALL_TAC]
   THEN
FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP INTEGRAL_EQ th]) THEN
SUBGOAL_THEN
 `negligible(((:complex) DIFF {Cx(&0)}) DIFF (:complex) UNION
             (:complex) DIFF ((:complex) DIFF {Cx(&0)}))`
ASSUME_TAC THENL
 [MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN ASM_SMT_TAC[NEGLIGIBLE_SING];
  ALL_TAC] THEN
ASM_SMT_TAC[INTEGRAL_SPIKE_SET; ABSOLUTELY_INTEGRABLE_SPIKE_SET_EQ;
  ABSOLUTELY_INTEGRABLE_EQ]);;

let COMPLEX_RADIAL_INTEGRAL_SC_ANGLE_INTEGRAL = prove
(`!c:real^N.
   ((\y:real^1. if --pi < drop y /\ drop y <= pi then c else vec 0)
    has_integral ((&2 * pi) % c)) (:real^1)`,
GEN_TAC THEN
MP_TAC(ISPECL [`(\y:real^1. c):real^1->real^N`;
               `{y:real^1 | --pi < drop y /\ drop y <= pi}`;
               `(&2 * pi) % c:real^N`] HAS_INTEGRAL_RESTRICT_UNIV) THEN
REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN SUBST1_TAC THEN
MATCH_MP_TAC HAS_INTEGRAL_SPIKE_SET THEN
EXISTS_TAC `interval[lift(--pi),lift pi]` THEN CONJ_TAC THENL
 [MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN EXISTS_TAC `{lift(--pi)}` THEN
  REWRITE_TAC[NEGLIGIBLE_SING; SUBSET; IN_UNION; IN_DIFF; IN_ELIM_THM;
              IN_INTERVAL_1; IN_SING; LIFT_DROP] THEN
  GEN_TAC THEN REWRITE_TAC[GSYM DROP_EQ; LIFT_DROP] THEN REAL_ARITH_TAC;
  ASM_SMT_TAC[HAS_INTEGRAL_CONST; CONTENT_1; LIFT_DROP; PI_POS]]);;

let COMPLEX_RADIAL_INTEGRAL_SC_POLAR_STRIP_INTEGRAL = prove
(`!H:real^1->real^N.
   H continuous_on {t:real^1 | &0 < drop t} /\
   H absolutely_integrable_on {t:real^1 | &0 < drop t}
   ==> (\x:complex. H(lift(Re x))) absolutely_integrable_on
         {x:complex | &0 < Re x /\ --pi < Im x /\ Im x <= pi} /\
       integral {x:complex | &0 < Re x /\ --pi < Im x /\ Im x <= pi}
         (\x. H(lift(Re x))) =
       (&2 * pi) % integral {t:real^1 | &0 < drop t} H`,
REPEAT GEN_TAC THEN STRIP_TAC THEN
SUBGOAL_THEN
 `!x y:real^1.
    (if complex(drop x,drop y) IN
        {x:complex | &0 < Re x /\ --pi < Im x /\ Im x <= pi}
     then (H:real^1->real^N)(lift(Re(complex(drop x,drop y)))) else vec 0) =
    (if --pi < drop y /\ drop y <= pi
     then (if x IN {t:real^1 | &0 < drop t} then H x else vec 0)
     else vec 0)`
ASSUME_TAC THENL
 [ASM_SMT_TAC[RE; IM; LIFT_DROP];
  ALL_TAC] THEN
SUBGOAL_THEN
 `(\x:complex. if x IN {x:complex | &0 < Re x /\ --pi < Im x /\ Im x <= pi}
               then (H:real^1->real^N)(lift(Re x)) else vec 0)
  measurable_on (:complex)`
ASSUME_TAC THENL
 [REWRITE_TAC[MEASURABLE_ON_UNIV] THEN
  MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON_LEBESGUE_MEASURABLE_SUBSET THEN
  CONJ_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM o_DEF] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
    SIMP_TAC[RE_DEF; CONTINUOUS_ON_LIFT_COMPONENT; DIMINDEX_2; ARITH] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      CONTINUOUS_ON_SUBSET)) THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; LIFT_DROP];
    REWRITE_TAC[SET_RULE `{x:complex | P x /\ Q x /\ R x} =
            {x:complex | P x} INTER {x:complex | Q x} INTER {x | R x}`] THEN
    REPEAT(MATCH_MP_TAC LEBESGUE_MEASURABLE_INTER THEN CONJ_TAC) THEN
    SIMP_TAC[RE_DEF; IM_DEF; LEBESGUE_MEASURABLE_OPEN;
      LEBESGUE_MEASURABLE_CLOSED; OPEN_HALFSPACE_COMPONENT_GT;
      CLOSED_HALFSPACE_COMPONENT_LE; GSYM real_gt]];
  ALL_TAC] THEN
SUBGOAL_THEN
 `(\x:complex. if x IN {x:complex | &0 < Re x /\ --pi < Im x /\ Im x <= pi}
               then (H:real^1->real^N)(lift(Re x)) else vec 0)
  absolutely_integrable_on (:complex)`
ASSUME_TAC THENL
 [FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP
   COMPLEX_TONELLI_RE_IM th]) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC(MESON[NEGLIGIBLE_EMPTY] `(s:real^1->bool) = {} ==> negligible
     s`) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
    ASM_SMT_TAC[ABSOLUTELY_INTEGRABLE_0; ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV];
    MATCH_MP_TAC INTEGRABLE_EQ THEN
    EXISTS_TAC `\y:real^1. if --pi < drop y /\ drop y <= pi
      then integral {t:real^1 | &0 < drop t} (\x. lift(norm((H:real^1->real^N)
        x)))
      else vec 0` THEN
    CONJ_TAC THENL
     [X_GEN_TAC `y:real^1` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      ASM_CASES_TAC `--pi < drop(y:real^1) /\ drop y <= pi` THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[COND_RAND; NORM_0; LIFT_NUM; INTEGRAL_0] THEN
      REWRITE_TAC[INTEGRAL_RESTRICT_UNIV];
      ASM_SMT_TAC[integrable_on; COMPLEX_RADIAL_INTEGRAL_SC_ANGLE_INTEGRAL]]];
  ALL_TAC] THEN
CONJ_TAC THENL
 [ONCE_REWRITE_TAC[GSYM ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV] THEN
  ASM_REWRITE_TAC[];
  ALL_TAC] THEN
GEN_REWRITE_TAC LAND_CONV [GSYM INTEGRAL_RESTRICT_UNIV] THEN
BETA_TAC THEN
FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_FUBINI_RE_IM) THEN
BETA_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o last o
  CONJUNCTS) THEN
REWRITE_TAC[COND_ABS; COND_RAND; INTEGRAL_0; INTEGRAL_RESTRICT_UNIV] THEN
MATCH_MP_TAC INTEGRAL_UNIQUE THEN
  REWRITE_TAC[COMPLEX_RADIAL_INTEGRAL_SC_ANGLE_INTEGRAL]);;

let COMPLEX_RADIAL_INTEGRAL =
  prove
 (`!G:real^1->real^N.
     (\t. drop t % G t) continuous_on {t:real^1 | &0 < drop t} /\
     (\t. drop t % G t) absolutely_integrable_on {t:real^1 | &0 < drop t}
     ==> (\z:complex. G(lift(norm z))) absolutely_integrable_on (:complex) /\
         integral (:complex) (\z. G(lift(norm z))) =
         (&2 * pi) % integral {t:real^1 | &0 < drop t} (\t. drop t % G t)`,
  ASM_SMT_TAC[COMPLEX_RADIAL_INTEGRAL_SC_POLAR_CHANGE;
    COMPLEX_RADIAL_INTEGRAL_SC_POLAR_STRIP_INTEGRAL; LIFT_DROP; COMPLEX_NORM_MUL;
    NORM_CEXP_II; COMPLEX_NORM_CX; ABSOLUTELY_INTEGRABLE_EQ; INTEGRAL_EQ]);;

let COMPLEX_GAUSS_MELLIN_SC_EULER_ABS = prove
(`!z. &0 < Re z
     ==> (\t. Cx(drop t) cpow (z - Cx(&1)) / cexp(Cx(drop t)))
         absolutely_integrable_on {t:real^1 | &0 <= drop t}`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`&1`; `z:complex`] ABSOLUTELY_INTEGRABLE_MELLIN_EXP) THEN
  ASM_REWRITE_TAC[REAL_LT_01; REAL_MUL_LID; complex_div; GSYM CEXP_NEG]);;

let COMPLEX_GAUSS_MELLIN_SC_MELLIN_EXP_ALG = prove
(`!lc lt e s:complex.
   Cx(&2) * cexp lc * cexp lt *
   (cexp((s - Cx(&1)) * (lc + Cx(&2) * lt)) * e) =
   (Cx(&2) * cexp(s * lc)) * (cexp((Cx(&2) * s - Cx(&1)) * lt) * e)`,
REPEAT GEN_TAC THEN
SUBGOAL_THEN
 `cexp((s - Cx(&1)) * (lc + Cx(&2) * lt)) =
  cexp(s * lc) * cexp((Cx(&2) * s - Cx(&1)) * lt) * cexp(--lc) *
  cexp(--lt)`
SUBST1_TAC THENL
 [REWRITE_TAC[GSYM CEXP_ADD] THEN AP_TERM_TAC THEN CONV_TAC COMPLEX_RING;
  ALL_TAC] THEN
REWRITE_TAC[CEXP_NEG] THEN
MP_TAC(SPEC `lc:complex` CEXP_NZ) THEN MP_TAC(SPEC `lt:complex` CEXP_NZ) THEN
CONV_TAC COMPLEX_FIELD);;

let COMPLEX_GAUSS_MELLIN_SC_GAUSS_MELLIN_PT = prove
(`!c t s:complex.
   &0 < c /\ &0 < t
   ==> abs(&2 * c * t) %
       (Cx(c * t pow 2) cpow (s - Cx(&1)) / cexp(Cx(c * t pow 2))) =
       (Cx(&2) * Cx c cpow s) *
       (Cx t cpow (Cx(&2) * s - Cx(&1)) * cexp(--Cx(c * t pow 2)))`,
REPEAT STRIP_TAC THEN
ASM_SIMP_TAC[REAL_ABS_MUL; REAL_ABS_NUM; cpow; CX_INJ; REAL_LT_IMP_NZ; GSYM CX_LOG;
  LOG_MUL; LOG_POW; REAL_POW_LT; REAL_LT_MUL; COMPLEX_CMUL; complex_div;
  GSYM CEXP_NEG] THEN
ASM_SMT_TAC[COMPLEX_GAUSS_MELLIN_SC_MELLIN_EXP_ALG; CX_EXP; EXP_LOG; CX_MUL; CX_ADD;
  COMPLEX_MUL_ASSOC]);;

let COMPLEX_GAUSS_MELLIN =
  prove
 (`!c s. &0 < c /\ &0 < Re s
     ==> (\t. Cx(drop t) cpow (Cx(&2) * s - Cx(&1)) *
              cexp(--Cx(c * drop t pow 2)))
         absolutely_integrable_on {t:real^1 | &0 < drop t} /\
         integral {t:real^1 | &0 < drop t}
           (\t. Cx(drop t) cpow (Cx(&2) * s - Cx(&1)) *
                cexp(--Cx(c * drop t pow 2))) =
         cgamma s / (Cx(&2) * Cx c cpow s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(Cx(&2) * Cx c cpow s = Cx(&0))` ASSUME_TAC THENL
   [REWRITE_TAC[COMPLEX_ENTIRE; CPOW_EQ_0; CX_INJ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\u:real^1. Cx(drop u) cpow (s - Cx(&1)) / cexp(Cx(drop u))`;
    `\t:real^1. lift(c * drop t pow 2)`; `\r:real. &2 * c * r`;
    `{t:real^1 | &0 < drop t}`; `cgamma s`]
   HAS_ABSOLUTE_INTEGRAL_CHANGE_OF_VARIABLES_1) THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[LIFT_DROP] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LEBESGUE_MEASURABLE_OPEN THEN
      REWRITE_TAC[drop; GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT];
      ASM_SMT_TAC[LIFT_DROP; REAL_POW_EQ; REAL_EQ_MUL_LCANCEL];
      X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN
      MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_AT_WITHIN THEN
      MP_TAC(INST [`\t:real. c * t pow 2`,`f:real->real`;
                   `&2 * c * drop x`,`f':real`; `drop(x:real^1)`,`x:real`]
        HAS_REAL_VECTOR_DERIVATIVE_AT) THEN
      REWRITE_TAC[o_DEF; LIFT_DROP] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REAL_DIFF_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC REAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\t:real^1. lift(c * drop t pow 2)) {t | &0 < drop t} =
    {u:real^1 | &0 < drop u}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `u:real^1` THEN EQ_TAC THENL
     [ASM_SMT_TAC[LIFT_DROP; REAL_LT_MUL];
      DISCH_TAC THEN EXISTS_TAC `lift(sqrt(drop u / c))` THEN
      ASM_SIMP_TAC[LIFT_DROP; SQRT_POW_2; SQRT_POS_LT; REAL_LT_DIV;
                   REAL_LT_IMP_LE; REAL_DIV_LMUL; REAL_LT_IMP_NZ]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\u:real^1. Cx(drop u) cpow (s - Cx(&1)) / cexp(Cx(drop u)))
    absolutely_integrable_on {u | &0 < drop u} /\
    integral {u:real^1 | &0 < drop u}
      (\u. Cx(drop u) cpow (s - Cx(&1)) / cexp(Cx(drop u))) = cgamma s`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_ON_LEBESGUE_MEASURABLE_SUBSET THEN
      EXISTS_TAC `{t:real^1 | &0 <= drop t}` THEN
      ASM_SIMP_TAC[COMPLEX_GAUSS_MELLIN_SC_EULER_ABS; SUBSET; IN_ELIM_THM] THEN
      REPEAT CONJ_TAC THEN
      TRY REAL_ARITH_TAC THEN MATCH_MP_TAC LEBESGUE_MEASURABLE_OPEN THEN
      REWRITE_TAC[drop; GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT];
      ASM_SIMP_TAC[GSYM EULER_INTEGRAL] THEN
      MATCH_MP_TAC INTEGRAL_SPIKE_SET THEN
      MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN EXISTS_TAC `{vec 0:real^1}` THEN
      ASM_SMT_TAC[NEGLIGIBLE_SING; DROP_EQ; DROP_VEC]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:real^1. x IN {t:real^1 | &0 < drop t}
      ==> abs(&2 * c * drop x) %
          (Cx(c * drop x pow 2) cpow (s - Cx(&1)) /
           cexp(Cx(c * drop x pow 2))) =
          (Cx(&2) * Cx c cpow s) *
          (Cx(drop x) cpow (Cx(&2) * s - Cx(&1)) *
           cexp(--Cx(c * drop x pow 2)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[IN_ELIM_THM;
    COMPLEX_GAUSS_MELLIN_SC_GAUSS_MELLIN_PT]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP INTEGRAL_EQ th]) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x:real^1. (Cx(&2) * Cx c cpow s) *
                (Cx(drop x) cpow (Cx(&2) * s - Cx(&1)) *
                 cexp(--Cx(c * drop x pow 2))))
    absolutely_integrable_on {t | &0 < drop t}`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ABSOLUTELY_INTEGRABLE_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\t:real^1. Cx(drop t) cpow (Cx(&2) * s - Cx(&1)) *
                cexp(--Cx(c * drop t pow 2))) =
    (\t. inv(Cx(&2) * Cx c cpow s) *
         ((Cx(&2) * Cx c cpow s) *
          (Cx(drop t) cpow (Cx(&2) * s - Cx(&1)) *
           cexp(--Cx(c * drop t pow 2)))))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[COMPLEX_MUL_ASSOC; COMPLEX_MUL_LINV; COMPLEX_MUL_LID];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_COMPLEX_LMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) INTEGRAL_COMPLEX_LMUL o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING);;

let COMPLEX_TEST_RADIAL_POINT =
  prove
 (`!n w e t.
     &0 < t
     ==> t % (Cx t pow n * e * Cx t cpow (Cx(&2) * w - Cx(&2))) =
         Cx t cpow (Cx(&2) * (w + Cx(&n / &2)) - Cx(&1)) * e`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[cpow; CX_INJ; REAL_LT_IMP_NZ; GSYM CX_LOG; COMPLEX_CMUL] THEN
  SUBGOAL_THEN `Cx t = cexp(Cx(log t))` SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM CX_EXP; EXP_LOG]; ALL_TAC] THEN
  REWRITE_TAC[GSYM CEXP_N] THEN
  SUBGOAL_THEN
   `cexp((Cx(&2) * (w + Cx(&n / &2)) - Cx(&1)) * Cx(log t)) =
    cexp(Cx(log t)) * cexp(Cx(&n) * Cx(log t)) *
    cexp((Cx(&2) * w - Cx(&2)) * Cx(log t))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM CEXP_ADD] THEN AP_TERM_TAC THEN
    REWRITE_TAC[COMPLEX_ADD_LDISTRIB; GSYM CX_MUL;
      REAL_ARITH `&2 * &n / &2 = &n`] THEN REWRITE_TAC[CX_MUL] THEN
    CONV_TAC COMPLEX_RING;
    CONV_TAC COMPLEX_RING]);;
