(* ========================================================================= *)
(* For a measurable positively homogeneous function f of degree one on the   *)
(* plane, sqrt(2 pi) times the integral of f against the standard Gaussian   *)
(* is the integral of f against the angular measure                          *)
(* (RH_GAUSSIAN_MUL_INTEGRAL_EQ_ANGULAR).                                    *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - The angular measure: rh_angular_integrable, rh_angular_integral of     *)
(*    RH/rh_angular_defs.ml (half arc length on the unit circle).            *)
(*  - The standard Gaussian of the plane: the integration data               *)
(*    oai_linear_algebra_spectral_books_std_gaussian_integrable and          *)
(*    oai_linear_algebra_spectral_books_std_gaussian_integral                *)
(*    (Tensor/oai_linear_algebra_spectral_books_gaussian_absolute.ml), the   *)
(*    measure of the Gaussian mean width of Tensor/tr_tensor_flat_defs.ml.   *)
(*    Its integral is a plain integral: it is unspecified when f is not      *)
(*    integrable.                                                            *)
(*  - That f is measurable is (lift o f) measurable_on (:real^2)             *)
(*    (Lebesgue).                                                            *)
(*  - The theorem states two facts: integrability against the Gaussian is    *)
(*    equivalent to angular integrability, and under it the integrals are    *)
(*    related.                                                               *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_angular_polar.ml";;
needs "Tensor/oai_linear_algebra_spectral_books_gaussian_absolute.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_GAUSSIAN_MUL_INTEGRAL_EQ_ANGULAR = prove
 (`!f:real^2->real.
        (lift o f) measurable_on (:real^2) /\
        (!t x. &0 < t ==> f(t % x) = t * f x)
        ==> (oai_linear_algebra_spectral_books_std_gaussian_integrable f <=>
             rh_angular_integrable f) /\
            (rh_angular_integrable f
             ==> sqrt(&2 * pi) *
                 oai_linear_algebra_spectral_books_std_gaussian_integral f =
                 rh_angular_integral f)`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(f:real^2->real)(vec 0) = &0` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPECL [`&2`; `vec 0:real^2`]) THEN
    REWRITE_TAC[VECTOR_MUL_RZERO] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!r t. &0 <= drop r
          ==> drop r % lift(exp(--(norm(Cx(drop r) * cexp(ii * Cx(drop t)))
                                    pow 2 / &2)) *
                            f(Cx(drop r) * cexp(ii * Cx(drop t)))) =
              (drop r pow 2 * exp(--(drop r pow 2 / &2))) %
              lift(f(vector[cos(drop t); sin(drop t)]))`
  ASSUME_TAC THENL [ASM_SMT_TAC
    [OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_POLAR_INNER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!r t. &0 <= drop r
          ==> drop r %
              lift(norm(lift(exp(--(norm(Cx(drop r) * cexp(ii * Cx(drop t)))
                                     pow 2 / &2)) *
                             f(Cx(drop r) * cexp(ii * Cx(drop t)))))) =
              (drop r pow 2 * exp(--(drop r pow 2 / &2))) %
              lift(abs(f(vector[cos(drop t); sin(drop t)])))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[NORM_LIFT; REAL_ABS_MUL; REAL_ABS_EXP] THEN
    MATCH_MP_TAC OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_POLAR_INNER
      THEN
    ASM_SIMP_TAC[REAL_ABS_MUL; REAL_ABS_0; REAL_ARITH `&0 < r ==> abs r = r`];
    ALL_TAC] THEN
  REWRITE_TAC[oai_linear_algebra_spectral_books_std_gaussian_integrable] THEN
  SUBGOAL_THEN
   `(\u:real^2. lift(exp(--(norm u pow 2 / &2)) * f u))
    measurable_on (:real^2)`
  ASSUME_TAC THENL
   [REWRITE_TAC[LIFT_CMUL] THEN
    MP_TAC(ISPECL [`\u:real^2. lift(exp(--(norm u pow 2 / &2)))`;
                   `lift o (f:real^2->real)`; `(:real^2)`]
      MEASURABLE_ON_DROP_MUL) THEN
    REWRITE_TAC[LIFT_DROP; o_THM] THEN
    ASM_SMT_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_NORMALIZER;
      ABSOLUTELY_INTEGRABLE_MEASURABLE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_angular_integrable f <=>
    (\t:real^1. lift((f:real^2->real)(vector[cos(drop t); sin(drop t)])))
    absolutely_integrable_on interval[vec 0,lift(&2 * pi)]`
  ASSUME_TAC THENL
   [REWRITE_TAC[rh_angular_integrable; ABSOLUTELY_REAL_INTEGRABLE_ON;
                IMAGE_LIFT_REAL_INTERVAL; LIFT_NUM; o_DEF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\u:real^2. lift(exp(--(norm u pow 2 / &2)) * f u))
    absolutely_integrable_on (:real^2) <=>
    rh_angular_integrable f`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN EQ_TAC THEN DISCH_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP FUBINI_POLAR) THEN REWRITE_TAC[] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `?r0:real^1.
          &1 <= drop r0 /\ drop r0 <= &2 /\
          (\t. drop r0 %
               lift(exp(--(norm(Cx(drop r0) * cexp(ii * Cx(drop t))) pow 2 /
                           &2)) *
                    f(Cx(drop r0) * cexp(ii * Cx(drop t)))))
          absolutely_integrable_on interval[vec 0,lift(&2 * pi)]`
      STRIP_ASSUME_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `interval[lift(&1),lift(&2)]` o
          MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] NEGLIGIBLE_SUBSET)) THEN
        ASM_SMT_TAC[NEGLIGIBLE_INTERVAL; IN_INTERVAL_1; LIFT_DROP;
          INTERVAL_EQ_EMPTY_1];
        ALL_TAC] THEN
      SUBGOAL_THEN `&0 < drop(r0:real^1) pow 2 * exp(--(drop r0 pow 2 / &2))`
      ASSUME_TAC THENL
       [ASM_SMT_TAC[REAL_LT_MUL; REAL_EXP_POS_LT];
        ALL_TAC] THEN
      SUBGOAL_THEN `&0 <= drop(r0:real^1)` ASSUME_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        can (find_term ((=) `r0:real^1`)) (concl th) &&
        can (find_term ((=) `(absolutely_integrable_on):
              (real^1->real^1)->(real^1->bool)->bool`)) (concl th))) THEN
      ASM_SIMP_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `inv(drop(r0:real^1) pow 2 *
                                   exp(--(drop r0 pow 2 / &2)))` o
                 MATCH_MP ABSOLUTELY_INTEGRABLE_CMUL) THEN
      ASM_SIMP_TAC[VECTOR_MUL_ASSOC; REAL_MUL_LINV; REAL_LT_IMP_NZ;
        VECTOR_MUL_LID];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(\t:real^1. lift(abs((f:real^2->real)
                    (vector[cos(drop t); sin(drop t)]))))
      absolutely_integrable_on interval[vec 0,lift(&2 * pi)]`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP ABSOLUTELY_INTEGRABLE_NORM) THEN
      REWRITE_TAC[NORM_LIFT];
      ALL_TAC] THEN
    ASM_SIMP_TAC[FUBINI_TONELLI_POLAR] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(MESON[NEGLIGIBLE_EMPTY]
        `(s:real^1->bool) = {} ==> negligible s`) THEN
      REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM] THEN
      X_GEN_TAC `r:real^1` THEN ASM_CASES_TAC `&0 <= drop(r:real^1)` THEN
      ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_CMUL];
      ALL_TAC] THEN
    MATCH_MP_TAC INTEGRABLE_EQ THEN
    EXISTS_TAC
     `\r:real^1.
        drop(integral (interval[vec 0,lift(&2 * pi)])
               (\t. lift(abs((f:real^2->real)
                        (vector[cos(drop t); sin(drop t)]))))) %
        lift(drop r pow 2 * exp(--(drop r pow 2 / &2)))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[IN_ELIM_THM; INTEGRAL_CMUL;
        ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE; GSYM DROP_EQ; DROP_CMUL;
        LIFT_DROP] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC INTEGRABLE_CMUL THEN ASM_SMT_TAC
       [OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_RADIAL_LIFT;
        OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_RADIAL_2;
        integrable_on]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `rh_angular_integrable f` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\u:real^2. lift(exp(--(norm u pow 2 / &2)) * f u))
    absolutely_integrable_on (:real^2)`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && type_of(lhand(concl th)) = `:bool`)) THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && type_of(lhand(concl th)) = `:bool`)) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FUBINI_POLAR) THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(\t. (f:real^2->real)(vector[cos t; sin t])) real_integrable_on
                real_interval[&0,&2 * pi]` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_INTEGRABLE_ON; IMAGE_LIFT_REAL_INTERVAL; LIFT_NUM; o_DEF;
      ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[rh_angular_integral] THEN
  ABBREV_TAC `C = real_integral (real_interval[&0,&2 * pi])
                    (\t. (f:real^2->real)(vector[cos t; sin t]))` THEN
  SUBGOAL_THEN
   `integral (interval[vec 0,lift(&2 * pi)])
      (\t:real^1. lift((f:real^2->real)(vector[cos(drop t); sin(drop t)]))) =
    lift C`
  ASSUME_TAC THENL
   [EXPAND_TAC "C" THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP REAL_INTEGRAL) THEN
    ASM_SIMP_TAC[IMAGE_LIFT_REAL_INTERVAL; LIFT_NUM; o_DEF; LIFT_DROP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `integral (:real^2) (\u. lift(exp(--(norm u pow 2 / &2)) * f u)) =
    lift((sqrt(&2 * pi) / &2) * C)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (let tm = `(:real^2)` in fun th ->
      can (find_term ((=) tm)) (concl th) &&
      is_eq(concl th))) THEN
    TRANS_TAC EQ_TRANS
     `integral {r:real^1 | &0 <= drop r}
        (\r. C % lift(drop r pow 2 * exp(--(drop r pow 2 / &2))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC INTEGRAL_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM; INTEGRAL_CMUL;
        ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE] THEN
      REWRITE_TAC[GSYM LIFT_CMUL; REAL_MUL_SYM];
      MP_TAC(MATCH_MP
        OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_RADIAL_LIFT
        OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_RADIAL_2) THEN
      DISCH_THEN(MP_TAC o SPEC `C:real` o MATCH_MP HAS_INTEGRAL_CMUL) THEN
      ASM_SMT_TAC[INTEGRAL_UNIQUE; LIFT_CMUL]];
    ALL_TAC] THEN
  REWRITE_TAC[oai_linear_algebra_spectral_books_std_gaussian_integral] THEN
  SUBGOAL_THEN
   `(\u:real^2. lift(exp(--(norm u pow 2 / &2)) / (&2 * pi) * f u)) =
    (\u. inv(&2 * pi) % lift(exp(--(norm u pow 2 / &2)) * f u))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[LIFT_CMUL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_CMUL; DROP_CMUL; LIFT_DROP;
    ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE] THEN
  SUBGOAL_THEN `sqrt(&2 * pi) pow 2 = &2 * pi` MP_TAC THENL
   [MATCH_MP_TAC SQRT_POW_2 THEN MP_TAC PI_POS THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC PI_POS THEN CONV_TAC REAL_FIELD);;
