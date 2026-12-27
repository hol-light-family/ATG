(* ========================================================================= *)
(* Gaussian mean width of segments and triangles: three vertices (repeated   *)
(* or collinear vertices allowed) have mean width their half-perimeter, and  *)
(* a segment has mean width its length.                                      *)
(*                                                                           *)
(* Encoding as in Tensor/oai_linear_algebra_spectral_books_width.ml (the     *)
(* plane, real^2).                                                           *)
(*                                                                           *)
(* Priority: real (prioritize_real).                                         *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/oai_linear_algebra_spectral_books_width.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The normalized Gaussian integral of abs(u dot x) is 2 norm x.             *)
(* ------------------------------------------------------------------------- *)

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_TRIANGLE_WIDTH_SIN_VALUES = prove
 (`sin(&3 * pi / &2) = -- &1 /\ sin(&2 * pi) = &0`,
  ASM_SMT_TAC[SIN_PERIODIC_PI; SIN_PI2; SIN_0]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_TRIANGLE_WIDTH_ABS_COS = prove
 (`((\t. abs(cos t)) has_real_integral &4) (real_interval[&0,&2 * pi])`,
  MP_TAC PI_POS THEN DISCH_TAC THEN
  SUBGOAL_THEN `&4 = (&1 + &2) + &1` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC HAS_REAL_INTEGRAL_COMBINE THEN EXISTS_TAC `&3 * pi / &2` THEN
  REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC HAS_REAL_INTEGRAL_COMBINE THEN EXISTS_TAC `pi / &2` THEN
    REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC HAS_REAL_INTEGRAL_EQ THEN EXISTS_TAC `cos` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_SMT_TAC[COS_POS_PI_LE];
        MP_TAC(ISPECL [`sin`; `cos`; `&0`; `pi / &2`]
          REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
        REWRITE_TAC[SIN_PI2; SIN_0; REAL_SUB_RZERO] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_SMT_TAC[HAS_REAL_DERIVATIVE_ATREAL_WITHIN;
          HAS_REAL_DERIVATIVE_SIN]];
      MATCH_MP_TAC HAS_REAL_INTEGRAL_EQ THEN EXISTS_TAC `\t. --(cos t)` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN
        MP_TAC(SPEC `x - pi` COS_POS_PI_LE) THEN
        ASM_SMT_TAC[COS_PERIODIC_PI];
        MP_TAC(ISPECL [`\t. --(sin t)`; `\t. --(cos t)`; `pi / &2`;
                       `&3 * pi / &2`] REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
        ASM_SMT_TAC[SIN_PI2; OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_TRIANGLE_WIDTH_SIN_VALUES;
          HAS_REAL_DERIVATIVE_ATREAL_WITHIN; HAS_REAL_DERIVATIVE_NEG; HAS_REAL_DERIVATIVE_SIN]]];
    MATCH_MP_TAC HAS_REAL_INTEGRAL_EQ THEN EXISTS_TAC `cos` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN
      CONV_TAC SYM_CONV THEN REWRITE_TAC[REAL_ABS_REFL] THEN
      MP_TAC(SPEC `x - &2 * pi` COS_POS_PI_LE) THEN
      ASM_SMT_TAC[COS_PERIODIC];
      MP_TAC(ISPECL [`sin`; `cos`; `&3 * pi / &2`; `&2 * pi`]
        REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
      ASM_SMT_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_TRIANGLE_WIDTH_SIN_VALUES;
        HAS_REAL_DERIVATIVE_ATREAL_WITHIN; HAS_REAL_DERIVATIVE_SIN]]]);;
let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_TRIANGLE_WIDTH_ABS_E1 = prove
 (`sqrt(&2 * pi) *
   oai_linear_algebra_spectral_books_std_gaussian_integral
     (\u:real^2. abs(u$1)) = &2`,
  MP_TAC(ISPECL [`\u:real^2. abs(u$1)`; `&1`]
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRAL_POLAR) THEN
  REWRITE_TAC[VECTOR_2] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON THEN
      MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
      X_GEN_TAC `x:real^2` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[GSYM REAL_CONTINUOUS_CONTINUOUS1; REAL_CONTINUOUS_ABS;
        REAL_CONTINUOUS_AT_COMPONENT; DIMINDEX_2; ARITH];
      REWRITE_TAC[REAL_ABS_ABS; REAL_MUL_LID; COMPONENT_LE_NORM];
      ASM_SMT_TAC[VECTOR_MUL_COMPONENT; REAL_ABS_MUL]];
    ASM_SMT_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_TRIANGLE_WIDTH_ABS_COS; REAL_INTEGRAL_UNIQUE]]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_NORMALIZED_INTEGRAL_ABS_INNER = prove
 (`!x:real^2.
        sqrt(&2 * pi) *
        oai_linear_algebra_spectral_books_std_gaussian_integral
          (\u. abs(u dot x)) =
        &2 * norm x`,
  GEN_TAC THEN ASM_CASES_TAC `x:real^2 = vec 0` THENL
   [ASM_REWRITE_TAC[DOT_RZERO; REAL_ABS_NUM; NORM_0; REAL_MUL_RZERO;
                    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRAL_CONST];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`x:real^2`; `norm(x:real^2) % basis 1:real^2`]
    ORTHOGONAL_TRANSFORMATION_EXISTS) THEN
  ANTS_TAC THENL
   [SIMP_TAC[NORM_MUL; REAL_ABS_NORM; NORM_BASIS; DIMINDEX_2; ARITH;
             REAL_MUL_RID];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:real^2->real^2` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`q:real^2->real^2`;
                 `\u:real^2. abs(u dot (q:real^2->real^2) x)`]
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRAL_ORTHOGONAL) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRABLE_ABS;
     OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRABLE_INNER];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\u:real^2. abs(u dot (q:real^2->real^2) x)) o q =
                (\u. abs(u dot x))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN
    ASM_MESON_TAC[orthogonal_transformation];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  ASM_SIMP_TAC[DOT_RMUL; REAL_ABS_MUL; REAL_ABS_NORM; DOT_BASIS; DIMINDEX_2; ARITH] THEN
  MP_TAC(ISPECL [`\u:real^2. abs(u$1)`; `norm(x:real^2)`]
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRAL_CMUL) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRABLE_ABS THEN
    MP_TAC(ISPEC `basis 1:real^2`
      OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRABLE_INNER) THEN
    SIMP_TAC[DOT_BASIS; DIMINDEX_2; ARITH];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ONCE_REWRITE_TAC[REAL_ARITH `s * n * g:real = n * (s * g)`] THEN
  REWRITE_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_TRIANGLE_WIDTH_ABS_E1] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The mean width of a triangle and of a segment.                            *)
(* ------------------------------------------------------------------------- *)

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_MEAN_WIDTH_TRIANGLE = prove
 (`!a b c:real^2.
        oai_linear_algebra_spectral_books_mean_width {a,b,c} =
        (dist(a,b) + dist(b,c) + dist(c,a)) / &2`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[oai_linear_algebra_spectral_books_mean_width] THEN
  ABBREV_TAC `h = oai_linear_algebra_spectral_books_support {a,b,c:real^2}` THEN
  SUBGOAL_THEN
   `!u:real^2. h u + h(--u) =
               inv(&2) * (abs(u dot (a - b)) +
                          (abs(u dot (b - c)) + abs(u dot (c - a))))`
  ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "h" THEN
    SIMP_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SUPPORT_INSERT; FINITE_INSERT; FINITE_EMPTY;
      NOT_INSERT_EMPTY; OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SUPPORT_SING; DOT_LNEG; DOT_RSUB] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `oai_linear_algebra_spectral_books_std_gaussian_integrable h`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_INTEGRABLE_SUPPORT;
      FINITE_INSERT; FINITE_EMPTY; NOT_INSERT_EMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v:real^2. oai_linear_algebra_spectral_books_std_gaussian_integrable
                 (\u. abs(u dot v))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRABLE_ABS;
     OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRABLE_INNER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real^2->real`; `\u:real^2. h(--u):real`]
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRAL_ADD) THEN
  ASM_SIMP_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRAL_REFLECT] THEN
  ASM_SIMP_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRAL_CMUL;
               OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRAL_ADD;
               OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRABLE_ADD] THEN
  MAP_EVERY (fun t -> MP_TAC(SPEC t
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_NORMALIZED_INTEGRAL_ABS_INNER))
   [`a - b:real^2`; `b - c:real^2`; `c - a:real^2`] THEN
  REWRITE_TAC[dist] THEN CONV_TAC REAL_RING);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_MEAN_WIDTH_PAIR = prove
 (`!a b:real^2.
        oai_linear_algebra_spectral_books_mean_width {a,b} = dist(a,b)`,
  ASM_SMT_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_MEAN_WIDTH_TRIANGLE; INSERT_INSERT; DIST_REFL;
    DIST_SYM]);;
