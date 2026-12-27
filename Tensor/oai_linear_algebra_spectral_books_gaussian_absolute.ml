(* ========================================================================= *)
(* The standard Gaussian measure of the plane real^2 used by the files       *)
(* oai_linear_algebra_spectral_books_*.ml (in Tensor/ and RH/).              *)
(*                                                                           *)
(* The Gaussian measures are given through their densities:                  *)
(*   oai_linear_algebra_spectral_books_std_gaussian_integral f               *)
(*     = integral over real^2 of exp(--(norm u pow 2 / 2)) / (2 pi) f u,     *)
(*   the integral of f against the standard Gaussian of the plane;           *)
(*   oai_linear_algebra_spectral_books_std_gaussian_integrable f is          *)
(*   integrability of f against it, i.e. absolute integrability of the       *)
(*   weighted function;                                                      *)
(*   oai_linear_algebra_spectral_books_std_gaussian_real_integral f          *)
(*     = real_integral of exp(--(x pow 2 / 2)) f x, divided by sqrt(2 pi),   *)
(*   the integral against the standard Gaussian of the real line.            *)
(* Statements about almost every direction are statements up to Lebesgue     *)
(* negligible sets (the density is positive).                                *)
(*                                                                           *)
(* The basic Gaussian facts used by these files are stated here, with one    *)
(* polar lemma: for a measurable, positively homogeneous function f of       *)
(* degree one and linear growth, sqrt(2 pi) times the Gaussian integral of   *)
(* f is half the integral of t |-> f(cos t, sin t) over [0, 2 pi]            *)
(* (OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRAL_POLAR, from      *)
(* FUBINI_POLAR); it gives the circle formula for mean width.                *)
(*                                                                           *)
(* Priority: real (prioritize_real).                                         *)
(* ========================================================================= *)
(* Pruned for this repository: 51 of the 58 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Multivariate/measure.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Multivariate/poisson_summation.ml";;
needs "Tensor/tr_shared_gaussian_absolute.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Definitions.                                                              *)
(* ------------------------------------------------------------------------- *)

let oai_linear_algebra_spectral_books_std_gaussian_integral = new_definition
 `oai_linear_algebra_spectral_books_std_gaussian_integral (f:real^2->real) =
    drop(integral (:real^2)
           (\u. lift((exp(--(norm u pow 2 / &2)) / (&2 * pi)) * f u)))`;;

let oai_linear_algebra_spectral_books_std_gaussian_integrable = new_definition
 `oai_linear_algebra_spectral_books_std_gaussian_integrable (f:real^2->real) <=>
    (\u. lift(exp(--(norm u pow 2 / &2)) * f u)) absolutely_integrable_on
    (:real^2)`;;

let oai_linear_algebra_spectral_books_std_gaussian_real_integral = new_definition
 `oai_linear_algebra_spectral_books_std_gaussian_real_integral (f:real->real) =
    real_integral (:real) (\x. exp(--(x pow 2 / &2)) * f x) / sqrt(&2 * pi)`;;

let oai_linear_algebra_spectral_books_std_gaussian_real_integrable =
 new_definition
 `oai_linear_algebra_spectral_books_std_gaussian_real_integrable (f:real->real) <=>
    (\x. exp(--(x pow 2 / &2)) * f x) absolutely_real_integrable_on (:real)`;;

(* ------------------------------------------------------------------------- *)
(* The normalizing constant.                                                 *)
(* ------------------------------------------------------------------------- *)

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_HALFLINE_INTERVAL = prove
 (`is_realinterval {x | &0 <= x}`,
  REWRITE_TAC[is_realinterval; IN_ELIM_THM] THEN REAL_ARITH_TAC);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_EVEN_HALF = prove
 (`!f i. (f has_real_integral i) (:real) /\ (!x. f(--x) = f x)
         ==> (f has_real_integral (i / &2)) {x | &0 <= x}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real->real`; `(:real)`; `{x:real | &0 <= x}`]
    REAL_INTEGRABLE_ON_SUBINTERVAL_GEN) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SUBSET_UNIV; OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_HALFLINE_INTERVAL] THEN
    ASM_MESON_TAC[real_integrable_on];
    ALL_TAC] THEN
  REWRITE_TAC[real_integrable_on] THEN DISCH_THEN(X_CHOOSE_TAC `j:real`) THEN
  SUBGOAL_THEN `i = j + j` SUBST1_TAC THENL
   [MATCH_MP_TAC HAS_REAL_INTEGRAL_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`f:real->real`; `(:real)`] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(:real) = {x | &0 <= x} UNION IMAGE (--) {x | &0 <= x}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_UNION; IN_IMAGE; IN_UNIV; IN_ELIM_THM;
        REAL_ARITH `x:real = --y <=> --x = y`; UNWIND_THM1] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC HAS_REAL_INTEGRAL_UNION THEN
    ASM_REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_REFLECT_GEN; ETA_AX] THEN
    MATCH_MP_TAC REAL_NEGLIGIBLE_SUBSET THEN EXISTS_TAC `{&0}` THEN
    ASM_SMT_TAC[REAL_NEGLIGIBLE_SING; IN_IMAGE];
    ASM_REWRITE_TAC[REAL_ARITH `(j + j) / &2 = j`]]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_GAUSS_LINE = prove
 (`((\x. exp(--(x pow 2 / &2))) has_real_integral sqrt(&2 * pi)) (:real)`,
  MP_TAC(SPEC `&1 / &2` HAS_REAL_INTEGRAL_GAUSSIAN) THEN
  REWRITE_TAC[REAL_ARITH `&1 / &2 * x pow 2 = x pow 2 / &2`;
              REAL_ARITH `pi / (&1 / &2) = &2 * pi`] THEN
  DISCH_THEN MATCH_MP_TAC THEN REAL_ARITH_TAC);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_MOMENT_BOUND = prove
 (`!x. &0 < abs x ==> abs(x * exp(--(x pow 2 / &2))) <= &2 / abs x`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[REAL_ABS_MUL; REAL_ABS_EXP; REAL_LE_RDIV_EQ] THEN
  SUBGOAL_THEN `(abs x * exp(--(x pow 2 / &2))) * abs x =
                x pow 2 * exp(--(x pow 2 / &2))` SUBST1_TAC THENL
   [ASM_SMT_TAC[REAL_POW_2];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_POW_2; REAL_EXP_NEG; REAL_EXP_LE_X;
    real_div; REAL_LE_LDIV_EQ]);;
let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_MOMENT_LIMITS = prove
 (`((\x. x * exp(--(x pow 2 / &2))) ---> &0) at_posinfinity /\
   ((\x. x * exp(--(x pow 2 / &2))) ---> &0) at_neginfinity`,
  REWRITE_TAC[REALLIM_AT_POSINFINITY; REALLIM_AT_NEGINFINITY; REAL_SUB_RZERO] THEN
  CONJ_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THENL
   [EXISTS_TAC `&2 / e + &1`; EXISTS_TAC `--(&2 / e + &1)`] THEN
  (X_GEN_TAC `x:real` THEN REWRITE_TAC[real_ge] THEN DISCH_TAC THEN
   SUBGOAL_THEN `&0 < &2 / e` ASSUME_TAC THENL
    [ASM_SIMP_TAC[REAL_LT_DIV; REAL_OF_NUM_LT; ARITH]; ALL_TAC] THEN
   SUBGOAL_THEN `&2 / e < abs x /\ &0 < abs x` STRIP_ASSUME_TAC THENL
    [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
   TRANS_TAC REAL_LET_TRANS `&2 / abs x` THEN
   ASM_SIMP_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_MOMENT_BOUND; REAL_LT_LDIV_EQ] THEN
   UNDISCH_TAC `&2 / e < abs x` THEN ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN
   REAL_ARITH_TAC));;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_MOMENT2_LINE = prove
 (`((\x. x pow 2 * exp(--(x pow 2 / &2))) has_real_integral sqrt(&2 * pi))
   (:real)`,
  MP_TAC(ISPECL [`\x:real. x * exp(--(x pow 2 / &2))`;
                 `\x:real. exp(--(x pow 2 / &2)) -
                           x pow 2 * exp(--(x pow 2 / &2))`;
                 `&0`; `&0`] HAS_REAL_INTEGRAL_DERIVATIVE_UNIV) THEN
  REWRITE_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_MOMENT_LIMITS; REAL_SUB_REFL] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `x:real` THEN REAL_DIFF_TAC THEN CONV_TAC REAL_FIELD;
    DISCH_TAC] THEN
  MP_TAC(MATCH_MP HAS_REAL_INTEGRAL_SUB
    (CONJ OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_GAUSS_LINE (ASSUME
      `((\x. exp(--(x pow 2 / &2)) - x pow 2 * exp(--(x pow 2 / &2)))
        has_real_integral &0) (:real)`))) THEN
  ASM_SMT_TAC[HAS_REAL_INTEGRAL_EQ]);;
let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_RADIAL_2 = prove
 (`((\x. x pow 2 * exp(--(x pow 2 / &2))) has_real_integral sqrt(&2 * pi) / &2)
   {x | &0 <= x}`,
  MATCH_MP_TAC OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_EVEN_HALF THEN
  REWRITE_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_MOMENT2_LINE; REAL_POW_NEG; ARITH]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_IMAGE_LIFT_HALF = prove
 (`IMAGE lift {x | &0 <= x} = {r:real^1 | &0 <= drop r}`,
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
  MESON_TAC[LIFT_DROP]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_RADIAL_LIFT = prove
 (`!f i. (f has_real_integral i) {x | &0 <= x}
         ==> ((\r:real^1. lift(f(drop r))) has_integral lift i)
             {r:real^1 | &0 <= drop r}`,
  REWRITE_TAC[has_real_integral; OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_IMAGE_LIFT_HALF; o_DEF]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_POLAR_POINT = prove
 (`!r t. Cx r * cexp(ii * Cx t) = r % vector[cos t; sin t]`,
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_MUL_COMPONENT; VECTOR_2; GSYM RE_DEF;
    GSYM IM_DEF; RE_MUL_CX; IM_MUL_CX; RE_CEXP; IM_CEXP; RE_MUL_II; IM_MUL_II; RE_CX; IM_CX;
    REAL_NEG_0; REAL_EXP_0; REAL_MUL_LID]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_NORM_POLAR = prove
 (`!r t. norm(Cx r * cexp(ii * Cx t)) = abs r`,
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; NORM_CEXP_II; REAL_MUL_RID]);;
let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_RADIAL_ABS_INTEGRABLE = prove
 (`!g:real->real.
        (\u:real^2. lift(g(norm u))) measurable_on (:real^2) /\
        (\r:real^1. lift(drop r * abs(g(drop r)))) integrable_on
        {r | &0 <= drop r}
        ==> (\u:real^2. lift(g(norm u))) absolutely_integrable_on (:real^2)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[FUBINI_TONELLI_POLAR; OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_NORM_POLAR;
    NORM_LIFT] THEN CONJ_TAC THENL
   [MATCH_MP_TAC(MESON[NEGLIGIBLE_EMPTY]
      `s = {} ==> negligible(s:real^1->bool)`) THEN
    ASM_SIMP_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY; ABSOLUTELY_INTEGRABLE_CONST];
    ALL_TAC] THEN
  SIMP_TAC[INTEGRAL_CONST; CONTENT_1; DROP_VEC; LIFT_DROP; REAL_LE_MUL; REAL_POS; PI_POS_LE;
    REAL_SUB_RZERO] THEN
  MATCH_MP_TAC INTEGRABLE_EQ THEN
  EXISTS_TAC `\r:real^1. (&2 * pi) % lift(drop r * abs(g(drop r)))` THEN
  ASM_SIMP_TAC[INTEGRABLE_CMUL; IN_ELIM_THM] THEN
  ASM_SMT_TAC[LIFT_CMUL]);;
let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_CONTINUOUS_RADIAL = prove
 (`!g:real->real. g real_continuous_on (:real)
                  ==> (\u:real^2. lift(g(norm u))) measurable_on (:real^2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\u:real^2. lift(g(norm u))) =
                (lift o g o drop) o (lift o norm)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
  ASM_SMT_TAC[MEASURABLE_ON_COMPOSE_CONTINUOUS; CONTINUOUS_IMP_MEASURABLE_ON;
    CONTINUOUS_ON_LIFT_NORM; REAL_CONTINUOUS_ON; IMAGE_LIFT_UNIV]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_EXP_CONTINUOUS = prove
 (`(\x. exp(--(x pow 2 / &2))) real_continuous_on (:real) /\
   (\x. exp(--(x pow 2 / &2)) * x) real_continuous_on (:real)`,
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [SUBGOAL_THEN `(\x. exp(--(x pow 2 / &2))) = exp o (\x. --(x pow 2 / &2))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN
    ASM_SIMP_TAC[REAL_CONTINUOUS_ON_EXP; REAL_CONTINUOUS_ON_NEG; real_div; REAL_CONTINUOUS_ON_RMUL;
      REAL_CONTINUOUS_ON_POW; REAL_CONTINUOUS_ON_ID];
    ASM_SMT_TAC[REAL_CONTINUOUS_ON_MUL; REAL_CONTINUOUS_ON_ID]]);;
let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_NORMALIZER_ABS = prove
 (`(\u:real^2. lift(exp(--(norm u pow 2 / &2)))) absolutely_integrable_on
   (:real^2)`,
  MATCH_MP_TAC OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_RADIAL_ABS_INTEGRABLE THEN
  CONJ_TAC THENL
   [MP_TAC(ISPEC `\x:real. exp(--(x pow 2 / &2))` OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_CONTINUOUS_RADIAL) THEN
    REWRITE_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_EXP_CONTINUOUS];
    REWRITE_TAC[REAL_ABS_EXP] THEN ASM_SMT_TAC[HAS_INTEGRAL_INTEGRABLE;
      OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_RADIAL_LIFT;
      TR_SHARED_GAUSSIAN_ABSOLUTE_HALFLINE]]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_INTEGRABLE_NORM_ABS = prove
 (`(\u:real^2. lift(exp(--(norm u pow 2 / &2)) * norm u))
   absolutely_integrable_on (:real^2)`,
  MATCH_MP_TAC OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_RADIAL_ABS_INTEGRABLE THEN
  CONJ_TAC THENL
   [MP_TAC(ISPEC `\x:real. exp(--(x pow 2 / &2)) * x` OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_CONTINUOUS_RADIAL) THEN
    REWRITE_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_EXP_CONTINUOUS];
    MATCH_MP_TAC INTEGRABLE_EQ THEN
    EXISTS_TAC `\r:real^1. lift(drop r pow 2 * exp(--(drop r pow 2 / &2)))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
      ASM_SIMP_TAC[REAL_ABS_MUL; REAL_ABS_EXP;
                   REAL_ARITH `&0 <= x ==> abs x = x`] THEN
      REAL_ARITH_TAC;
      MATCH_MP_TAC HAS_INTEGRAL_INTEGRABLE THEN
      EXISTS_TAC `lift(sqrt(&2 * pi) / &2)` THEN
      MP_TAC(MATCH_MP OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_RADIAL_LIFT OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_RADIAL_2) THEN REWRITE_TAC[]]]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_POLAR_INNER = prove
 (`!f:real^2->real r t.
        f(vec 0) = &0 /\ (!r x. &0 < r ==> f(r % x) = r * f x) /\ &0 <= r
        ==> r % lift(exp(--(norm(Cx r * cexp(ii * Cx t)) pow 2 / &2)) *
                     f(Cx r * cexp(ii * Cx t))) =
            (r pow 2 * exp(--(r pow 2 / &2))) % lift(f(vector[cos t; sin t]))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_NORM_POLAR; OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_POLAR_POINT; REAL_POW2_ABS] THEN
  ASM_CASES_TAC `r = &0` THENL
   [ASM_REWRITE_TAC[VECTOR_MUL_LZERO; REAL_ARITH `&0 pow 2 = &0`; REAL_MUL_LZERO];
    ASM_SMT_TAC[LIFT_CMUL]]);;
let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_W_EQ = prove
 (`!f:real^2->real.
        (\u. lift((exp(--(norm u pow 2 / &2)) / (&2 * pi)) * f u)) =
        (\u. inv(&2 * pi) % lift(exp(--(norm u pow 2 / &2)) * f u))`,
  ASM_SMT_TAC[LIFT_CMUL]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_W_INTEGRABLE = prove
 (`!f:real^2->real.
        oai_linear_algebra_spectral_books_std_gaussian_integrable f
        ==> (\u. lift((exp(--(norm u pow 2 / &2)) / (&2 * pi)) * f u))
            absolutely_integrable_on (:real^2)`,
  ASM_SMT_TAC[oai_linear_algebra_spectral_books_std_gaussian_integrable;
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_W_EQ; ABSOLUTELY_INTEGRABLE_CMUL]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_INTEGRAL_SCALE = prove
 (`!f:real^2->real.
        oai_linear_algebra_spectral_books_std_gaussian_integrable f
        ==> oai_linear_algebra_spectral_books_std_gaussian_integral f =
            inv(&2 * pi) *
            drop(integral (:real^2) (\u. lift(exp(--(norm u pow 2 / &2)) * f u)))`,
  ASM_SMT_TAC[oai_linear_algebra_spectral_books_std_gaussian_integral;
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_W_EQ;
    ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE;
    oai_linear_algebra_spectral_books_std_gaussian_integrable; INTEGRAL_CMUL; DROP_CMUL]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_MUL_MAX = prove
 (`!c a b. &0 <= c ==> c * max a b = max (c * a) (c * b)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[real_max] THEN
  ASM_SMT_TAC[REAL_LE_LMUL]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_REFLECT = prove
 (`!f:real^2->real.
        (oai_linear_algebra_spectral_books_std_gaussian_integrable (\u. f(--u)) <=>
         oai_linear_algebra_spectral_books_std_gaussian_integrable f) /\
        oai_linear_algebra_spectral_books_std_gaussian_integral (\u. f(--u)) =
        oai_linear_algebra_spectral_books_std_gaussian_integral f`,
  GEN_TAC THEN
  SUBGOAL_THEN `IMAGE (--) (:real^2) = (:real^2)` ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN MESON_TAC[VECTOR_NEG_NEG];
    ALL_TAC] THEN
  REWRITE_TAC[oai_linear_algebra_spectral_books_std_gaussian_integrable;
              oai_linear_algebra_spectral_books_std_gaussian_integral] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`\u:real^2. lift(exp(--(norm u pow 2 / &2)) * f u)`;
                   `(:real^2)`] ABSOLUTELY_INTEGRABLE_REFLECT_GEN) THEN
    ASM_REWRITE_TAC[NORM_NEG];
    MP_TAC(ISPECL [`\u:real^2. lift((exp(--(norm u pow 2 / &2)) / (&2 * pi)) *
                                    f u)`;
                   `(:real^2)`] INTEGRAL_REFLECT_GEN) THEN
    ASM_REWRITE_TAC[NORM_NEG] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC]);;
let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_SEQ_POSINFINITY = prove
 (`!k:real->real l.
        (!s. (!n. &n <= s n) ==> ((\n. k(s n)) ---> l) sequentially)
        ==> (k ---> l) at_posinfinity`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REALLIM_AT_POSINFINITY] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  PURE_REWRITE_TAC[NOT_EXISTS_THM; NOT_FORALL_THM; NOT_IMP; real_ge;
                   REAL_NOT_LT] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN `n:num` o SPEC `&n`) THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `s:num->real`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:num->real`) THEN ASM_REWRITE_TAC[REALLIM_SEQUENTIALLY] THEN
  DISCH_THEN(MP_TAC o SPEC `e:real`) THEN
  ASM_SMT_TAC[]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_COMPOSE_POSINFINITY = prove
 (`!k:real->real l s.
        (k ---> l) at_posinfinity /\ (!n. &n <= s n)
        ==> ((\n. k(s n)) ---> l) sequentially`,
  REPEAT GEN_TAC THEN REWRITE_TAC[REALLIM_AT_POSINFINITY; REALLIM_SEQUENTIALLY] THEN
  STRIP_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_SMT_TAC[REAL_ARCH_SIMPLE]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_NORMALIZER = prove
 (`(\u:real^2. lift(exp(--(norm u pow 2 / &2)))) absolutely_integrable_on
   (:real^2) /\
   ((\u:real^2. lift(exp(--(norm u pow 2 / &2)))) has_integral
    lift(&2 * pi)) (:real^2)`,
  SIMP_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_NORMALIZER_ABS;
    HAS_INTEGRAL_INTEGRABLE_INTEGRAL; ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE] THEN
  MP_TAC(ISPEC `\u:complex. lift(exp(--(norm u pow 2 / &2)))` FUBINI_POLAR) THEN
  REWRITE_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_NORMALIZER_ABS; OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_NORM_POLAR; REAL_POW2_ABS] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2 o CONJUNCT2) THEN
  SIMP_TAC[INTEGRAL_CONST; CONTENT_1; DROP_VEC; LIFT_DROP; REAL_LE_MUL; REAL_POS; PI_POS_LE;
    REAL_SUB_RZERO; GSYM LIFT_CMUL] THEN
  REWRITE_TAC[LIFT_CMUL] THEN
  MP_TAC(MATCH_MP
         OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_RADIAL_LIFT
         TR_SHARED_GAUSSIAN_ABSOLUTE_HALFLINE) THEN REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP HAS_INTEGRAL_CMUL) THEN
  ASM_SMT_TAC[LIFT_CMUL; INTEGRAL_UNIQUE; INTEGRAL_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Integrability.                                                            *)
(* ------------------------------------------------------------------------- *)

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRABLE_CONST = prove
 (`!c. oai_linear_algebra_spectral_books_std_gaussian_integrable
         (\u:real^2. c)`,
  GEN_TAC THEN
  REWRITE_TAC[oai_linear_algebra_spectral_books_std_gaussian_integrable] THEN
  ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN REWRITE_TAC[LIFT_CMUL] THEN
  MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_CMUL THEN REWRITE_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_NORMALIZER_ABS]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRABLE_ADD = prove
 (`!f g:real^2->real.
        oai_linear_algebra_spectral_books_std_gaussian_integrable f /\
        oai_linear_algebra_spectral_books_std_gaussian_integrable g
        ==> oai_linear_algebra_spectral_books_std_gaussian_integrable
              (\u. f u + g u)`,
  ASM_SIMP_TAC[oai_linear_algebra_spectral_books_std_gaussian_integrable; REAL_ADD_LDISTRIB;
    LIFT_ADD; ABSOLUTELY_INTEGRABLE_ADD]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRABLE_SUB = prove
 (`!f g:real^2->real.
        oai_linear_algebra_spectral_books_std_gaussian_integrable f /\
        oai_linear_algebra_spectral_books_std_gaussian_integrable g
        ==> oai_linear_algebra_spectral_books_std_gaussian_integrable
              (\u. f u - g u)`,
  ASM_SIMP_TAC[oai_linear_algebra_spectral_books_std_gaussian_integrable; REAL_SUB_LDISTRIB;
    LIFT_SUB; ABSOLUTELY_INTEGRABLE_SUB]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRABLE_CMUL = prove
 (`!f:real^2->real c.
        oai_linear_algebra_spectral_books_std_gaussian_integrable f
        ==> oai_linear_algebra_spectral_books_std_gaussian_integrable
              (\u. c * f u)`,
  REWRITE_TAC[oai_linear_algebra_spectral_books_std_gaussian_integrable] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\u:real^2. lift(exp(--(norm u pow 2 / &2)) * c * f u)) =
    (\u. c % lift(exp(--(norm u pow 2 / &2)) * f u))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[LIFT_CMUL];
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_CMUL THEN ASM_REWRITE_TAC[]]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRABLE_MAX = prove
 (`!f g:real^2->real.
        oai_linear_algebra_spectral_books_std_gaussian_integrable f /\
        oai_linear_algebra_spectral_books_std_gaussian_integrable g
        ==> oai_linear_algebra_spectral_books_std_gaussian_integrable
              (\u. max (f u) (g u))`,
  ASM_SIMP_TAC[oai_linear_algebra_spectral_books_std_gaussian_integrable;
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_MUL_MAX; REAL_EXP_POS_LE;
    ABSOLUTELY_INTEGRABLE_MAX_1]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRABLE_ABS = prove
 (`!f:real^2->real.
        oai_linear_algebra_spectral_books_std_gaussian_integrable f
        ==> oai_linear_algebra_spectral_books_std_gaussian_integrable
              (\u. abs(f u))`,
  REWRITE_TAC[oai_linear_algebra_spectral_books_std_gaussian_integrable] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP ABSOLUTELY_INTEGRABLE_ABS_1) THEN
  REWRITE_TAC[LIFT_DROP; REAL_ABS_MUL; REAL_ABS_EXP]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRABLE_SUM = prove
 (`!f:A->real^2->real k.
        FINITE k /\
        (!i. i IN k
             ==> oai_linear_algebra_spectral_books_std_gaussian_integrable (f i))
        ==> oai_linear_algebra_spectral_books_std_gaussian_integrable
              (\u. sum k (\i. f i u))`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[SUM_CLAUSES;
                OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRABLE_CONST];
    MAP_EVERY X_GEN_TAC [`a:A`; `k:A->bool`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[SUM_CLAUSES; FORALL_IN_INSERT] THEN
    ASM_SMT_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRABLE_ADD]]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRABLE_BOUND = prove
 (`!f g:real^2->real.
        (lift o f) measurable_on (:real^2) /\
        oai_linear_algebra_spectral_books_std_gaussian_integrable g /\
        (!u. abs(f u) <= g u)
        ==> oai_linear_algebra_spectral_books_std_gaussian_integrable f`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[oai_linear_algebra_spectral_books_std_gaussian_integrable] THEN
  MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_ABSOLUTELY_INTEGRABLE THEN
  EXISTS_TAC `\u:real^2. lift(exp(--(norm u pow 2 / &2)) * g u)` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[LIFT_CMUL] THEN MATCH_MP_TAC MEASURABLE_ON_MUL THEN
    ASM_SMT_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_CONTINUOUS_RADIAL;
      OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_EXP_CONTINUOUS; o_DEF];
    ASM_SMT_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE;
      oai_linear_algebra_spectral_books_std_gaussian_integrable];
    ASM_SMT_TAC[NORM_LIFT; LIFT_DROP; REAL_ABS_MUL; REAL_ABS_EXP; REAL_LE_LMUL]]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRABLE_INNER = prove
 (`!a:real^2.
        oai_linear_algebra_spectral_books_std_gaussian_integrable (\u. u dot a)`,
  GEN_TAC THEN
  MATCH_MP_TAC OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRABLE_BOUND THEN
  EXISTS_TAC `\u:real^2. norm(a:real^2) * norm u` THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON THEN
    ONCE_REWRITE_TAC[DOT_SYM] THEN REWRITE_TAC[CONTINUOUS_ON_LIFT_DOT];
    REWRITE_TAC[oai_linear_algebra_spectral_books_std_gaussian_integrable] THEN
    SUBGOAL_THEN
     `(\u:real^2. lift(exp(--(norm u pow 2 / &2)) * norm(a:real^2) * norm u)) =
      (\u. norm a % lift(exp(--(norm u pow 2 / &2)) * norm u))`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[LIFT_CMUL];
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_CMUL THEN
      REWRITE_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_INTEGRABLE_NORM_ABS]];
    ASM_SMT_TAC[NORM_CAUCHY_SCHWARZ_ABS]]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRABLE_NORM = prove
 (`oai_linear_algebra_spectral_books_std_gaussian_integrable
     (\u:real^2. norm u)`,
  REWRITE_TAC[oai_linear_algebra_spectral_books_std_gaussian_integrable;
              OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_INTEGRABLE_NORM_ABS]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRABLE_LINEAR_GROWTH =
 prove
 (`!f:real^2->real a b.
        (lift o f) measurable_on (:real^2) /\
        (!u. abs(f u) <= a + b * norm u)
        ==> oai_linear_algebra_spectral_books_std_gaussian_integrable f`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRABLE_BOUND THEN
  EXISTS_TAC `\u:real^2. a + b * norm u` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRABLE_ADD THEN
  ASM_SMT_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRABLE_CONST;
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRABLE_CMUL;
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRABLE_NORM]);;

(* ------------------------------------------------------------------------- *)
(* The integral: constants, linearity, null sets.                            *)
(* ------------------------------------------------------------------------- *)

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRAL_CONST = prove
 (`!c. oai_linear_algebra_spectral_books_std_gaussian_integral
         (\u:real^2. c) = c`,
  GEN_TAC THEN
  SIMP_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_INTEGRAL_SCALE;
           OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRABLE_CONST] THEN
  SUBGOAL_THEN `(\u:real^2. lift(exp(--(norm u pow 2 / &2)) * c)) =
                (\u. c % lift(exp(--(norm u pow 2 / &2))))` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM LIFT_CMUL; REAL_MUL_SYM]; ALL_TAC] THEN
  MP_TAC OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_NORMALIZER THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[INTEGRAL_CMUL; ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE; DROP_CMUL] THEN
  FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP INTEGRAL_UNIQUE) THEN
  REWRITE_TAC[LIFT_DROP] THEN MP_TAC PI_POS THEN CONV_TAC REAL_FIELD);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRAL_ADD = prove
 (`!f g:real^2->real.
        oai_linear_algebra_spectral_books_std_gaussian_integrable f /\
        oai_linear_algebra_spectral_books_std_gaussian_integrable g
        ==> oai_linear_algebra_spectral_books_std_gaussian_integral
              (\u. f u + g u) =
            oai_linear_algebra_spectral_books_std_gaussian_integral f +
            oai_linear_algebra_spectral_books_std_gaussian_integral g`,
  ASM_SIMP_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_INTEGRAL_SCALE;
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRABLE_ADD; REAL_ADD_LDISTRIB; LIFT_ADD;
    oai_linear_algebra_spectral_books_std_gaussian_integrable; INTEGRAL_ADD;
    ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE; DROP_ADD]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRAL_SUB = prove
 (`!f g:real^2->real.
        oai_linear_algebra_spectral_books_std_gaussian_integrable f /\
        oai_linear_algebra_spectral_books_std_gaussian_integrable g
        ==> oai_linear_algebra_spectral_books_std_gaussian_integral
              (\u. f u - g u) =
            oai_linear_algebra_spectral_books_std_gaussian_integral f -
            oai_linear_algebra_spectral_books_std_gaussian_integral g`,
  ASM_SIMP_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_INTEGRAL_SCALE;
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRABLE_SUB; REAL_SUB_LDISTRIB; LIFT_SUB;
    oai_linear_algebra_spectral_books_std_gaussian_integrable; INTEGRAL_SUB;
    ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE; DROP_SUB]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRAL_CMUL = prove
 (`!f:real^2->real c.
        oai_linear_algebra_spectral_books_std_gaussian_integrable f
        ==> oai_linear_algebra_spectral_books_std_gaussian_integral
              (\u. c * f u) =
            c * oai_linear_algebra_spectral_books_std_gaussian_integral f`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_INTEGRAL_SCALE;
               OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRABLE_CMUL] THEN
  SUBGOAL_THEN
   `(\u:real^2. lift(exp(--(norm u pow 2 / &2)) * c * f u)) =
    (\u. c % lift(exp(--(norm u pow 2 / &2)) * f u))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[LIFT_CMUL];
    ALL_TAC] THEN
  ASM_SMT_TAC[oai_linear_algebra_spectral_books_std_gaussian_integrable; INTEGRAL_CMUL;
    ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE; DROP_CMUL]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRAL_SUM = prove
 (`!f:A->real^2->real k.
        FINITE k /\
        (!i. i IN k
             ==> oai_linear_algebra_spectral_books_std_gaussian_integrable (f i))
        ==> oai_linear_algebra_spectral_books_std_gaussian_integral
              (\u. sum k (\i. f i u)) =
            sum k (\i. oai_linear_algebra_spectral_books_std_gaussian_integral
                         (f i))`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[SUM_CLAUSES;
                OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRAL_CONST];
    MAP_EVERY X_GEN_TAC [`a:A`; `k:A->bool`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[SUM_CLAUSES; FORALL_IN_INSERT] THEN
    ASM_SMT_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRAL_ADD;
      OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRABLE_SUM]]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRAL_EQ_AE = prove
 (`!f g:real^2->real t.
        negligible t /\ (!u. ~(u IN t) ==> f u = g u)
        ==> (oai_linear_algebra_spectral_books_std_gaussian_integrable f <=>
             oai_linear_algebra_spectral_books_std_gaussian_integrable g) /\
            oai_linear_algebra_spectral_books_std_gaussian_integral f =
            oai_linear_algebra_spectral_books_std_gaussian_integral g`,
  ASM_SMT_TAC[oai_linear_algebra_spectral_books_std_gaussian_integrable;
    oai_linear_algebra_spectral_books_std_gaussian_integral; ABSOLUTELY_INTEGRABLE_SPIKE_EQ;
    INTEGRAL_SPIKE]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRAL_INNER = prove
 (`!a:real^2.
        oai_linear_algebra_spectral_books_std_gaussian_integral
          (\u. u dot a) = &0`,
  GEN_TAC THEN
  MP_TAC(ISPEC `\u:real^2. u dot a` OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_REFLECT) THEN
  REWRITE_TAC[DOT_LNEG] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\u:real^2. u dot a`; `-- &1`]
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRAL_CMUL) THEN
  ASM_REWRITE_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRABLE_INNER;
    REAL_ARITH `-- &1 * x = --x`] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Invariance, dominated convergence and the polar lemma.                    *)
(* ------------------------------------------------------------------------- *)

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRAL_ORTHOGONAL = prove
 (`!q:real^2->real^2 f.
        orthogonal_transformation q /\
        oai_linear_algebra_spectral_books_std_gaussian_integrable f
        ==> oai_linear_algebra_spectral_books_std_gaussian_integrable (f o q) /\
            oai_linear_algebra_spectral_books_std_gaussian_integral (f o q) =
            oai_linear_algebra_spectral_books_std_gaussian_integral f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `linear(q:real^2->real^2) /\ (!u. norm(q u) = norm u)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ORTHOGONAL_TRANSFORMATION]; ALL_TAC] THEN
  SUBGOAL_THEN `abs(det(matrix(q:real^2->real^2))) = &1` ASSUME_TAC THENL
   [ASM_SMT_TAC[DET_ORTHOGONAL_MATRIX; ORTHOGONAL_TRANSFORMATION_MATRIX];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (q:real^2->real^2) (:real^2) = (:real^2)` ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN
    ASM_MESON_TAC[ORTHOGONAL_TRANSFORMATION_SURJECTIVE];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_W_INTEGRABLE) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
    [oai_linear_algebra_spectral_books_std_gaussian_integrable]) THEN
  REWRITE_TAC[oai_linear_algebra_spectral_books_std_gaussian_integrable;
              oai_linear_algebra_spectral_books_std_gaussian_integral; o_THM] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`\u:real^2. lift(exp(--(norm u pow 2 / &2)) * f u)`;
                   `q:real^2->real^2`; `(:real^2)`;
                   `integral (:real^2)
                      (\u:real^2. lift(exp(--(norm u pow 2 / &2)) * f u))`]
      HAS_ABSOLUTE_INTEGRAL_CHANGE_OF_VARIABLES_LINEAR) THEN
    ASM_SIMP_TAC[VECTOR_MUL_LID];
    MP_TAC(ISPECL [`\u:real^2. lift((exp(--(norm u pow 2 / &2)) / (&2 * pi)) *
                                    f u)`;
                   `q:real^2->real^2`; `(:real^2)`;
                   `integral (:real^2)
                      (\u:real^2. lift((exp(--(norm u pow 2 / &2)) / (&2 * pi)) *
                                       f u))`]
      HAS_ABSOLUTE_INTEGRAL_CHANGE_OF_VARIABLES_LINEAR) THEN
    ASM_SIMP_TAC[VECTOR_MUL_LID]]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRAL_REFLECT = prove
 (`!f:real^2->real.
        oai_linear_algebra_spectral_books_std_gaussian_integrable f
        ==> oai_linear_algebra_spectral_books_std_gaussian_integrable
              (\u. f(--u)) /\
            oai_linear_algebra_spectral_books_std_gaussian_integral
              (\u. f(--u)) =
            oai_linear_algebra_spectral_books_std_gaussian_integral f`,
  GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_REFLECT]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRAL_DOMINATED = prove
 (`!f:real->real^2->real g h.
        (!a. oai_linear_algebra_spectral_books_std_gaussian_integrable (f a)) /\
        oai_linear_algebra_spectral_books_std_gaussian_integrable g /\
        (!a u. &0 <= a ==> abs(f a u) <= g u) /\
        (!u. ((\a. f a u) ---> h u) at_posinfinity)
        ==> oai_linear_algebra_spectral_books_std_gaussian_integrable h /\
            ((\a. oai_linear_algebra_spectral_books_std_gaussian_integral (f a))
             ---> oai_linear_algebra_spectral_books_std_gaussian_integral h)
            at_posinfinity`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!u. abs((h:real^2->real) u) <= g u` ASSUME_TAC THENL
   [ASM_SMT_TAC[REALLIM_UBOUND; TRIVIAL_LIMIT_AT_POSINFINITY; REALLIM_ABS;
     EVENTUALLY_AT_POSINFINITY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s:num->real. (!n. &n <= s n)
        ==> (\u:real^2. lift((exp(--(norm u pow 2 / &2)) / (&2 * pi)) * h u))
            integrable_on (:real^2) /\
            ((\n. oai_linear_algebra_spectral_books_std_gaussian_integral
                    ((f:real->real^2->real) (s n)))
             ---> oai_linear_algebra_spectral_books_std_gaussian_integral h)
            sequentially`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:num->real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`\n:num u:real^2. lift((exp(--(norm u pow 2 / &2)) / (&2 * pi)) *
                         (f:real->real^2->real) ((s:num->real) n) u)`;
      `\u:real^2. lift((exp(--(norm u pow 2 / &2)) / (&2 * pi)) * h u)`;
      `\u:real^2. lift((exp(--(norm u pow 2 / &2)) / (&2 * pi)) * g u)`;
      `(:real^2)`] DOMINATED_CONVERGENCE) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [GEN_TAC THEN MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
        MATCH_MP_TAC OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_W_INTEGRABLE THEN ASM_REWRITE_TAC[ETA_AX];
        MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
        MATCH_MP_TAC OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_W_INTEGRABLE THEN ASM_REWRITE_TAC[];
        ASM_SMT_TAC[NORM_LIFT; LIFT_DROP; REAL_ABS_MUL; REAL_LE_DIV; REAL_EXP_POS_LE; PI_POS;
          REAL_LE_LMUL];
        X_GEN_TAC `u:real^2` THEN DISCH_TAC THEN
        REWRITE_TAC[LIFT_CMUL] THEN MATCH_MP_TAC LIM_CMUL THEN
        REWRITE_TAC[GSYM o_DEF; GSYM TENDSTO_REAL] THEN
        ASM_SMT_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_COMPOSE_POSINFINITY]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[oai_linear_algebra_spectral_books_std_gaussian_integral; TENDSTO_REAL; o_DEF;
      LIFT_DROP];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[oai_linear_algebra_spectral_books_std_gaussian_integrable] THEN
    MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_ABSOLUTELY_INTEGRABLE THEN
    EXISTS_TAC `\u:real^2. lift(exp(--(norm u pow 2 / &2)) * g u)` THEN
    REPEAT CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `\n:num. &n`) THEN
      REWRITE_TAC[REAL_LE_REFL] THEN
      DISCH_THEN(MP_TAC o MATCH_MP INTEGRABLE_IMP_MEASURABLE o CONJUNCT1) THEN
      DISCH_THEN(MP_TAC o MATCH_MP (ISPEC `&2 * pi` MEASURABLE_ON_CMUL)) THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[FUN_EQ_THM; GSYM LIFT_CMUL] THEN GEN_TAC THEN AP_TERM_TAC THEN
      MP_TAC PI_POS THEN CONV_TAC REAL_FIELD;
      ASM_SMT_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE;
        oai_linear_algebra_spectral_books_std_gaussian_integrable];
      ASM_SMT_TAC[NORM_LIFT; LIFT_DROP; REAL_ABS_MUL; REAL_ABS_EXP; REAL_LE_LMUL; REAL_EXP_POS_LE]];
    MATCH_MP_TAC OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_SEQ_POSINFINITY THEN ASM_MESON_TAC[]]);;

(* The polar lemma: the Gaussian integral of a positively homogeneous        *)
(* function of degree one against its circle average.                        *)

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRAL_POLAR = prove
 (`!f:real^2->real b.
        (lift o f) measurable_on (:real^2) /\
        (!x. abs(f x) <= b * norm x) /\
        (!r x. &0 < r ==> f(r % x) = r * f x)
        ==> oai_linear_algebra_spectral_books_std_gaussian_integrable f /\
            (\t. f(vector[cos t; sin t])) real_integrable_on
            real_interval[&0,&2 * pi] /\
            sqrt(&2 * pi) *
            oai_linear_algebra_spectral_books_std_gaussian_integral f =
            real_integral (real_interval[&0,&2 * pi])
                          (\t. f(vector[cos t; sin t])) / &2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(f:real^2->real)(vec 0) = &0` ASSUME_TAC THENL
   [ASM_SMT_TAC[NORM_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `oai_linear_algebra_spectral_books_std_gaussian_integrable f`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRABLE_BOUND;
      OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRABLE_CMUL;
      OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRABLE_NORM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FUBINI_POLAR o
    REWRITE_RULE[oai_linear_algebra_spectral_books_std_gaussian_integrable]) THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!r t. &0 <= drop r
          ==> drop r % lift(exp(--(norm(Cx(drop r) * cexp(ii * Cx(drop t)))
                                    pow 2 / &2)) *
                            f(Cx(drop r) * cexp(ii * Cx(drop t)))) =
              (drop r pow 2 * exp(--(drop r pow 2 / &2))) %
              lift(f(vector[cos(drop t); sin(drop t)]))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_POLAR_INNER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `?r0:real^1.
      &1 <= drop r0 /\ drop r0 <= &2 /\
      (\t. drop r0 %
           lift(exp(--(norm(Cx(drop r0) * cexp(ii * Cx(drop t))) pow 2 / &2)) *
                f(Cx(drop r0) * cexp(ii * Cx(drop t)))))
      absolutely_integrable_on interval[vec 0,lift(&2 * pi)]`
  STRIP_ASSUME_TAC THENL
   [GEN_REWRITE_TAC I [TAUT `p <=> ~ ~p`] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[NOT_EXISTS_THM]) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `interval[lift(&1),lift(&2)]` o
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
  SUBGOAL_THEN
   `(\t:real^1. lift((f:real^2->real)(vector[cos(drop t); sin(drop t)])))
    absolutely_integrable_on interval[vec 0,lift(&2 * pi)]`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (find_term ((=) `r0:real^1`)) (concl th) &&
      can (find_term ((=) `(absolutely_integrable_on):(real^1->real^1)->(real^1->bool)->bool`)) (concl th))) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `inv(drop(r0:real^1) pow 2 *
                                 exp(--(drop r0 pow 2 / &2)))` o
               MATCH_MP ABSOLUTELY_INTEGRABLE_CMUL) THEN
    ASM_SIMP_TAC[VECTOR_MUL_ASSOC; REAL_MUL_LINV; REAL_LT_IMP_NZ; VECTOR_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\t. (f:real^2->real)(vector[cos t; sin t])) real_integrable_on
                real_interval[&0,&2 * pi]` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_INTEGRABLE_ON; IMAGE_LIFT_REAL_INTERVAL; LIFT_NUM; o_DEF;
      ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE];
    ASM_REWRITE_TAC[]] THEN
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
     [MATCH_MP_TAC INTEGRAL_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `r:real^1` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[INTEGRAL_CMUL; ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE] THEN
      REWRITE_TAC[GSYM LIFT_CMUL; REAL_MUL_SYM];
      MP_TAC(MATCH_MP OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_RADIAL_LIFT OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_RADIAL_2) THEN REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `C:real` o MATCH_MP HAS_INTEGRAL_CMUL) THEN
      ASM_SMT_TAC[INTEGRAL_UNIQUE; LIFT_CMUL]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_INTEGRAL_SCALE; LIFT_DROP] THEN
  SUBGOAL_THEN `sqrt(&2 * pi) pow 2 = &2 * pi` MP_TAC THENL
   [MATCH_MP_TAC SQRT_POW_2 THEN MP_TAC PI_POS THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC PI_POS THEN CONV_TAC REAL_FIELD);;
