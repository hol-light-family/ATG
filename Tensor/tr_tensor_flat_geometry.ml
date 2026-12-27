(* ========================================================================= *)
(* Width geometry for the polygon argument. Gaussian facts on the plane      *)
(* (linear forms are integrable, their law is a centered Gaussian, the mean  *)
(* of the absolute value, a.e. nonvanishing), the support function of a      *)
(* finite set and the width as its Gaussian mean, the width of triangles     *)
(* and pairs, far antipodal points, and cap steps: adding a point of         *)
(* maximal norm to a finite set by a chain of at most one step per old       *)
(* point, each step adding exactly the width increment of a triangle over a  *)
(* pair (TR_TENSOR_FLAT_CAP_CHAIN).                                          *)
(*                                                                           *)
(*   tr_tensor_flat_cap_support s g      the support function of s at g      *)
(*   tr_tensor_flat_cap_frame s h y x st a frame of s                        *)
(*   tr_tensor_flat_cap_orth z           z turned by a right angle           *)
(*   tr_tensor_flat_cap_frame_slope h y b t, _frame_win s h y b,             *)
(*   _frame_stage s x t                  slope, window and stage of a frame  *)
(*   tr_tensor_flat_cap_step s t a b c   a cap step from s to t              *)
(*   tr_tensor_flat_cap_chain s t n      a chain of at most n cap steps from *)
(*                                       s to t (inductive)                  *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_flat_defs.ml and of the         *)
(* Gaussian integrals of                                                     *)
(* Tensor/oai_linear_algebra_spectral_books_gaussian_absolute.ml).           *)
(* - The plane is real^2, the inner product is dot; finite sets of points    *)
(*   are sets with FINITE (nonempty: ~(s = {})), with CARD and INSERT.       *)
(* - The standard Gaussian measure of the plane is not a constant:           *)
(*   integrals against it are                                                *)
(*   oai_linear_algebra_spectral_books_std_gaussian_integral f, and          *)
(*   integrability is                                                        *)
(*   oai_linear_algebra_spectral_books_std_gaussian_integrable f (absolute   *)
(*   integrability against the Gaussian density). Integrals against the      *)
(*   standard Gaussian of the line are                                       *)
(*   oai_linear_algebra_spectral_books_std_gaussian_real_integral.           *)
(* - TR_TENSOR_FLAT_CAP_MARGINAL (the law of g -> x dot g is the centered    *)
(*   Gaussian of variance norm x ^ 2) is stated on integrals: for f with     *)
(*   t -> f (norm x times t) integrable against the standard Gaussian of     *)
(*   the line, the function g -> f (x dot g) is integrable against the       *)
(*   Gaussian of the plane with the same integral.                           *)
(*   TR_TENSOR_FLAT_CAP_PROJECTION_AE is the negligibility of the line where *)
(*   x dot g vanishes.                                                       *)
(* - A frame of s is the data h, y, x, start with the predicate              *)
(*   tr_tensor_flat_cap_frame; tr_tensor_flat_cap_orth z is                  *)
(*   vector[--(z$2); z$1]. The window tr_tensor_flat_cap_frame_win s h y b   *)
(*   is a set of reals, and that it is closed is real_closed                 *)
(*   (TR_TENSOR_FLAT_CAP_FRAME_CLOSED_WIN; no hypothesis is needed). The     *)
(*   existence of a frame with start < 0 and x 0 = z is                      *)
(*   TR_TENSOR_FLAT_CAP_FRAME.                                               *)
(* - tr_tensor_flat_cap_step has the conjunct FINITE s.                      *)
(*   tr_tensor_flat_cap_chain is an inductive predicate whose first rule     *)
(*   asks FINITE s (so chains are between finite sets): rules                *)
(*   TR_TENSOR_FLAT_CAP_CHAIN_RULES, induction _INDUCT, cases _CASES. The    *)
(*   half-open interval from t to r is t < z /\ z <= r.                      *)
(* - The width is tr_tensor_flat_width; the half perimeter of a triangle in  *)
(*   the plane is tr_tensor_perim3 dist a b c.                               *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/tr_shared_gaussian_absolute.ml";;
needs "Tensor/tr_tensor_flat_defs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Gaussian facts on the plane.                                              *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_FLAT_CAP_INTEG = prove
 (`!x:real^2.
        oai_linear_algebra_spectral_books_std_gaussian_integrable (\g. x dot g)`,
  ONCE_REWRITE_TAC[DOT_SYM] THEN
  REWRITE_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRABLE_INNER]);;

let TR_TENSOR_FLAT_GEOMETRY_PCROSS_UNIV = prove
 (`(:real^M) PCROSS (:real^N) = (:real^(M,N)finite_sum)`,
  REWRITE_TAC[EXTENSION; IN_UNIV; PCROSS; IN_ELIM_THM] THEN
  MESON_TAC[PASTECART_FST_SND]);;

let TR_TENSOR_FLAT_GEOMETRY_PROD_PASTECART = prove
 (`!k1 k2.
        k1 absolutely_real_integrable_on (:real) /\
        k2 absolutely_real_integrable_on (:real)
        ==> (\z:real^(1,1)finite_sum.
               lift(k1(drop(fstcart z)) * k2(drop(sndcart z))))
            absolutely_integrable_on (:real^(1,1)finite_sum) /\
            integral (:real^(1,1)finite_sum)
              (\z. lift(k1(drop(fstcart z)) * k2(drop(sndcart z)))) =
            lift(real_integral (:real) k1 * real_integral (:real) k2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!k. k absolutely_real_integrable_on (:real)
        ==> (lift o k o drop) absolutely_integrable_on (:real^1) /\
            (\x. lift(abs(k(drop x)))) absolutely_integrable_on (:real^1) /\
            integral (:real^1) (lift o k o drop) = lift(real_integral (:real) k)`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o REWRITE_RULE[ABSOLUTELY_REAL_INTEGRABLE_ON;
                                      IMAGE_LIFT_UNIV]) THEN
    SIMP_TAC[] THEN DISCH_TAC THEN CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP ABSOLUTELY_INTEGRABLE_NORM) THEN
      REWRITE_TAC[o_DEF; NORM_LIFT];
      ASM_SMT_TAC[INTEGRAL_UNIQUE; IMAGE_LIFT_UNIV; has_real_integral;
        HAS_REAL_INTEGRAL_INTEGRAL; ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE]];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `k1:real->real`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k2:real->real`) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\x y:real^1. drop x % y`; `lift o k1 o drop`;
                 `lift o k2 o drop`; `(:real^1)`; `(:real^1)`]
    HAS_DOUBLE_INTEGRAL_PCROSS) THEN
  MP_TAC(ISPECL [`\x y:real^1. drop x % y`; `\x. lift(abs(k1(drop x)))`;
                 `\x. lift(abs(k2(drop x)))`; `(:real^1)`; `(:real^1)`]
    HAS_DOUBLE_INTEGRAL_PCROSS) THEN
  ASM_REWRITE_TAC[BILINEAR_DROP_MUL; TR_TENSOR_FLAT_GEOMETRY_PCROSS_UNIV; o_DEF;
    LIFT_DROP; GSYM LIFT_CMUL] THENL
   [REPEAT DISCH_TAC THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_INTEGRABLE_BOUND THEN
    EXISTS_TAC `\z:real^(1,1)finite_sum.
                  lift(abs(k1(drop(fstcart z))) * abs(k2(drop(sndcart z))))` THEN
    ASM_SMT_TAC[NORM_LIFT; LIFT_DROP; REAL_ABS_MUL; integrable_on];
    DISCH_TAC THEN DISCH_THEN(MATCH_ACCEPT_TAC o MATCH_MP INTEGRAL_UNIQUE)]);;

let TR_TENSOR_FLAT_GEOMETRY_PROD2 = prove
 (`!k1 k2.
        k1 absolutely_real_integrable_on (:real) /\
        k2 absolutely_real_integrable_on (:real)
        ==> (\u:real^2. lift(k1(u$1) * k2(u$2)))
            absolutely_integrable_on (:real^2) /\
            integral (:real^2) (\u. lift(k1(u$1) * k2(u$2))) =
            lift(real_integral (:real) k1 * real_integral (:real) k2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TR_TENSOR_FLAT_GEOMETRY_PROD_PASTECART) THEN
  MP_TAC(ISPECL [`\u:real^2. lift((k1:real->real)(u$1) * (k2:real->real)(u$2))`;
                 `(:real^(1,1)finite_sum)`; `\n:num. n`]
    ABSOLUTELY_INTEGRABLE_TWIZZLE_EQ) THEN
  MP_TAC(ISPECL [`\u:real^2. lift((k1:real->real)(u$1) * (k2:real->real)(u$2))`;
                 `(:real^(1,1)finite_sum)`; `\n:num. n`]
    INTEGRAL_TWIZZLE_EQ) THEN
  REWRITE_TAC[PERMUTES_ID; DIMINDEX_FINITE_SUM; DIMINDEX_1; DIMINDEX_2] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SUBGOAL_THEN
   `IMAGE (\x:real^(1,1)finite_sum. (lambda i. x$i):real^2) UNIV = UNIV`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN X_GEN_TAC `y:real^2` THEN
    EXISTS_TAC `(lambda i. (y:real^2)$i):real^(1,1)finite_sum` THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_FINITE_SUM; DIMINDEX_1;
             DIMINDEX_2; ARITH];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH; drop; fstcart; sndcart; DIMINDEX_1]);;

let TR_TENSOR_FLAT_GEOMETRY_GAUSS_ABS = prove
 (`(\x. exp(--(x pow 2 / &2))) absolutely_real_integrable_on (:real) /\
   real_integral (:real) (\x. exp(--(x pow 2 / &2))) = sqrt(&2 * pi)`,
  ASM_SMT_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_GAUSS_LINE;
    NONNEGATIVE_ABSOLUTELY_REAL_INTEGRABLE; REAL_EXP_POS_LE; real_integrable_on;
    REAL_INTEGRAL_UNIQUE]);;

let TR_TENSOR_FLAT_GEOMETRY_MARGINAL_AXIS = prove
 (`!h. oai_linear_algebra_spectral_books_std_gaussian_real_integrable h
       ==> oai_linear_algebra_spectral_books_std_gaussian_integrable
             (\v:real^2. h(v$1)) /\
           oai_linear_algebra_spectral_books_std_gaussian_integral
             (\v:real^2. h(v$1)) =
           oai_linear_algebra_spectral_books_std_gaussian_real_integral h`,
  GEN_TAC THEN
  REWRITE_TAC[oai_linear_algebra_spectral_books_std_gaussian_real_integrable;
              oai_linear_algebra_spectral_books_std_gaussian_integrable;
              oai_linear_algebra_spectral_books_std_gaussian_integral;
              oai_linear_algebra_spectral_books_std_gaussian_real_integral] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`\x. exp(--(x pow 2 / &2)) * (h:real->real) x`;
                 `\x. exp(--(x pow 2 / &2))`] TR_TENSOR_FLAT_GEOMETRY_PROD2) THEN
  ASM_REWRITE_TAC[TR_TENSOR_FLAT_GEOMETRY_GAUSS_ABS] THEN
  SUBGOAL_THEN
   `!u:real^2. (exp(--(u$1 pow 2 / &2)) * h(u$1)) * exp(--(u$2 pow 2 / &2)) =
               exp(--(norm u pow 2 / &2)) * (h:real->real)(u$1)`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN REWRITE_TAC[NORM_POW_2; DOT_2] THEN
    ONCE_REWRITE_TAC[REAL_ARITH `(a * b) * c:real = (a * c) * b`] THEN
    ASM_SMT_TAC[REAL_EXP_ADD];
    ALL_TAC] THEN
  STRIP_TAC THEN
  REWRITE_TAC[BETA_RULE(ISPEC `\u:real^2. (h:real->real)(u$1)`
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_GAUSSIAN_ABSOLUTE_W_EQ)] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[BETA_RULE(MATCH_MP INTEGRAL_CMUL
    (MATCH_MP ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE th))]) THEN
  ASM_REWRITE_TAC[DROP_CMUL; LIFT_DROP] THEN
  MP_TAC(SPEC `&2 * pi` SQRT_POW_2) THEN MP_TAC(SPEC `&2 * pi` SQRT_POS_LT) THEN
  MP_TAC PI_POS THEN
  SPEC_TAC(`sqrt(&2 * pi)`,`s:real`) THEN
  SPEC_TAC(`real_integral (:real) (\x. exp (--(x pow 2 / &2)) * (h:real->real) x)`,
           `i:real`) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  POP_ASSUM MP_TAC THEN CONV_TAC REAL_FIELD);;

let TR_TENSOR_FLAT_CAP_MARGINAL = prove
 (`!(x:real^2) f.
        oai_linear_algebra_spectral_books_std_gaussian_real_integrable
          (\t. f (norm x * t))
        ==> oai_linear_algebra_spectral_books_std_gaussian_integrable
              (\g. f (x dot g)) /\
            oai_linear_algebra_spectral_books_std_gaussian_integral
              (\g. f (x dot g)) =
            oai_linear_algebra_spectral_books_std_gaussian_real_integral
              (\t. f (norm x * t))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o BETA_RULE o MATCH_MP TR_TENSOR_FLAT_GEOMETRY_MARGINAL_AXIS) THEN
  ASM_CASES_TAC `x:real^2 = vec 0` THENL
   [ASM_REWRITE_TAC[DOT_LZERO; NORM_0; REAL_MUL_LZERO]; ALL_TAC] THEN
  ABBREV_TAC
   `r = \w:real^2. vector[((x:real^2)$1 * w$1 + x$2 * w$2) / norm x;
                          (x$1 * w$2 - x$2 * w$1) / norm x]:real^2` THEN
  SUBGOAL_THEN `~(norm(x:real^2) = &0) /\
                norm(x:real^2) pow 2 = x$1 * x$1 + x$2 * x$2`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[NORM_EQ_0; NORM_POW_2; DOT_2]; ALL_TAC] THEN
  SUBGOAL_THEN `orthogonal_transformation (r:real^2->real^2)` ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN REWRITE_TAC[orthogonal_transformation; linear; CART_EQ;
      DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
      DOT_2] THEN
    REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
    REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `(\g:real^2. (f:real->real) (x dot g)) =
                (\v:real^2. f (norm x * v$1)) o (r:real^2->real^2)`
  SUBST1_TAC THENL
   [EXPAND_TAC "r" THEN REWRITE_TAC[FUN_EQ_THM; o_THM; VECTOR_2; DOT_2] THEN
    GEN_TAC THEN AP_TERM_TAC THEN
    UNDISCH_TAC `~(norm(x:real^2) = &0)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_SMT_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRAL_ORTHOGONAL]);;

let TR_TENSOR_FLAT_CAP_ABS_PROJECTION = prove
 (`!x:real^2.
        sqrt(&2 * pi) *
        oai_linear_algebra_spectral_books_std_gaussian_integral
          (\g. abs(x dot g)) =
        &2 * norm x`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `((\t. exp(--(t pow 2 / &2)) * abs(norm(x:real^2) * t)) has_real_integral
     (norm x * &2)) (:real)`
  ASSUME_TAC THENL
   [MP_TAC(SPEC `norm(x:real^2)`
      (MATCH_MP HAS_REAL_INTEGRAL_LMUL TR_HAS_REAL_INTEGRAL_ABS_GAUSSIAN)) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; REAL_ABS_MUL; REAL_ABS_NORM] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`x:real^2`; `abs`] TR_TENSOR_FLAT_CAP_MARGINAL) THEN
  REWRITE_TAC[oai_linear_algebra_spectral_books_std_gaussian_real_integrable;
              oai_linear_algebra_spectral_books_std_gaussian_real_integral] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NONNEGATIVE_ABSOLUTELY_REAL_INTEGRABLE; REAL_LE_MUL; REAL_EXP_POS_LE;
      REAL_ABS_POS; real_integrable_on];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
  MP_TAC(SPEC `&2 * pi` SQRT_POS_LT) THEN MP_TAC PI_POS THEN
  SPEC_TAC(`sqrt(&2 * pi)`,`s:real`) THEN GEN_TAC THEN
  DISCH_TAC THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONV_TAC REAL_FIELD);;

let TR_TENSOR_FLAT_CAP_PROJECTION_AE = prove
 (`!x:real^2. ~(x = vec 0) ==> negligible {g:real^2 | x dot g = &0}`,
  SIMP_TAC[NEGLIGIBLE_HYPERPLANE]);;

(* ------------------------------------------------------------------------- *)
(* The support function of a finite set; widths of triangles and pairs.      *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_flat_cap_support = new_definition
 `tr_tensor_flat_cap_support (s:real^2->bool) (g:real^2) =
    if s = {} then &0 else sup (IMAGE (\x. x dot g) s)`;;

let TR_TENSOR_FLAT_GEOMETRY_SUPPORT_EQ = prove
 (`!s:real^2->bool.
        ~(s = {})
        ==> tr_tensor_flat_cap_support s =
            oai_linear_algebra_spectral_books_support s`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `g:real^2` THEN
  ASM_REWRITE_TAC[tr_tensor_flat_cap_support;
                  oai_linear_algebra_spectral_books_support] THEN
  GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV) [DOT_SYM] THEN REFL_TAC);;

let TR_TENSOR_FLAT_GEOMETRY_SUPPORT_EMPTY = prove
 (`tr_tensor_flat_cap_support {} = \g:real^2. &0`,
  REWRITE_TAC[FUN_EQ_THM; tr_tensor_flat_cap_support]);;

let TR_TENSOR_FLAT_CAP_WIDTH_EQ = prove
 (`!s:real^2->bool.
        FINITE s
        ==> tr_tensor_flat_width s =
            sqrt(&2 * pi) *
            oai_linear_algebra_spectral_books_std_gaussian_integral
              (tr_tensor_flat_cap_support s)`,
  ASM_SMT_TAC[tr_tensor_flat_width; TR_TENSOR_FLAT_GEOMETRY_SUPPORT_EMPTY;
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRAL_CONST;
    TR_TENSOR_FLAT_GEOMETRY_SUPPORT_EQ; oai_linear_algebra_spectral_books_mean_width]);;

let TR_TENSOR_FLAT_CAP_SUPPORT_ONE = prove
 (`!x g:real^2. tr_tensor_flat_cap_support {x} g = x dot g`,
  REWRITE_TAC[tr_tensor_flat_cap_support; NOT_INSERT_EMPTY; IMAGE_CLAUSES;
              SUP_SING]);;

let TR_TENSOR_FLAT_CAP_INS = prove
 (`!(s:real^2->bool) x g.
        FINITE s /\ ~(s = {})
        ==> tr_tensor_flat_cap_support (x INSERT s) g =
            max (x dot g) (tr_tensor_flat_cap_support s g)`,
  SIMP_TAC[TR_TENSOR_FLAT_GEOMETRY_SUPPORT_EQ; NOT_INSERT_EMPTY;
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SUPPORT_INSERT; DOT_SYM]);;

let TR_TENSOR_FLAT_CAP_LE_SUPPORT = prove
 (`!(s:real^2->bool) x g.
        FINITE s /\ x IN s ==> x dot g <= tr_tensor_flat_cap_support s g`,
  ASM_SMT_TAC[TR_TENSOR_FLAT_GEOMETRY_SUPPORT_EQ; DOT_SYM;
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SUPPORT_MAX]);;

let TR_TENSOR_FLAT_CAP_INTEGRABLE = prove
 (`!s:real^2->bool.
        FINITE s
        ==> oai_linear_algebra_spectral_books_std_gaussian_integrable
              (tr_tensor_flat_cap_support s)`,
  ASM_SMT_TAC[TR_TENSOR_FLAT_GEOMETRY_SUPPORT_EMPTY;
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRABLE_CONST;
    TR_TENSOR_FLAT_GEOMETRY_SUPPORT_EQ;
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_INTEGRABLE_SUPPORT]);;

let TR_TENSOR_FLAT_CAP_RANGE_THREE = prove
 (`!a b c:real.
        max a (max b c) + max (--a) (max (--b) (--c)) =
        (abs(a - b) + abs(b - c) + abs(c - a)) / &2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[real_max] THEN
  REPEAT COND_CASES_TAC THEN ASM_REAL_ARITH_TAC);;

let TR_TENSOR_FLAT_CAP_WIDTH_TRIANGLE = prove
 (`!a b c:real^2.
        tr_tensor_flat_width {a,b,c} = tr_tensor_perim3 dist a b c`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `FINITE {a:real^2,b,c}` ASSUME_TAC THENL
   [REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY]; ALL_TAC] THEN
  ASM_SIMP_TAC[TR_TENSOR_FLAT_CAP_WIDTH_EQ] THEN
  ABBREV_TAC `sf = tr_tensor_flat_cap_support {a:real^2,b,c}` THEN
  SUBGOAL_THEN
   `!g:real^2. sf g + sf(--g) =
               inv(&2) * ((abs((a - b) dot g) + abs((b - c) dot g)) +
                          abs((c - a) dot g))`
  ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "sf" THEN
    SIMP_TAC[TR_TENSOR_FLAT_CAP_INS; FINITE_INSERT; FINITE_EMPTY; NOT_INSERT_EMPTY;
      TR_TENSOR_FLAT_CAP_SUPPORT_ONE; DOT_RNEG; TR_TENSOR_FLAT_CAP_RANGE_THREE;
      DOT_LSUB] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `oai_linear_algebra_spectral_books_std_gaussian_integrable (sf:real^2->real)`
  ASSUME_TAC THENL
   [EXPAND_TAC "sf" THEN ASM_SIMP_TAC[TR_TENSOR_FLAT_CAP_INTEGRABLE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`sf:real^2->real`; `\u:real^2. (sf:real^2->real)(--u)`]
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRAL_ADD) THEN
  ASM_SIMP_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRAL_REFLECT] THEN
  SUBGOAL_THEN
   `!v:real^2.
        oai_linear_algebra_spectral_books_std_gaussian_integrable
          (\g. abs(v dot g))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRABLE_ABS;
     TR_TENSOR_FLAT_CAP_INTEG];
    ALL_TAC] THEN
  ASM_SIMP_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRAL_CMUL;
               OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRAL_ADD;
               OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRABLE_ADD] THEN
  DISCH_THEN(MP_TAC o AP_TERM `\z. sqrt(&2 * pi) * z`) THEN
  ASM_SMT_TAC[TR_TENSOR_FLAT_CAP_ABS_PROJECTION; tr_tensor_perim3;
    dist]);;

let TR_TENSOR_FLAT_CAP_WIDTH_PAIR = prove
 (`!a b:real^2. tr_tensor_flat_width {a,b} = dist(a,b)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`a:real^2`; `b:real^2`; `b:real^2`]
    TR_TENSOR_FLAT_CAP_WIDTH_TRIANGLE) THEN
  REWRITE_TAC[SET_RULE `{a:real^2,b,b} = {a,b}`; tr_tensor_perim3; DIST_REFL;
    DIST_SYM] THEN REAL_ARITH_TAC);;

let TR_TENSOR_FLAT_GEOMETRY_FAR_D = prove
 (`!(s:real^2->bool) z g.
        FINITE s /\ ~(s = {})
        ==> tr_tensor_flat_cap_support (--z INSERT z INSERT s) g -
            tr_tensor_flat_cap_support {--z, z} g =
            max (&0) (tr_tensor_flat_cap_support s g - abs(z dot g))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[TR_TENSOR_FLAT_CAP_INS; FINITE_INSERT; FINITE_EMPTY; NOT_INSERT_EMPTY;
    TR_TENSOR_FLAT_CAP_SUPPORT_ONE; DOT_LNEG] THEN REAL_ARITH_TAC);;

let TR_TENSOR_FLAT_CAP_FAR = prove
 (`!(s:real^2->bool) e.
        FINITE s /\ ~(s = {}) /\ &0 < e
        ==> ?z:real^2. (!x. x IN s ==> norm x < norm z) /\
                       tr_tensor_flat_width (--z INSERT z INSERT s) <=
                       dist(--z,z) + e`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `w = basis 1:real^2` THEN
  SUBGOAL_THEN `norm(w:real^2) = &1 /\ ~(w = vec 0)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN SIMP_TAC[NORM_BASIS; BASIS_NONZERO; DIMINDEX_2; ARITH];
    ALL_TAC] THEN
  ABBREV_TAC `S = tr_tensor_flat_cap_support (s:real^2->bool)` THEN
  SUBGOAL_THEN
   `oai_linear_algebra_spectral_books_std_gaussian_integrable (S:real^2->real)`
  ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN ASM_SIMP_TAC[TR_TENSOR_FLAT_CAP_INTEGRABLE]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\r g. max (&0) ((S:real^2->real) g - abs((r % (w:real^2)) dot g))`;
    `\g. abs((S:real^2->real) g)`;
    `\g. if (w:real^2) dot g = &0 then max (&0) ((S:real^2->real) g) else &0`]
   OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRAL_DOMINATED) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRABLE_MAX;
        OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRABLE_CONST;
        OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRABLE_SUB;
        OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRABLE_ABS;
        TR_TENSOR_FLAT_CAP_INTEG];
      ASM_SIMP_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRABLE_ABS];
      REPEAT STRIP_TAC THEN REAL_ARITH_TAC;
      X_GEN_TAC `u:real^2` THEN COND_CASES_TAC THENL
       [ASM_REWRITE_TAC[DOT_LMUL; REAL_MUL_RZERO; REAL_ABS_0; REAL_SUB_RZERO;
                        REALLIM_CONST];
        REWRITE_TAC[REALLIM_AT_POSINFINITY; DOT_LMUL; REAL_SUB_RZERO] THEN
        X_GEN_TAC `e':real` THEN DISCH_TAC THEN
        EXISTS_TAC `abs((S:real^2->real) u) / abs((w:real^2) dot u)` THEN
        X_GEN_TAC `x:real` THEN REWRITE_TAC[real_ge] THEN DISCH_TAC THEN
        SUBGOAL_THEN `abs((S:real^2->real) u) <= abs(x * ((w:real^2) dot u))`
        MP_TAC THENL
         [ASM_SMT_TAC[REAL_ABS_MUL; REAL_LE_LDIV_EQ];
          ASM_REAL_ARITH_TAC]]];
    ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `oai_linear_algebra_spectral_books_std_gaussian_integral
      (\g. if (w:real^2) dot g = &0 then max (&0) ((S:real^2->real) g) else &0) =
    &0`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [MP_TAC(ISPECL
     [`\g:real^2. if (w:real^2) dot g = &0 then max (&0) ((S:real^2->real) g)
                  else &0`;
      `\g:real^2. &0`; `{g:real^2 | (w:real^2) dot g = &0}`]
     OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRAL_EQ_AE) THEN
    ASM_SIMP_TAC[TR_TENSOR_FLAT_CAP_PROJECTION_AE; IN_ELIM_THM;
                 OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRAL_CONST];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / sqrt(&2 * pi)` o
    REWRITE_RULE[REALLIM_AT_POSINFINITY]) THEN
  SUBGOAL_THEN `&0 < sqrt(&2 * pi)` ASSUME_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LT THEN MP_TAC PI_POS THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LT_DIV] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FINITE_IMP_BOUNDED) THEN REWRITE_TAC[bounded] THEN
  DISCH_THEN(X_CHOOSE_TAC `B:real`) THEN
  ABBREV_TAC `r = max b (abs B + &1)` THEN
  EXISTS_TAC `r % (w:real^2)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[NORM_MUL];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `r:real`) THEN
  ASM_REWRITE_TAC[real_ge; REAL_SUB_RZERO] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GSYM TR_TENSOR_FLAT_CAP_WIDTH_PAIR; TR_TENSOR_FLAT_CAP_WIDTH_EQ;
    FINITE_INSERT; FINITE_EMPTY] THEN
  MATCH_MP_TAC(REAL_ARITH
   `&0 < c /\ abs(c * (x - y)) < e ==> c * x <= c * y + e`) THEN
  ASM_SIMP_TAC[GSYM OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRAL_SUB;
    TR_TENSOR_FLAT_CAP_INTEGRABLE; FINITE_INSERT; FINITE_EMPTY;
    TR_TENSOR_FLAT_GEOMETRY_FAR_D; REAL_ABS_MUL; REAL_ARITH `&0 < c ==> abs c = c`] THEN
  ASM_SMT_TAC[REAL_LT_RDIV_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Frames: coordinates adapted to an outside point and a supporting line.    *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_flat_cap_frame = new_definition
 `tr_tensor_flat_cap_frame (s:real^2->bool) (h:real^2->real) (y:real^2->real)
                           (x:real->real^2) (start:real) <=>
    (!g:real^2. ?r q c. !v. v dot g = r * h v + q * y v + c) /\
    (!t. h (x t) = t) /\
    (!t. y (x t) = &0) /\
    x start IN s /\
    (!v. v IN s ==> &0 <= y v) /\
    (!v. v IN s /\ y v = &0 ==> h v <= start)`;;

let tr_tensor_flat_cap_orth = new_definition
 `tr_tensor_flat_cap_orth (z:real^2) = vector[--(z$2); z$1]:real^2`;;

let TR_TENSOR_FLAT_CAP_PROJECTION = prove
 (`!v g z:real^2.
        (v dot g) * norm z pow 2 =
        (z dot g) * (v dot z) +
        (tr_tensor_flat_cap_orth z dot g) * (v dot tr_tensor_flat_cap_orth z)`,
  REWRITE_TAC[NORM_POW_2; tr_tensor_flat_cap_orth; DOT_2; VECTOR_2] THEN
  REAL_ARITH_TAC);;

let TR_TENSOR_FLAT_GEOMETRY_FINITE_ARGMAX = prove
 (`!(f:A->real) s.
        FINITE s /\ ~(s = {}) ==> ?x. x IN s /\ !y. y IN s ==> f y <= f x`,
  REPEAT STRIP_TAC THEN MP_TAC(ISPEC `IMAGE (f:A->real) s` SUP_FINITE) THEN
  ASM_SMT_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; IN_IMAGE]);;

let TR_TENSOR_FLAT_GEOMETRY_FINITE_ARGMIN = prove
 (`!(f:A->real) s.
        FINITE s /\ ~(s = {}) ==> ?x. x IN s /\ !y. y IN s ==> f x <= f y`,
  REPEAT STRIP_TAC THEN MP_TAC(ISPEC `IMAGE (f:A->real) s` INF_FINITE) THEN
  ASM_SMT_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; IN_IMAGE]);;

let TR_TENSOR_FLAT_CAP_FRAME = prove
 (`!(s:real^2->bool) z.
        FINITE s /\ ~(s = {}) /\ ~(z IN s) /\
        (!v. v IN s ==> norm v <= norm z)
        ==> ?h y x start. tr_tensor_flat_cap_frame s h y x start /\
                          start < &0 /\ x (&0) = z`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `h = \v:real^2. (v - z) dot z` THEN
  ABBREV_TAC `j = \v:real^2. (v - z) dot tr_tensor_flat_cap_orth z` THEN
  SUBGOAL_THEN `!v:real^2. v IN s ==> h v < &0` ASSUME_TAC THENL
   [X_GEN_TAC `v:real^2` THEN DISCH_TAC THEN EXPAND_TAC "h" THEN
    SUBGOAL_THEN `&0 < norm(v - z:real^2) pow 2` MP_TAC THENL
     [ASM_SMT_TAC[REAL_POW_LT; NORM_POS_LT; VECTOR_SUB_EQ];
      ALL_TAC] THEN
    SUBGOAL_THEN `norm(v:real^2) pow 2 <= norm(z:real^2) pow 2` MP_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC[NORM_POS_LE]; ALL_TAC] THEN
    REWRITE_TAC[NORM_POW_2; DOT_RSUB; DOT_SYM] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\v:real^2. (j:real^2->real) v / --((h:real^2->real) v)`;
                 `s:real^2->bool`] TR_TENSOR_FLAT_GEOMETRY_FINITE_ARGMIN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `u:real^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(h:real^2->real) u < &0` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `m = (j:real^2->real) u / --((h:real^2->real) u)` THEN
  ABBREV_TAC `yy = \v:real^2. (j:real^2->real) v - m * --((h:real^2->real) v)` THEN
  SUBGOAL_THEN `(yy:real^2->real) u = &0` ASSUME_TAC THENL
   [EXPAND_TAC "yy" THEN EXPAND_TAC "m" THEN
    UNDISCH_TAC `(h:real^2->real) u < &0` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real^2->real`; `{v:real^2 | v IN s /\ yy v = &0}`]
    TR_TENSOR_FLAT_GEOMETRY_FINITE_ARGMAX) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT; EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:real^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(h:real^2->real) a < &0` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(norm(z:real^2) pow 2 = &0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_POW_EQ_0; NORM_EQ_0; DOT_RZERO];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`h:real^2->real`; `yy:real^2->real`;
    `\t. (t / (h:real^2->real) a) % (a - z) + z:real^2`; `(h:real^2->real) a`] THEN
  ASM_REWRITE_TAC[tr_tensor_flat_cap_frame; real_div; REAL_MUL_LZERO; VECTOR_MUL_LZERO;
    VECTOR_ADD_LID] THEN
  SUBGOAL_THEN
   `!t. (h:real^2->real) ((t * inv (h a)) % (a - z) + z) = (t * inv (h a)) * h a /\
        (j:real^2->real) ((t * inv (h a)) % (a - z) + z) = (t * inv (h a)) * j a`
  ASSUME_TAC THENL
   [GEN_TAC THEN MAP_EVERY EXPAND_TAC ["h"; "j"] THEN
    REWRITE_TAC[VECTOR_ARITH `(x + y) - y:real^N = x`; DOT_LMUL];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `g:real^2` THEN
    MAP_EVERY EXISTS_TAC
     [`((z:real^2) dot g - m * (tr_tensor_flat_cap_orth z dot g)) /
       norm z pow 2`;
      `(tr_tensor_flat_cap_orth (z:real^2) dot g) / norm z pow 2`;
      `(z:real^2) dot g`] THEN
    X_GEN_TAC `v:real^2` THEN
    MP_TAC(ISPECL [`v - z:real^2`; `g:real^2`; `z:real^2`]
      TR_TENSOR_FLAT_CAP_PROJECTION) THEN
    MAP_EVERY EXPAND_TAC ["yy"; "j"; "h"] THEN REWRITE_TAC[DOT_LSUB] THEN
    UNDISCH_TAC `~(norm(z:real^2) pow 2 = &0)` THEN CONV_TAC REAL_FIELD;
    GEN_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(h:real^2->real) a < &0` THEN CONV_TAC REAL_FIELD;
    GEN_TAC THEN EXPAND_TAC "yy" THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(yy:real^2->real) a = &0` THEN EXPAND_TAC "yy" THEN
    CONV_TAC REAL_RING;
    ASM_SMT_TAC[REAL_MUL_RINV; VECTOR_MUL_LID; VECTOR_SUB_ADD];
    ASM_SMT_TAC[REAL_LE_RDIV_EQ]]);;

let tr_tensor_flat_cap_frame_slope = new_definition
 `tr_tensor_flat_cap_frame_slope (h:real^2->real) (y:real^2->real) b t =
    (h b - t) / y b`;;

let tr_tensor_flat_cap_frame_win = new_definition
 `tr_tensor_flat_cap_frame_win (s:real^2->bool) (h:real^2->real)
                               (y:real^2->real) (b:real^2) =
    {t | !c. c IN s /\ &0 < y c
             ==> &0 < y b /\
                 tr_tensor_flat_cap_frame_slope h y c t <=
                 tr_tensor_flat_cap_frame_slope h y b t}`;;

let TR_TENSOR_FLAT_GEOMETRY_REAL_CLOSED_AFFINE = prove
 (`!a d. real_closed {t | a * t <= d}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[REAL_CLOSED] THEN
  SUBGOAL_THEN `IMAGE lift {t | a * t <= d} = {x:real^1 | lift a dot x <= d}`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[IN_IMAGE; DOT_1; drop; LIFT_DROP];
    REWRITE_TAC[CLOSED_HALFSPACE_LE]]);;

let TR_TENSOR_FLAT_CAP_FRAME_CLOSED_WIN = prove
 (`!(s:real^2->bool) h y b.
        real_closed (tr_tensor_flat_cap_frame_win s h y b)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `tr_tensor_flat_cap_frame_win s h y b =
    INTERS {{t | &0 < y c
                 ==> &0 < y b /\
                     tr_tensor_flat_cap_frame_slope h y c t <=
                     tr_tensor_flat_cap_frame_slope h y b t} |
            (c:real^2) IN s}`
  SUBST1_TAC THENL
   [REWRITE_TAC[tr_tensor_flat_cap_frame_win; EXTENSION; INTERS_GSPEC;
                IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_CLOSED_INTERS THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
  X_GEN_TAC `c:real^2` THEN DISCH_TAC THEN
  ASM_CASES_TAC `&0 < (y:real^2->real) c` THEN ASM_REWRITE_TAC[] THENL
   [ASM_CASES_TAC `&0 < (y:real^2->real) b` THEN
    ASM_REWRITE_TAC[EMPTY_GSPEC; REAL_CLOSED_EMPTY] THEN
    MP_TAC(SPECL [`inv((y:real^2->real) b) - inv(y c)`;
                  `(h:real^2->real) b / y b - h c / y c`]
      TR_TENSOR_FLAT_GEOMETRY_REAL_CLOSED_AFFINE) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    ASM_SMT_TAC[tr_tensor_flat_cap_frame_slope];
    REWRITE_TAC[UNIV_GSPEC; REAL_CLOSED_UNIV]]);;

let TR_TENSOR_FLAT_CAP_FRAME_COVER = prove
 (`!(s:real^2->bool) h y x start t.
        FINITE s /\ tr_tensor_flat_cap_frame s h y x start
        ==> ?b. b IN s /\ t IN tr_tensor_flat_cap_frame_win s h y b`,
  REWRITE_TAC[tr_tensor_flat_cap_frame; tr_tensor_flat_cap_frame_win;
              IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `{b:real^2 | b IN s /\ &0 < y b} = {}` THENL
   [EXISTS_TAC `(x:real->real^2) start` THEN ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY]) THEN
    ASM_SMT_TAC[];
    MP_TAC(ISPECL [`\b. tr_tensor_flat_cap_frame_slope h y b t`;
                   `{b:real^2 | b IN s /\ &0 < y b}`]
      TR_TENSOR_FLAT_GEOMETRY_FINITE_ARGMAX) THEN
    ASM_SIMP_TAC[FINITE_RESTRICT; IN_ELIM_THM] THEN
    MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[]]);;

let TR_TENSOR_FLAT_CAP_FRAME_MAX_DIFF = prove
 (`!a b c m:real.
        b <= m /\ a <= max c m /\ (a < c /\ b < c ==> m <= max a b)
        ==> max c m - max a m = max a (max b c) - max a b`,
  ASM_SMT_TAC[]);;

let TR_TENSOR_FLAT_GEOMETRY_SUPPORT_LE = prove
 (`!(s:real^2->bool) g B.
        FINITE s /\ ~(s = {})
        ==> (tr_tensor_flat_cap_support s g <= B <=>
             !c. c IN s ==> c dot g <= B)`,
  ASM_SMT_TAC[TR_TENSOR_FLAT_GEOMETRY_SUPPORT_EQ;
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SUPPORT_LE; DOT_SYM]);;

let TR_TENSOR_FLAT_GEOMETRY_INCR_ARITH = prove
 (`!aa bb tt uu yb yc.
        &0 < yb /\ &0 < yc /\ bb < uu /\
        (aa - tt) * yb <= (bb - tt) * yc /\ (aa - uu) * yb <= (bb - uu) * yc
        ==> aa <= max tt bb`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_LE_MAX] THEN
  ASM_CASES_TAC `bb <= tt:real` THENL
   [DISJ1_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`aa - tt:real`; `yb:real`] REAL_LT_MUL) THEN
    MP_TAC(SPECL [`tt - bb:real`; `yc:real`] REAL_LE_MUL) THEN
    ASM_REAL_ARITH_TAC;
    DISJ2_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`aa - bb:real`; `yb:real`] REAL_LT_MUL) THEN
    ASM_CASES_TAC `yb <= yc:real` THENL
     [MP_TAC(SPECL [`uu - bb:real`; `yc - yb:real`] REAL_LE_MUL);
      MP_TAC(SPECL [`bb - tt:real`; `yb - yc:real`] REAL_LE_MUL)] THEN
    ASM_REAL_ARITH_TAC]);;

let TR_TENSOR_FLAT_GEOMETRY_SLOPE_LE = prove
 (`!a b p q. &0 < p /\ &0 < q ==> (a / p <= b / q <=> a * q <= b * p)`,
  MATCH_ACCEPT_TAC RAT_LEMMA4);;

let TR_TENSOR_FLAT_CAP_FRAME_INCREMENT = prove
 (`!(s:real^2->bool) h y x start t u b g.
        FINITE s /\ tr_tensor_flat_cap_frame s h y x start /\
        start <= t /\ t < u /\ b IN s /\
        t IN tr_tensor_flat_cap_frame_win s h y b /\
        u IN tr_tensor_flat_cap_frame_win s h y b
        ==> tr_tensor_flat_cap_support (x u INSERT s) g -
            tr_tensor_flat_cap_support (x t INSERT s) g =
            tr_tensor_flat_cap_support {x t, b, x u} g -
            tr_tensor_flat_cap_support {x t, b} g`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_flat_cap_frame; tr_tensor_flat_cap_frame_win;
              IN_ELIM_THM; tr_tensor_flat_cap_frame_slope] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(s:real^2->bool = {})` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `r:real` (X_CHOOSE_THEN `q:real`
    (X_CHOOSE_TAC `p:real`)) o SPEC `g:real^2`) THEN
  SIMP_TAC[TR_TENSOR_FLAT_CAP_INS; FINITE_INSERT; FINITE_EMPTY;
           NOT_INSERT_EMPTY; TR_TENSOR_FLAT_CAP_SUPPORT_ONE;
           ASSUME `FINITE(s:real^2->bool)`; ASSUME `~(s:real^2->bool = {})`] THEN
  MATCH_MP_TAC TR_TENSOR_FLAT_CAP_FRAME_MAX_DIFF THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_FLAT_CAP_LE_SUPPORT];
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `a <= c \/ a <= m ==> a <= max c m`) THEN
    ASM_CASES_TAC `&0 <= r` THENL
     [DISJ1_TAC THEN MATCH_MP_TAC(REAL_ARITH `a <= b ==> a + p <= b + p`) THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      DISJ2_TAC THEN TRANS_TAC REAL_LE_TRANS `(x:real->real^2) start dot g` THEN
      ASM_SIMP_TAC[TR_TENSOR_FLAT_CAP_LE_SUPPORT] THEN
      MP_TAC(SPECL [`--r:real`; `start:real`; `t:real`] REAL_LE_LMUL) THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= r` ASSUME_TAC THENL
   [UNDISCH_TAC `(x:real->real^2) t dot g < x u dot g` THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`--r:real`; `t:real`; `u:real`] REAL_LE_LMUL) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_TENSOR_FLAT_GEOMETRY_SUPPORT_LE] THEN
  X_GEN_TAC `c:real^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= (y:real^2->real) c` MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `&0 <= a <=> a = &0 \/ &0 < a`] THEN STRIP_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `a <= b ==> a <= max b c`) THEN
    ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_LID] THEN
    MATCH_MP_TAC(REAL_ARITH `a <= b ==> a + p <= b + p`) THEN
    ASM_SMT_TAC[REAL_LE_LMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. ((h:real^2->real) c - z) / (y:real^2->real) c <= (h b - z) / y b
        ==> ((c:real^2) dot g - (x:real->real^2) z dot g) * y b <=
            (b dot g - x z dot g) * y c`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:real` THEN ASM_SIMP_TAC[TR_TENSOR_FLAT_GEOMETRY_SLOPE_LE] THEN
    DISCH_TAC THEN
    MP_TAC(SPECL [`r:real`; `((h:real^2->real) c - z) * (y:real^2->real) b`;
                  `((h:real^2->real) b - z) * (y:real^2->real) c`] REAL_LE_LMUL) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_TENSOR_FLAT_GEOMETRY_INCR_ARITH]);;

(* ------------------------------------------------------------------------- *)
(* Cap steps and chains.                                                     *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_flat_cap_step = new_definition
 `tr_tensor_flat_cap_step (s:real^2->bool) (t:real^2->bool) a b c <=>
    FINITE s /\ a IN s /\ b IN s /\ ~(c IN s) /\ ~(t = {}) /\
    t SUBSET (c INSERT s) /\
    tr_tensor_flat_width t - tr_tensor_flat_width s =
    tr_tensor_perim3 dist a b c - dist(a,b)`;;

let TR_TENSOR_FLAT_CAP_CHAIN_RULES,TR_TENSOR_FLAT_CAP_CHAIN_INDUCT,
    TR_TENSOR_FLAT_CAP_CHAIN_CASES = new_inductive_definition
 `(!(s:real^2->bool) n. FINITE s ==> tr_tensor_flat_cap_chain s s n) /\
  (!(s:real^2->bool) t u a b c n.
      tr_tensor_flat_cap_step s t a b c /\ tr_tensor_flat_cap_chain t u n
      ==> tr_tensor_flat_cap_chain s u (n + 1))`;;

let tr_tensor_flat_cap_frame_stage = new_definition
 `tr_tensor_flat_cap_frame_stage (s:real^2->bool) (x:real->real^2) t =
    x t INSERT s`;;

let TR_TENSOR_FLAT_CAP_FRAME_STEP = prove
 (`!(s:real^2->bool) h y x start t u b.
        FINITE s /\ tr_tensor_flat_cap_frame s h y x start /\
        start <= t /\ t < u /\ b IN s /\
        t IN tr_tensor_flat_cap_frame_win s h y b /\
        u IN tr_tensor_flat_cap_frame_win s h y b
        ==> tr_tensor_flat_cap_step
              (tr_tensor_flat_cap_frame_stage s x t)
              (tr_tensor_flat_cap_frame_stage s x u) (x t) b (x u)`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[tr_tensor_flat_cap_step; tr_tensor_flat_cap_frame_stage;
    FINITE_INSERT; IN_INSERT; NOT_INSERT_EMPTY] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[tr_tensor_flat_cap_frame];
    SET_TAC[];
    ASM_SIMP_TAC[GSYM TR_TENSOR_FLAT_CAP_WIDTH_TRIANGLE;
      GSYM TR_TENSOR_FLAT_CAP_WIDTH_PAIR; TR_TENSOR_FLAT_CAP_WIDTH_EQ; FINITE_INSERT;
      FINITE_EMPTY; GSYM REAL_SUB_LDISTRIB] THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[GSYM OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRAL_SUB;
                 TR_TENSOR_FLAT_CAP_INTEGRABLE; FINITE_INSERT; FINITE_EMPTY] THEN
    AP_TERM_TAC THEN ASM_SMT_TAC[TR_TENSOR_FLAT_CAP_FRAME_INCREMENT]]);;

let TR_TENSOR_FLAT_GEOMETRY_REAL_CLOSED_APPROACHABLE = prove
 (`!s x. real_closed s /\ (!e. &0 < e ==> ?y. y IN s /\ abs(y - x) < e)
         ==> x IN s`,
  ASM_SMT_TAC[REAL_CLOSED; CLOSED_APPROACHABLE; DIST_LIFT;
    LIFT_IN_IMAGE_LIFT]);;

let TR_TENSOR_FLAT_GEOMETRY_CHAIN_PICK = prove
 (`!(Fs:real^2->bool) (W:real^2->real->bool) t r.
        FINITE Fs /\ t < r /\
        (!z. t < z /\ z <= r ==> ?b. b IN Fs /\ z IN W b)
        ==> ?b. b IN Fs /\
                !e. &0 < e ==> ?z. t < z /\ z < t + e /\ z <= r /\ z IN W b`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC I [TAUT `p <=> ~ ~p`] THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE[NOT_EXISTS_THM; DE_MORGAN_THM;
                                      NOT_FORALL_THM; NOT_IMP]) THEN
  SUBGOAL_THEN
   `?ee:real^2->real.
        !b. b IN Fs
            ==> &0 < ee b /\
                !z. t < z /\ z < t + ee b /\ z <= r ==> ~(z IN W b)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(Fs:real^2->bool = {})` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `IMAGE (ee:real^2->real) Fs` INF_FINITE) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; FORALL_IN_IMAGE; IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `b0:real^2` STRIP_ASSUME_TAC)
    ASSUME_TAC) THEN
  ABBREV_TAC `e = min (r - t) (inf (IMAGE (ee:real^2->real) Fs))` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t + e / &2`) THEN
  ASM_SMT_TAC[]);;

let TR_TENSOR_FLAT_CAP_FRAME_CHAIN = prove
 (`!(s:real^2->bool) h y x start t r Fs.
        FINITE s /\ tr_tensor_flat_cap_frame s h y x start /\
        start <= t /\ t <= r /\ Fs SUBSET s /\
        (!z. t < z /\ z <= r
             ==> ?b. b IN Fs /\ z IN tr_tensor_flat_cap_frame_win s h y b)
        ==> tr_tensor_flat_cap_chain
              (tr_tensor_flat_cap_frame_stage s x t)
              (tr_tensor_flat_cap_frame_stage s x r) (CARD Fs)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `!n (Fs:real^2->bool) t.
        CARD Fs = n /\ FINITE s /\
        tr_tensor_flat_cap_frame s h y (x:real->real^2) start /\
        start <= t /\ t <= r /\ Fs SUBSET s /\
        (!z. t < z /\ z <= r
             ==> ?b. b IN Fs /\ z IN tr_tensor_flat_cap_frame_win s h y b)
        ==> tr_tensor_flat_cap_chain
              (tr_tensor_flat_cap_frame_stage s x t)
              (tr_tensor_flat_cap_frame_stage s x r) n`
   (fun th -> SMT_TAC[th]) THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `t:real = r` THENL
   [ASM_SMT_TAC[TR_TENSOR_FLAT_CAP_CHAIN_RULES; tr_tensor_flat_cap_frame_stage;
     FINITE_INSERT];
    ALL_TAC] THEN
  SUBGOAL_THEN `t < r` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`Fs:real^2->bool`; `tr_tensor_flat_cap_frame_win s h y`;
                 `t:real`; `r:real`] TR_TENSOR_FLAT_GEOMETRY_CHAIN_PICK) THEN
  ASM_SIMP_TAC[FINITE_SUBSET] THEN DISCH_THEN(X_CHOOSE_THEN `b:real^2` STRIP_ASSUME_TAC)
    THEN
  ABBREV_TAC `Wb = tr_tensor_flat_cap_frame_win s h y (b:real^2) INTER
                   real_interval[t,r]` THEN
  SUBGOAL_THEN `real_closed Wb /\ t IN Wb /\ (!z. z IN Wb ==> t <= z /\ z <= r) /\
                (!z. z IN Wb <=> z IN tr_tensor_flat_cap_frame_win s h y (b:real^2) /\
                                 t <= z /\ z <= r)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_CLOSED_INTER; TR_TENSOR_FLAT_CAP_FRAME_CLOSED_WIN;
     REAL_CLOSED_REAL_INTERVAL; IN_REAL_INTERVAL;
       TR_TENSOR_FLAT_GEOMETRY_REAL_CLOSED_APPROACHABLE; FINITE_SUBSET];
    ALL_TAC] THEN
  ABBREV_TAC `u = sup Wb` THEN
  SUBGOAL_THEN `t < u` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `r - t:real` o check
      (fun th -> is_forall (concl th) &&
                 can (find_term ((=) `(+):real->real->real`)) (concl th))) THEN
    ASM_SMT_TAC[SUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `n = CARD(Fs DELETE (b:real^2)) + 1` SUBST1_TAC THENL
   [ASM_SMT_TAC[CARD_DELETE; CARD_EQ_0; FINITE_SUBSET];
    ALL_TAC] THEN
  MATCH_MP_TAC(CONJUNCT2 TR_TENSOR_FLAT_CAP_CHAIN_RULES) THEN
  MAP_EVERY EXISTS_TAC
   [`tr_tensor_flat_cap_frame_stage s (x:real->real^2) u`;
    `(x:real->real^2) t`; `b:real^2`; `(x:real->real^2) u`] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_FLAT_CAP_FRAME_STEP; REAL_CLOSED_CONTAINS_SUP];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `CARD(Fs DELETE (b:real^2))`) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[CARD_DELETE; CARD_EQ_0; FINITE_SUBSET];
    ALL_TAC] THEN
  ASM_SMT_TAC[SUP]);;

let TR_TENSOR_FLAT_CAP_CHAIN = prove
 (`!(s:real^2->bool) z.
        FINITE s /\ ~(s = {}) /\ (!v. v IN s ==> norm v <= norm z)
        ==> tr_tensor_flat_cap_chain s (z INSERT s) (CARD s)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `(z:real^2) IN s` THENL
   [ASM_SIMP_TAC[SET_RULE `(x:real^2) IN s ==> x INSERT s = s`;
      TR_TENSOR_FLAT_CAP_CHAIN_RULES];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL TR_TENSOR_FLAT_CAP_FRAME) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^2->bool`; `h:real^2->real`; `y:real^2->real`;
                 `x:real->real^2`; `start:real`; `start:real`; `&0`;
                 `s:real^2->bool`] TR_TENSOR_FLAT_CAP_FRAME_CHAIN) THEN
  ASM_SIMP_TAC[REAL_LE_REFL; REAL_LT_IMP_LE; SUBSET_REFL] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_FLAT_CAP_FRAME_COVER];
    ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_flat_cap_frame_stage] THEN
  SUBGOAL_THEN `(x:real->real^2) start IN s` ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_flat_cap_frame]; ALL_TAC] THEN
  ASM_SIMP_TAC[SET_RULE `(x:real^2) IN s ==> x INSERT s = s`]);;
