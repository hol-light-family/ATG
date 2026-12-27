(* ========================================================================= *)
(* Gaussian mean width of a finite Euclidean configuration, normalized so    *)
(* that a segment has its length as width, and the first variation of the    *)
(* width when a site leaves the origin.                                      *)
(*                                                                           *)
(* Encoding (the plane, real^2).                                             *)
(*   - A finite configuration is a set s with the hypotheses FINITE s and    *)
(*     ~(s = {}) in the theorems (the values of the definitions at empty or  *)
(*     infinite sets are irrelevant).                                        *)
(*   - oai_linear_algebra_spectral_books_support s u is the sup of the       *)
(*     inner products u dot x over x IN s.                                   *)
(*   - oai_linear_algebra_spectral_books_mean_width s is sqrt(2 pi) times    *)
(*     the integral of the support function of s against the standard        *)
(*     Gaussian, with the Gaussian integral of                               *)
(*     Tensor/oai_linear_algebra_spectral_books_gaussian_absolute.ml.        *)
(*   - The integral over the normal cone                                     *)
(*     oai_linear_algebra_spectral_books_normal_cone_at_zero s is the        *)
(*     Gaussian integral of the function equal to the integrand on the cone  *)
(*     and 0 elsewhere.                                                      *)
(*   - The limit at infinity is taken in the net at_posinfinity; the         *)
(*     derivative from the right at 0 is has_real_derivative within the set  *)
(*     of positive reals.                                                    *)
(*   - That the normal cone is measurable is stated as closed and            *)
(*     lebesgue_measurable.                                                  *)
(*                                                                           *)
(* Priority: real (prioritize_real).                                         *)
(* ========================================================================= *)
(* Pruned for this repository: 17 of the 18 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/oai_linear_algebra_spectral_books_gaussian_absolute.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The support function, the normal cone at zero and the mean width.         *)
(* ------------------------------------------------------------------------- *)

let oai_linear_algebra_spectral_books_support = new_definition
 `oai_linear_algebra_spectral_books_support (s:real^2->bool) (u:real^2) =
    sup (IMAGE (\x. u dot x) s)`;;

let oai_linear_algebra_spectral_books_normal_cone_at_zero = new_definition
 `oai_linear_algebra_spectral_books_normal_cone_at_zero (s:real^2->bool) =
    {u:real^2 | !x. x IN s ==> u dot x <= &0}`;;

let oai_linear_algebra_spectral_books_mean_width = new_definition
 `oai_linear_algebra_spectral_books_mean_width (s:real^2->bool) =
    sqrt(&2 * pi) *
    oai_linear_algebra_spectral_books_std_gaussian_integral
      (oai_linear_algebra_spectral_books_support s)`;;

(* ------------------------------------------------------------------------- *)
(* The support function of a finite set.                                     *)
(* ------------------------------------------------------------------------- *)

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SUPPORT_MAX = prove
 (`!s:real^2->bool u.
        FINITE s /\ ~(s = {})
        ==> (?x. x IN s /\ oai_linear_algebra_spectral_books_support s u =
                           u dot x) /\
            (!x. x IN s ==> u dot x <= oai_linear_algebra_spectral_books_support s u)`,
  ASM_SMT_TAC[oai_linear_algebra_spectral_books_support; SUP_FINITE; FINITE_IMAGE;
    IMAGE_EQ_EMPTY; IN_IMAGE]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SUPPORT_LE = prove
 (`!s:real^2->bool u b.
        FINITE s /\ ~(s = {})
        ==> (oai_linear_algebra_spectral_books_support s u <= b <=>
             !x. x IN s ==> u dot x <= b)`,
  ASM_SIMP_TAC[oai_linear_algebra_spectral_books_support; REAL_SUP_LE_FINITE;
    FINITE_IMAGE; IMAGE_EQ_EMPTY; FORALL_IN_IMAGE]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SUPPORT_SING = prove
 (`!a u:real^2. oai_linear_algebra_spectral_books_support {a} u = u dot a`,
  REWRITE_TAC[oai_linear_algebra_spectral_books_support; IMAGE_CLAUSES;
              SUP_SING]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SUPPORT_CONTINUOUS = prove
 (`!s:real^2->bool u.
        FINITE s /\ ~(s = {})
        ==> oai_linear_algebra_spectral_books_support s real_continuous at u`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  SPEC_TAC(`s:real^2->bool`,`s:real^2->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN REWRITE_TAC[NOT_INSERT_EMPTY] THEN
  MAP_EVERY X_GEN_TAC [`x:real^2`; `t:real^2->bool`] THEN
  STRIP_TAC THEN X_GEN_TAC `u:real^2` THEN
  ASM_CASES_TAC `t:real^2->bool = {}` THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `oai_linear_algebra_spectral_books_support {x} =
                  (\u:real^2. x dot u)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SUPPORT_SING;
                  DOT_SYM];
      REWRITE_TAC[REAL_CONTINUOUS_CONTINUOUS1; CONTINUOUS_AT_LIFT_DOT]];
    SUBGOAL_THEN `oai_linear_algebra_spectral_books_support (x INSERT t) =
                  (\u:real^2. max ((\u. x dot u) u)
                    (oai_linear_algebra_spectral_books_support t u))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[FUN_EQ_THM; oai_linear_algebra_spectral_books_support;
                   IMAGE_CLAUSES; SUP_INSERT_FINITE; FINITE_IMAGE;
                   IMAGE_EQ_EMPTY; DOT_SYM];
      ASM_SMT_TAC[REAL_CONTINUOUS_MAX; REAL_CONTINUOUS_CONTINUOUS1;
        CONTINUOUS_AT_LIFT_DOT]]]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SUPPORT_INSERT = prove
 (`!s v u:real^2.
        FINITE s /\ ~(s = {})
        ==> oai_linear_algebra_spectral_books_support (v INSERT s) u =
            max (u dot v) (oai_linear_algebra_spectral_books_support s u)`,
  ASM_SMT_TAC[oai_linear_algebra_spectral_books_support; IMAGE_CLAUSES;
    SUP_INSERT_FINITE; FINITE_IMAGE; IMAGE_EQ_EMPTY]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_WIDTH_SUPPORT_UNIQUE = prove
 (`!s:real^2->bool u m.
        FINITE s /\ ~(s = {}) /\
        (?x. x IN s /\ m = u dot x) /\ (!x. x IN s ==> u dot x <= m)
        ==> oai_linear_algebra_spectral_books_support s u = m`,
  ASM_SMT_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SUPPORT_MAX]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SUPPORT_SMUL = prove
 (`!s u:real^2 a.
        FINITE s /\ ~(s = {}) /\ &0 <= a
        ==> oai_linear_algebra_spectral_books_support (IMAGE (\x. a % x) s) u =
            a * oai_linear_algebra_spectral_books_support s u`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_WIDTH_SUPPORT_UNIQUE THEN
  ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; EXISTS_IN_IMAGE; FORALL_IN_IMAGE;
               DOT_RMUL] THEN
  ASM_SMT_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SUPPORT_MAX; REAL_LE_LMUL]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SUPPORT_NONNEG_OF_ZERO_MEM = prove
 (`!s u:real^2.
        FINITE s /\ vec 0 IN s
        ==> &0 <= oai_linear_algebra_spectral_books_support s u`,
  ASM_SMT_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SUPPORT_MAX; DOT_RZERO]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_MEM_NORMAL_CONE_AT_ZERO_IFF = prove
 (`!s u:real^2.
        FINITE s /\ vec 0 IN s
        ==> (u IN oai_linear_algebra_spectral_books_normal_cone_at_zero s <=>
             oai_linear_algebra_spectral_books_support s u = &0)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[oai_linear_algebra_spectral_books_normal_cone_at_zero;
              IN_ELIM_THM] THEN
  ASM_SMT_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SUPPORT_LE;
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SUPPORT_NONNEG_OF_ZERO_MEM]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_MEASURABLE_SET_NORMAL_CONE_AT_ZERO = prove
 (`!s:real^2->bool.
        closed (oai_linear_algebra_spectral_books_normal_cone_at_zero s) /\
        lebesgue_measurable
          (oai_linear_algebra_spectral_books_normal_cone_at_zero s)`,
  GEN_TAC THEN MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN
  REWRITE_TAC[LEBESGUE_MEASURABLE_CLOSED] THEN
  SUBGOAL_THEN `oai_linear_algebra_spectral_books_normal_cone_at_zero s =
                INTERS {{u:real^2 | x dot u <= &0} | x IN s}` SUBST1_TAC THENL
   [REWRITE_TAC[oai_linear_algebra_spectral_books_normal_cone_at_zero; EXTENSION;
      INTERS_GSPEC; IN_ELIM_THM] THEN MESON_TAC[DOT_SYM];
    ASM_SIMP_TAC[CLOSED_INTERS; FORALL_IN_GSPEC; CLOSED_HALFSPACE_LE]]);;

(* ------------------------------------------------------------------------- *)
(* Integrability of the support function, the mean width of a dilated set,   *)
(* and the increment of the mean width when a site is inserted.              *)
(* ------------------------------------------------------------------------- *)

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_INTEGRABLE_SUPPORT = prove
 (`!s:real^2->bool.
        FINITE s /\ ~(s = {})
        ==> oai_linear_algebra_spectral_books_std_gaussian_integrable
              (oai_linear_algebra_spectral_books_support s)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRABLE_LINEAR_GROWTH THEN
  MAP_EVERY EXISTS_TAC [`&0`; `sum s (\x:real^2. norm x)`] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[CONTINUOUS_IMP_MEASURABLE_ON; CONTINUOUS_AT_IMP_CONTINUOUS_ON;
     REAL_CONTINUOUS_CONTINUOUS1; OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SUPPORT_CONTINUOUS];
    X_GEN_TAC `u:real^2` THEN
    MP_TAC(SPEC_ALL OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SUPPORT_MAX) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:real^2` STRIP_ASSUME_TAC o CONJUNCT1) THEN
    ASM_REWRITE_TAC[REAL_ADD_LID] THEN
    TRANS_TAC REAL_LE_TRANS `norm(u:real^2) * norm(x:real^2)` THEN
    REWRITE_TAC[NORM_CAUCHY_SCHWARZ_ABS] THEN
    GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SMT_TAC[NORM_POS_LE; SUM_SUBSET_SIMPLE;
      SUM_SING]]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_MEAN_WIDTH_SMUL = prove
 (`!s:real^2->bool a.
        FINITE s /\ ~(s = {}) /\ &0 <= a
        ==> oai_linear_algebra_spectral_books_mean_width (IMAGE (\x. a % x) s) =
            a * oai_linear_algebra_spectral_books_mean_width s`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[oai_linear_algebra_spectral_books_mean_width] THEN
  SUBGOAL_THEN
   `oai_linear_algebra_spectral_books_support (IMAGE (\x:real^2. a % x) s) =
    (\u. a * oai_linear_algebra_spectral_books_support s u)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[FUN_EQ_THM; OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SUPPORT_SMUL];
    ASM_SMT_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRAL_CMUL;
      OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_INTEGRABLE_SUPPORT]]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_MEAN_WIDTH_INSERT_SMUL_SUB = prove
 (`!s v:real^2 a.
        FINITE s /\ ~(s = {}) /\ &0 <= a
        ==> oai_linear_algebra_spectral_books_mean_width
              (v INSERT IMAGE (\x. a % x) s) -
            oai_linear_algebra_spectral_books_mean_width (IMAGE (\x. a % x) s) =
            sqrt(&2 * pi) *
            oai_linear_algebra_spectral_books_std_gaussian_integral
              (\u. max (u dot v - a * oai_linear_algebra_spectral_books_support s u)
                       (&0))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `t = IMAGE (\x:real^2. a % x) s` THEN
  SUBGOAL_THEN `FINITE (t:real^2->bool) /\ ~(t = {})` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY];
    ALL_TAC] THEN
  REWRITE_TAC[oai_linear_algebra_spectral_books_mean_width;
              GSYM REAL_SUB_LDISTRIB] THEN
  AP_TERM_TAC THEN
  ASM_SIMP_TAC[GSYM OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRAL_SUB;
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_INTEGRABLE_SUPPORT; FINITE_INSERT;
    NOT_INSERT_EMPTY] THEN ASM_SMT_TAC[FUN_EQ_THM;
      OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SUPPORT_INSERT;
      OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SUPPORT_SMUL]);;

(* ------------------------------------------------------------------------- *)
(* The limit of the increment as the dilation factor tends to infinity.      *)
(* ------------------------------------------------------------------------- *)

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_TENDSTO_MEAN_WIDTH_INSERT_SMUL_SUB = prove
 (`!s v:real^2.
        FINITE s /\ vec 0 IN s
        ==> ((\a. oai_linear_algebra_spectral_books_mean_width
                    (v INSERT IMAGE (\x. a % x) s) -
                  oai_linear_algebra_spectral_books_mean_width
                    (IMAGE (\x. a % x) s))
             ---> sqrt(&2 * pi) *
                  oai_linear_algebra_spectral_books_std_gaussian_integral
                    (\u. if u IN oai_linear_algebra_spectral_books_normal_cone_at_zero s
                         then max (u dot v) (&0) else &0))
            at_posinfinity`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(s:real^2->bool = {})` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC
   `\a. sqrt(&2 * pi) *
        oai_linear_algebra_spectral_books_std_gaussian_integral
          (\u. max (u dot v - a * oai_linear_algebra_spectral_books_support s u)
                   (&0))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[EVENTUALLY_AT_POSINFINITY] THEN EXISTS_TAC `&0` THEN
    ASM_SMT_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_MEAN_WIDTH_INSERT_SMUL_SUB];
    MATCH_MP_TAC REALLIM_LMUL THEN
    MP_TAC(ISPECL
     [`\a (u:real^2). max (u dot v - a *
                           oai_linear_algebra_spectral_books_support s u) (&0)`;
      `\u:real^2. max (u dot v) (&0)`;
      `\u:real^2. if u IN oai_linear_algebra_spectral_books_normal_cone_at_zero s
                  then max (u dot v) (&0) else &0`]
     OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRAL_DOMINATED) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `a:real` THEN
      MATCH_MP_TAC OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRABLE_MAX THEN
      REWRITE_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRABLE_CONST] THEN
      MATCH_MP_TAC OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRABLE_SUB THEN
      REWRITE_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRABLE_INNER] THEN
      MATCH_MP_TAC OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRABLE_CMUL THEN
      ASM_SIMP_TAC[ETA_AX; OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_INTEGRABLE_SUPPORT];
      MATCH_MP_TAC OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRABLE_MAX THEN
      REWRITE_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRABLE_CONST;
                  OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRABLE_INNER];
      ASM_SMT_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SUPPORT_NONNEG_OF_ZERO_MEM;
        REAL_LE_MUL];
      X_GEN_TAC `u:real^2` THEN
      ASM_SIMP_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_MEM_NORMAL_CONE_AT_ZERO_IFF] THEN
      COND_CASES_TAC THEN
      ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_SUB_RZERO; REALLIM_CONST] THEN
      MATCH_MP_TAC REALLIM_EVENTUALLY THEN
      MP_TAC(SPEC_ALL OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SUPPORT_NONNEG_OF_ZERO_MEM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN `&0 < oai_linear_algebra_spectral_books_support s u`
      ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[EVENTUALLY_AT_POSINFINITY] THEN
      EXISTS_TAC
       `(u dot v + &1) / oai_linear_algebra_spectral_books_support s u` THEN
      X_GEN_TAC `a:real` THEN
      ASM_SIMP_TAC[real_ge; REAL_LE_LDIV_EQ] THEN
      REAL_ARITH_TAC]]);;
