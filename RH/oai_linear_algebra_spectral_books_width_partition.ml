(* ========================================================================= *)
(* Splitting mean width over the maximizing sites: the normal cones of the   *)
(* sites cover all directions and overlap only in negligible sets, which     *)
(* gives the sum of the normal cone marginals at the end of the flat         *)
(* diagonal law.                                                             *)
(*                                                                           *)
(* Encoding as in Tensor/oai_linear_algebra_spectral_books_width.ml (the     *)
(* plane, real^2): the integral over a normal cone is the Gaussian integral  *)
(* of the integrand times the indicator of the cone; the indicator is        *)
(* written with a conditional.                                               *)
(*                                                                           *)
(* Priority: real (prioritize_real).                                         *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/oai_linear_algebra_spectral_books_width.ml";;
needs "RH/oai_linear_algebra_spectral_books_gaussian_ties.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The sites centered at v: u is in their normal cone at zero if and only    *)
(* if u dot w <= u dot v for all sites w.                                    *)
(* ------------------------------------------------------------------------- *)

let oai_linear_algebra_spectral_books_centered_sites = new_definition
 `oai_linear_algebra_spectral_books_centered_sites (s:real^2->bool) (v:real^2) =
    IMAGE (\x. x - v) s`;;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_MEM_NORMAL_CONE_AT_ZERO_CENTERED_SITES =
 prove
 (`!s v u:real^2.
        u IN oai_linear_algebra_spectral_books_normal_cone_at_zero
               (oai_linear_algebra_spectral_books_centered_sites s v) <=>
        !w. w IN s ==> u dot w <= u dot v`,
  REWRITE_TAC[oai_linear_algebra_spectral_books_normal_cone_at_zero;
              oai_linear_algebra_spectral_books_centered_sites;
              IN_ELIM_THM; FORALL_IN_IMAGE; DOT_RSUB;
              REAL_ARITH `a - b <= &0 <=> a <= b`]);;

(* ------------------------------------------------------------------------- *)
(* For a direction u without ties the terms max (u dot v) 0 on the normal    *)
(* cones of the sites v sum to the support function at u.                    *)
(* ------------------------------------------------------------------------- *)

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SUM_NORMAL_CONE_INDICATORS = prove
 (`!s u:real^2.
        FINITE s /\ vec 0 IN s /\
        (!x y. x IN s /\ y IN s /\ u dot x = u dot y ==> x = y)
        ==> sum s (\v. if u IN oai_linear_algebra_spectral_books_normal_cone_at_zero
                                 (oai_linear_algebra_spectral_books_centered_sites s v)
                       then max (u dot v) (&0) else &0) =
            oai_linear_algebra_spectral_books_support s u`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_MEM_NORMAL_CONE_AT_ZERO_CENTERED_SITES] THEN
  MP_TAC(SPEC_ALL OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SUPPORT_MAX) THEN
  ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `v0:real^2` STRIP_ASSUME_TAC)
    ASSUME_TAC) THEN
  TRANS_TAC EQ_TRANS
   `sum s (\v:real^2. if v = v0 then max (u dot v0) (&0) else &0)` THEN
  ASM_SMT_TAC[SUM_EQ; SUM_DELTA;
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SUPPORT_NONNEG_OF_ZERO_MEM]);;

(* ------------------------------------------------------------------------- *)
(* The normal cone marginals sum to the mean width.                          *)
(* ------------------------------------------------------------------------- *)

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_WIDTH_PARTITION_CONE_INTEGRABLE = prove
 (`!c v:real^2.
        lebesgue_measurable c
        ==> oai_linear_algebra_spectral_books_std_gaussian_integrable
              (\u. if u IN c then max (u dot v) (&0) else &0)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRABLE_BOUND THEN
  EXISTS_TAC `\u:real^2. max (u dot v) (&0)` THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[o_DEF; COND_RAND; LIFT_NUM] THEN
    MATCH_MP_TAC MEASURABLE_ON_RESTRICT THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON THEN
    MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
    X_GEN_TAC `x:real^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(\u:real^2. lift(max (u dot v) (&0))) =
                  lift o (\u. max ((\u. v dot u) u) ((\u. &0) u))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_DEF; DOT_SYM]; ALL_TAC] THEN
    ASM_SMT_TAC[REAL_CONTINUOUS_CONTINUOUS1; REAL_CONTINUOUS_MAX; REAL_CONTINUOUS_CONST;
      CONTINUOUS_AT_LIFT_DOT];
    MATCH_MP_TAC OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRABLE_MAX THEN
    REWRITE_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRABLE_CONST;
                OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRABLE_INNER];
    ASM_SMT_TAC[]]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SUM_NORMAL_CONE_MARGINALS = prove
 (`!s:real^2->bool.
        FINITE s /\ vec 0 IN s
        ==> sum s (\v. sqrt(&2 * pi) *
                       oai_linear_algebra_spectral_books_std_gaussian_integral
                         (\u. if u IN oai_linear_algebra_spectral_books_normal_cone_at_zero
                                        (oai_linear_algebra_spectral_books_centered_sites s v)
                              then max (u dot v) (&0) else &0)) =
            oai_linear_algebra_spectral_books_mean_width s`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[SUM_LMUL; oai_linear_algebra_spectral_books_mean_width] THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`\v:real^2 u:real^2.
        if u IN oai_linear_algebra_spectral_books_normal_cone_at_zero
                  (oai_linear_algebra_spectral_books_centered_sites s v)
        then max (u dot v) (&0) else &0`;
    `s:real^2->bool`]
   OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRAL_SUM) THEN
  ASM_SMT_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_WIDTH_PARTITION_CONE_INTEGRABLE;
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_MEASURABLE_SET_NORMAL_CONE_AT_ZERO;
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRAL_EQ_AE;
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_AE_NO_TIES;
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SUM_NORMAL_CONE_INDICATORS]);;
