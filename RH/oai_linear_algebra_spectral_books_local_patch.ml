(* ========================================================================= *)
(* Local comparison at a site of a convex Euclidean patch: shrinking the     *)
(* configuration about the site puts the contracted points in its convex     *)
(* hull; divided by the step, the prices of the contracted configurations    *)
(* converge to tangent mean widths; a large dilation isolates the directions *)
(* that support the original site.                                           *)
(*                                                                           *)
(* The statements are for the plane, real^2. The eventual bounds are         *)
(* explicit: for all h with 0 < h < d, for some d > 0.                       *)
(*                                                                           *)
(* Priority: real (prioritize_real).                                         *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/oai_linear_algebra_spectral_books_patch_increment.ml";;
needs "RH/oai_linear_algebra_spectral_books_width_partition.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Tangent mean widths at a site y: divided by the step h, the prices of     *)
(* the contracted configurations y + h u converge to the mean width of u.    *)
(* ------------------------------------------------------------------------- *)

let oai_linear_algebra_spectral_books_has_tangent_mean_width = new_definition
 `oai_linear_algebra_spectral_books_has_tangent_mean_width
    (delta:(real^2->bool)->real) (y:real^2) <=>
    !u. FINITE u /\ ~(u = {})
        ==> ((\h. delta (IMAGE (\w. y + h % w) u) / h)
             ---> oai_linear_algebra_spectral_books_mean_width u)
            (atreal (&0) within {h | &0 < h})`;;

(* ------------------------------------------------------------------------- *)
(* For small steps h the increment of the price at y + h v, divided by h,    *)
(* is at most the increment of the mean width at v of the centered sites     *)
(* dilated by m, up to e.                                                    *)
(* ------------------------------------------------------------------------- *)

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_EVENTUALLY_PRICE_INCREMENT_DIV_LE_DILATED =
 prove
 (`!delta s (y:real^2) v m e.
        (!s t. FINITE t /\ ~(s = {}) /\ s SUBSET t ==> delta s <= delta t) /\
        oai_linear_algebra_spectral_books_intersecting_submodular delta /\
        FINITE s /\
        (!t. FINITE t /\ t SUBSET convex hull s ==> delta (s UNION t) = delta s) /\
        y IN s /\
        oai_linear_algebra_spectral_books_has_tangent_mean_width delta y /\
        &0 < m /\ &0 < e
        ==> ?d. &0 < d /\
                !h. &0 < h /\ h < d
                    ==> (delta ((y + h % v) INSERT s) - delta s) / h <=
                        oai_linear_algebra_spectral_books_mean_width
                          (v INSERT IMAGE (\x. m % x)
                             (oai_linear_algebra_spectral_books_centered_sites s y)) -
                        oai_linear_algebra_spectral_books_mean_width
                          (IMAGE (\x. m % x)
                             (oai_linear_algebra_spectral_books_centered_sites s y)) +
                        e`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `U = IMAGE (\x:real^2. m % x)
              (oai_linear_algebra_spectral_books_centered_sites s y)` THEN
  SUBGOAL_THEN `FINITE (U:real^2->bool) /\ ~(U = {})` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[oai_linear_algebra_spectral_books_centered_sites; FINITE_IMAGE;
     IMAGE_EQ_EMPTY];
    ALL_TAC] THEN
  UNDISCH_TAC
   `oai_linear_algebra_spectral_books_has_tangent_mean_width delta (y:real^2)` THEN
  REWRITE_TAC[oai_linear_algebra_spectral_books_has_tangent_mean_width] THEN
  DISCH_THEN(fun th -> MP_TAC(SPEC `U:real^2->bool` th) THEN
                       MP_TAC(SPEC `(v:real^2) INSERT U` th)) THEN
  ASM_REWRITE_TAC[FINITE_INSERT; NOT_INSERT_EMPTY; IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP REALLIM_SUB) THEN
  REWRITE_TAC[REALLIM_WITHINREAL; IN_ELIM_THM; REAL_SUB_RZERO] THEN
  DISCH_THEN(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `min d1 (inv m)` THEN
  ASM_SIMP_TAC[REAL_LT_MIN; REAL_LT_INV_EQ] THEN
  X_GEN_TAC `h:real` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `h:real`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[IMAGE_CLAUSES] THEN DISCH_TAC THEN
  SUBGOAL_THEN `h * m < &1` ASSUME_TAC THENL
   [MP_TAC(SPECL [`h:real`; `&1`; `m:real`] REAL_LT_RDIV_EQ) THEN
    ASM_REWRITE_TAC[real_div; REAL_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (\w:real^2. y + h % w) U SUBSET convex hull s`
  ASSUME_TAC THENL
   [EXPAND_TAC "U" THEN
    REWRITE_TAC[oai_linear_algebra_spectral_books_centered_sites; SUBSET;
      FORALL_IN_IMAGE] THEN
    X_GEN_TAC `a:real^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN `y + h % m % (a - y:real^2) =
                  (&1 - h * m) % y + (h * m) % a` SUBST1_TAC THENL
     [VECTOR_ARITH_TAC; ALL_TAC] THEN
    ASM_SMT_TAC[convex; CONVEX_CONVEX_HULL; HULL_INC; REAL_LE_MUL];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `(delta ((y + h % v) INSERT IMAGE (\w:real^2. y + h % w) U) -
    delta (IMAGE (\w:real^2. y + h % w) U)) / h` THEN
  ASM_SMT_TAC[REAL_LE_DIV2_EQ;
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_PRICE_INCREMENT_LE_OF_HULL_PATCH; FINITE_IMAGE;
    IMAGE_EQ_EMPTY]);;

(* ------------------------------------------------------------------------- *)
(* For small steps h the same quotient is at most sqrt(2 pi) times the       *)
(* Gaussian integral of max (u dot v) 0 over the normal cone at zero of the  *)
(* centered sites, up to e.                                                  *)
(* ------------------------------------------------------------------------- *)

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_EVENTUALLY_PRICE_INCREMENT_DIV_LE_NORMAL_CONE =
 prove
 (`!delta s (y:real^2) v e.
        (!s t. FINITE t /\ ~(s = {}) /\ s SUBSET t ==> delta s <= delta t) /\
        oai_linear_algebra_spectral_books_intersecting_submodular delta /\
        FINITE s /\
        (!t. FINITE t /\ t SUBSET convex hull s ==> delta (s UNION t) = delta s) /\
        y IN s /\
        oai_linear_algebra_spectral_books_has_tangent_mean_width delta y /\
        &0 < e
        ==> ?d. &0 < d /\
                !h. &0 < h /\ h < d
                    ==> (delta ((y + h % v) INSERT s) - delta s) / h <=
                        sqrt(&2 * pi) *
                        oai_linear_algebra_spectral_books_std_gaussian_integral
                          (\u. if u IN oai_linear_algebra_spectral_books_normal_cone_at_zero
                                         (oai_linear_algebra_spectral_books_centered_sites
                                            s y)
                               then max (u dot v) (&0) else &0) + e`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE (oai_linear_algebra_spectral_books_centered_sites s (y:real^2)) /\
    vec 0 IN oai_linear_algebra_spectral_books_centered_sites s y`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[oai_linear_algebra_spectral_books_centered_sites; FINITE_IMAGE; IN_IMAGE;
      VECTOR_SUB_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`oai_linear_algebra_spectral_books_centered_sites s (y:real^2)`;
    `v:real^2`]
   OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_TENDSTO_MEAN_WIDTH_INSERT_SMUL_SUB) THEN
  ASM_REWRITE_TAC[REALLIM_AT_POSINFINITY] THEN
  DISCH_THEN(MP_TAC o SPEC `e / &2`) THEN ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN
  MP_TAC(ISPECL [`delta:(real^2->bool)->real`; `s:real^2->bool`;
                 `y:real^2`; `v:real^2`; `max b (&1)`; `e / &2`]
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_EVENTUALLY_PRICE_INCREMENT_DIV_LE_DILATED) THEN
  ASM_REWRITE_TAC[REAL_HALF] THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[]);;
