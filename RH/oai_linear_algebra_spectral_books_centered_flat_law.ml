(* ========================================================================= *)
(* Diagonal prices in a convex Euclidean patch: rescaled at an interior      *)
(* point, the finite price inequalities pass to the limit, which satisfies   *)
(* the homogeneous flat law, so every tangent price is the mean width; the   *)
(* normal cone estimates integrate these local identities along dilations.   *)
(*                                                                           *)
(* The statements are for the plane, real^2.                                 *)
(*                                                                           *)
(* Priority: real (prioritize_real).                                         *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/oai_linear_algebra_spectral_books_euclidean_price.ml";;
needs "RH/oai_linear_algebra_spectral_books_flat_patch.ml";;
needs "RH/oai_linear_algebra_spectral_books_minkowski_density.ml";;
needs "RH/oai_linear_algebra_spectral_books_patch_continuity.ml";;
needs "RH/oai_linear_algebra_spectral_books_patch_hull.ml";;
needs "RH/oai_linear_algebra_spectral_books_tangent_properties.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* At an interior point of the patch the tangent price is the mean width.    *)
(* ------------------------------------------------------------------------- *)

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_DIAGONAL_PRICE_LAWS_ON_HAS_TANGENT_MEAN_WIDTH =
 prove
 (`!c delta (y:real^2).
        oai_linear_algebra_spectral_books_diagonal_price_laws_on c delta /\
        y IN interior c
        ==> oai_linear_algebra_spectral_books_has_tangent_mean_width delta y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(y:real^2) IN c` ASSUME_TAC THENL
   [ASM_MESON_TAC[INTERIOR_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:real^2->bool`; `delta:(real^2->bool)->real`; `y:real^2`]
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_DIAGONAL_PRICE_LAWS_ON_SINGLETON) THEN
  MP_TAC(ISPECL [`c:real^2->bool`; `delta:(real^2->bool)->real`]
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_DIAGONAL_PRICE_LAWS_ON_NONNEG) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [oai_linear_algebra_spectral_books_diagonal_price_laws_on]) THEN
  MP_TAC(SPEC_ALL OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_EXISTS_TANGENT_PRICE_AT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `D:(real^2->bool)->real`) THEN
  SUBGOAL_THEN `!a b:real^2. (D:(real^2->bool)->real) {a,b} = dist(a,b)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    MATCH_MP_TAC(ISPEC `atreal (&0) within {h | &0 < h}` REALLIM_UNIQUE) THEN
    EXISTS_TAC `\h. (delta:(real^2->bool)->real)
                      (IMAGE (\w:real^2. y + h % w) {a,b}) / h` THEN
    REWRITE_TAC[TRIVIAL_LIMIT_ATREAL_RIGHT] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[oai_linear_algebra_spectral_books_is_tangent_price_at; FINITE_INSERT;
       FINITE_EMPTY; NOT_INSERT_EMPTY];
      ALL_TAC] THEN
    MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN
    EXISTS_TAC `\h:real. dist(a:real^2,b)` THEN REWRITE_TAC[REALLIM_CONST; EVENTUALLY_WITHINREAL;
      IN_ELIM_THM; REAL_SUB_RZERO] THEN
    MP_TAC(ISPECL [`c:real^2->bool`; `y:real^2`; `{a:real^2,b}`]
      OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_EVENTUALLY_PATCH_IMAGE_SUBSET) THEN
    ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:real` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `h:real` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `h:real`) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[IMAGE_CLAUSES; INSERT_SUBSET; EMPTY_SUBSET] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[dist; VECTOR_ARITH `(y + h % a) - (y + h % b):real^2 = h % (a - b)`; NORM_MUL;
      REAL_ARITH `&0 < h ==> abs h = h`] THEN
    UNDISCH_TAC `&0 < h` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b e:real^2. (D:(real^2->bool)->real) {a,b,e} <=
                   (dist(a,b) + dist(b,e) + dist(e,a)) / &2`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    MATCH_MP_TAC(ISPEC `atreal (&0) within {h | &0 < h}` REALLIM_UBOUND) THEN
    EXISTS_TAC `\h. (delta:(real^2->bool)->real)
                      (IMAGE (\w:real^2. y + h % w) {a,b,e}) / h` THEN
    REWRITE_TAC[TRIVIAL_LIMIT_ATREAL_RIGHT] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[oai_linear_algebra_spectral_books_is_tangent_price_at; FINITE_INSERT;
       FINITE_EMPTY; NOT_INSERT_EMPTY];
      ALL_TAC] THEN
    REWRITE_TAC[EVENTUALLY_WITHINREAL; IN_ELIM_THM; REAL_SUB_RZERO] THEN
    MP_TAC(ISPECL [`c:real^2->bool`; `y:real^2`; `{a:real^2,b,e}`]
      OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_EVENTUALLY_PATCH_IMAGE_SUBSET) THEN
    ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:real` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `h:real` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `h:real`) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[IMAGE_CLAUSES; INSERT_SUBSET; EMPTY_SUBSET] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    TRANS_TAC REAL_LE_TRANS `(dist(y + h % a:real^2,y + h % b) + dist(y + h % b,y + h % e) + dist(y
      + h % e,y + h % a)) / &2` THEN
    ASM_SIMP_TAC[dist; VECTOR_ARITH `(y + h % a) - (y + h % b):real^2 = h % (a - b)`; NORM_MUL;
      REAL_ARITH `&0 < h ==> abs h = h`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SMT_TAC[oai_linear_algebra_spectral_books_has_tangent_mean_width;
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_HOMOGENEOUS_FLAT_LAW_OF_TRIANGLE_LE;
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_IS_TANGENT_PRICE_AT_JOINTLY_CONVEX;
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_IS_TANGENT_PRICE_AT_MONOTONE;
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_IS_TANGENT_PRICE_AT_INTERSECTING_SUBMODULAR;
    oai_linear_algebra_spectral_books_intersecting_submodular;
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_IS_TANGENT_PRICE_AT_HOMOGENEOUS;
    oai_linear_algebra_spectral_books_is_tangent_price_at]);;

(* ------------------------------------------------------------------------- *)
(* The centered flat law: for a convex patch with 0 in its interior, the     *)
(* price of a finite subset that contains 0 is its mean width.               *)
(* ------------------------------------------------------------------------- *)

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_CENTERED_FLAT_DIAGONAL_LAW = prove
 (`!c delta s:real^2->bool.
        oai_linear_algebra_spectral_books_diagonal_price_laws_on c delta /\
        convex c /\ vec 0 IN interior c /\
        FINITE s /\ vec 0 IN s /\ s SUBSET c
        ==> delta s = oai_linear_algebra_spectral_books_mean_width s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(vec 0:real^2) IN c` ASSUME_TAC THENL
   [ASM_MESON_TAC[INTERIOR_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:real^2->bool`; `delta:(real^2->bool)->real`; `vec 0:real^2`]
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_DIAGONAL_PRICE_LAWS_ON_SINGLETON) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [oai_linear_algebra_spectral_books_diagonal_price_laws_on]) THEN
  SUBGOAL_THEN `!t x:real^2. &0 <= t /\ t <= &1 /\ x IN c ==> t % x IN c`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `t % x:real^2 = (&1 - t) % vec 0 + t % x` SUBST1_TAC THENL
     [VECTOR_ARITH_TAC; ALL_TAC] THEN
    ASM_SMT_TAC[convex];
    ALL_TAC] THEN
  MATCH_MP_TAC
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_FLAT_DIAGONAL_LAW_OF_TANGENT_MEAN_WIDTH THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_JOINTLY_CONVEX_PRICE_ON_PRICE_UNION_OF_SUBSET_CONVEX_HULL THEN
  EXISTS_TAC `c:real^2->bool` THEN
  ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; SUBSET; FORALL_IN_IMAGE] THEN ASM_SMT_TAC[];
    MP_TAC(ISPECL [`c:real^2->bool`; `delta:(real^2->bool)->real`;
                 `s:real^2->bool`; `vec 0:real^2`; `real_interval[&0,&1]`]
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_JOINTLY_CONVEX_PRICE_ON_CONVEX_ON_DILATION) THEN
  ASM_REWRITE_TAC[VECTOR_ADD_LID; IS_REALINTERVAL_INTERVAL; IN_REAL_INTERVAL] THEN
  ASM_SMT_TAC[];
    MATCH_MP_TAC OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_CONTINUOUS_ON_PRICE_IMAGE THEN
    EXISTS_TAC `c:real^2->bool` THEN ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_SMT_TAC[LIM_VMUL;
      TENDSTO_REAL; REALLIM_WITHINREAL_ID];
    REPEAT STRIP_TAC THEN
  MATCH_MP_TAC
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_DIAGONAL_PRICE_LAWS_ON_HAS_TANGENT_MEAN_WIDTH THEN
  EXISTS_TAC `c:real^2->bool` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`c:real^2->bool`; `&1 - t`; `v:real^2`; `vec 0:real^2`]
    IN_INTERIOR_CONVEX_SHRINK) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM SET_TAC[]; ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    VECTOR_ARITH_TAC]]);;
