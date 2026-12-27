(* ========================================================================= *)
(* Passing from interior tangent prices to the price of a Euclidean patch:   *)
(* at a positive dilation the marginal bound at each occupied site involves  *)
(* its normal cone, and these cones partition the directions up to null      *)
(* sets; the convex dilation profile then has slope the mean width.          *)
(*                                                                           *)
(* Encoding (the plane, real^2): the tangent mean widths are assumed at      *)
(* the dilations t with 0 <= t < 1, the hull condition at the t in           *)
(* real_interval(&0,&1).                                                     *)
(*                                                                           *)
(* Priority: real (prioritize_real).                                         *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/oai_linear_algebra_spectral_books_convex_patch.ml";;
needs "RH/oai_linear_algebra_spectral_books_local_patch.ml";;
needs "RH/oai_linear_algebra_spectral_books_spine_conditioning.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The normal cone at zero of the centered sites does not change under a     *)
(* positive dilation.                                                        *)
(* ------------------------------------------------------------------------- *)

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_NORMAL_CONE_AT_ZERO_CENTERED_SITES_SMUL =
 prove
 (`!s (v:real^2) t.
        &0 < t
        ==> oai_linear_algebra_spectral_books_normal_cone_at_zero
              (oai_linear_algebra_spectral_books_centered_sites
                 (IMAGE (\x. t % x) s) (t % v)) =
            oai_linear_algebra_spectral_books_normal_cone_at_zero
              (oai_linear_algebra_spectral_books_centered_sites s v)`,
  ASM_SIMP_TAC[EXTENSION;
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_MEM_NORMAL_CONE_AT_ZERO_CENTERED_SITES;
    FORALL_IN_IMAGE; DOT_RMUL; REAL_LE_LMUL_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The price of s is its mean width, from the tangent mean widths at the     *)
(* dilations of its sites.                                                   *)
(* ------------------------------------------------------------------------- *)

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_FLAT_DIAGONAL_LAW_OF_TANGENT_MEAN_WIDTH =
 prove
 (`!delta s:real^2->bool.
        (!s t. FINITE t /\ s SUBSET t ==> delta s <= delta t) /\
        oai_linear_algebra_spectral_books_intersecting_submodular delta /\
        FINITE s /\ vec 0 IN s /\ delta {vec 0} = &0 /\
        (!t u. t IN real_interval(&0,&1) /\ FINITE u /\
               u SUBSET convex hull (IMAGE (\x. t % x) s)
               ==> delta (IMAGE (\x. t % x) s UNION u) =
                   delta (IMAGE (\x. t % x) s)) /\
        (\t. delta (IMAGE (\x. t % x) s)) real_convex_on real_interval[&0,&1] /\
        (\t. delta (IMAGE (\x. t % x) s)) real_continuous_on
        real_interval[&0,&1] /\
        (!t v. &0 <= t /\ t < &1 /\ v IN s
               ==> oai_linear_algebra_spectral_books_has_tangent_mean_width
                     delta (t % v))
        ==> delta s = oai_linear_algebra_spectral_books_mean_width s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(s:real^2->bool = {})` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\t. (delta:(real^2->bool)->real) (IMAGE (\x:real^2. t % x) s)`;
    `oai_linear_algebra_spectral_books_mean_width s`]
   OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_CONVEX_PATCH_PRICE_EQ_OF_EVENTUALLY_INCREMENT_LE) THEN
  REWRITE_TAC[VECTOR_MUL_LID; IMAGE_ID; VECTOR_MUL_LZERO] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `IMAGE (\x:real^2. vec 0:real^2) s = {vec 0}` SUBST1_TAC THENL
     [ASM SET_TAC[]; ASM_REWRITE_TAC[]];
    FIRST_X_ASSUM(MP_TAC o SPECL [`&0`; `vec 0:real^2`]) THEN
    ASM_SIMP_TAC[REAL_LE_REFL; REAL_LT_01; VECTOR_MUL_RZERO;
      oai_linear_algebra_spectral_books_has_tangent_mean_width; VECTOR_ADD_LID];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
  ABBREV_TAC `st = IMAGE (\x:real^2. t % x) s` THEN
  SUBGOAL_THEN `FINITE (st:real^2->bool) /\ ~(st = {})` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "st" THEN ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &(CARD (s:real^2->bool))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_LT; ARITH_RULE `0 < n <=> ~(n = 0)`; CARD_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v:real^2. v IN s ==>
      eventually
       (\h. (delta ((t % v + h % v) INSERT st) - delta st) / h <=
            sqrt(&2 * pi) *
            oai_linear_algebra_spectral_books_std_gaussian_integral
              (\u. if u IN oai_linear_algebra_spectral_books_normal_cone_at_zero
                             (oai_linear_algebra_spectral_books_centered_sites s v)
                   then max (u dot v) (&0) else &0) +
            e / &(CARD s))
       (atreal (&0) within {h | &0 < h})`
  (LABEL_TAC "ev") THENL
   [X_GEN_TAC `v:real^2` THEN DISCH_TAC THEN
    REWRITE_TAC[EVENTUALLY_WITHINREAL; IN_ELIM_THM; REAL_SUB_RZERO] THEN
    MP_TAC(ISPECL [`delta:(real^2->bool)->real`; `st:real^2->bool`;
                   `t % v:real^2`; `v:real^2`; `e / &(CARD(s:real^2->bool))`]
      OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_EVENTUALLY_PRICE_INCREMENT_DIV_LE_NORMAL_CONE) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[];
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[];
        X_GEN_TAC `w:real^2->bool` THEN STRIP_TAC THEN EXPAND_TAC "st" THEN
        ASM_SIMP_TAC[IN_REAL_INTERVAL];
        ASM_SMT_TAC[IN_IMAGE];
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
        ASM_SIMP_TAC[REAL_LT_DIV]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `oai_linear_algebra_spectral_books_normal_cone_at_zero
        (oai_linear_algebra_spectral_books_centered_sites st (t % v:real^2)) =
      oai_linear_algebra_spectral_books_normal_cone_at_zero
        (oai_linear_algebra_spectral_books_centered_sites s v)`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_NORMAL_CONE_AT_ZERO_CENTERED_SITES_SMUL];
      ALL_TAC] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "ev" (MP_TAC o GEN_REWRITE_RULE I
   [GSYM(MATCH_MP EVENTUALLY_FORALL (CONJ (ASSUME `FINITE(s:real^2->bool)`)
      (ASSUME `~(s:real^2->bool = {})`)))]) THEN
  REWRITE_TAC[EVENTUALLY_WITHINREAL; IN_ELIM_THM; REAL_SUB_RZERO] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:real` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `h:real` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `h:real`) THEN
  ANTS_TAC THENL
   [ASM_REAL_ARITH_TAC;
    DISCH_THEN(ASSUME_TAC o MATCH_MP SUM_LE o
      CONJ (ASSUME `FINITE(s:real^2->bool)`))] THEN
  MP_TAC(ISPECL [`delta:(real^2->bool)->real`; `st:real^2->bool`;
                 `s:real^2->bool`; `\x:real^2. (t + h) % x`]
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_CONDITIONING_IMAGE_LE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  TRANS_TAC REAL_LE_TRANS `sum s (\i:real^2. (delta ((t % i + h % i) INSERT st) - delta st)
    / h)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[real_div; SUM_RMUL] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE; GSYM VECTOR_ADD_RDISTRIB] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SMT_TAC[SUM_ADD; SUM_CONST;
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SUM_NORMAL_CONE_MARGINALS; REAL_DIV_LMUL]);;
