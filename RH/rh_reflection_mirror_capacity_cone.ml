(* ========================================================================= *)
(* The cone increment equality of the capacity lemma of the ERH paper        *)
(* (RH_REFLECTION_MIRROR_CAPACITY_CONE_INCREMENT). Over controls S in the    *)
(* lower half plane, for a point a of the open upper half plane there is a   *)
(* tilt e > 0 such that for the steps b = a + d (2 s, 0) and                 *)
(* c = a + d (s, e) (d > 0, |s| = 1) the flat width increment of c over the  *)
(* pair a, b is the same with S added.                                       *)
(*                                                                           *)
(* Encoding: the flat width is tr_tensor_flat_width of                       *)
(* Tensor/tr_tensor_flat_defs.ml on finite sets of real^2; the controls are  *)
(* rh_reflection_mirror_controls S (it includes FINITE S); the steps b and   *)
(* c are written out; the vector with entries u and w is vector[u; w], the   *)
(* second coordinate of a is a$2. The lemmas                                 *)
(* RH_REFLECTION_MIRROR_CAPACITY_CONE_INC_LEMMA, _CONE_DOMINATE and          *)
(* _CONE_LEMMA are internal to the proof.                                    *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_reflection_mirror_pages.ml";;
needs "Tensor/tr_tensor_flat_defs.ml";;
needs "RH/rh_tensor_rate_mean_width.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_REFLECTION_MIRROR_CAPACITY_CONE_INC_LEMMA = prove
 (`!A S (v:real^2).
        FINITE A /\ ~(A = {}) /\ FINITE S /\
        (!u. oai_linear_algebra_spectral_books_support A u < u dot v
             ==> !x. x IN S ==> u dot x <= oai_linear_algebra_spectral_books_support A u)
        ==> tr_tensor_flat_width (v INSERT A) - tr_tensor_flat_width A =
            tr_tensor_flat_width (v INSERT (A UNION S)) -
            tr_tensor_flat_width (A UNION S)`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[tr_tensor_flat_width; NOT_INSERT_EMPTY; EMPTY_UNION;
    oai_linear_algebra_spectral_books_mean_width; GSYM REAL_SUB_LDISTRIB] THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`oai_linear_algebra_spectral_books_support (v INSERT A)`;
    `oai_linear_algebra_spectral_books_support A`]
   OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRAL_SUB) THEN
  MP_TAC(ISPECL
   [`oai_linear_algebra_spectral_books_support (v INSERT (A UNION S))`;
    `oai_linear_algebra_spectral_books_support (A UNION S)`]
   OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRAL_SUB) THEN
  ASM_SIMP_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_INTEGRABLE_SUPPORT;
               FINITE_INSERT; NOT_INSERT_EMPTY; FINITE_UNION; EMPTY_UNION] THEN
  REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SUPPORT_INSERT; FINITE_UNION;
    EMPTY_UNION; OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SUPPORT_LE;
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SUPPORT_MAX; IN_UNION]);;
let RH_REFLECTION_MIRROR_CAPACITY_CONE_DOMINATE = prove
 (`!S (a:real^2).
        rh_reflection_mirror_controls S /\ &0 < a$2
        ==> ?e. &0 < e /\
                !u:real^2. abs(u$1) < e * u$2
                           ==> !x. x IN S ==> u dot x <= u dot a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_reflection_mirror_controls] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  ABBREV_TAC `M = sum S (\z:real^2. abs(z$1 - (a:real^2)$1))` THEN
  SUBGOAL_THEN `!z:real^2. z IN S ==> abs(z$1 - (a:real^2)$1) <= M` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUM_SUBSET_SIMPLE; SUM_SING];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= M` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < M + &1` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `(a:real^2)$2 / (M + &1)` THEN
  ASM_SIMP_TAC[REAL_LT_DIV] THEN
  X_GEN_TAC `u:real^2` THEN DISCH_TAC THEN X_GEN_TAC `x:real^2` THEN
  DISCH_TAC THEN REWRITE_TAC[DOT_2] THEN
  SUBGOAL_THEN `&0 < (a:real^2)$2 / (M + &1) * (u:real^2)$2` ASSUME_TAC THENL
   [MP_TAC(SPEC `(u:real^2)$1` REAL_ABS_POS) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (u:real^2)$2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_LCANCEL_IMP THEN
    EXISTS_TAC `(a:real^2)$2 / (M + &1)` THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_MUL_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `(u:real^2)$1 * ((x:real^2)$1 - (a:real^2)$1) <= abs(u$1) * M`
  ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `abs((u:real^2)$1 * ((x:real^2)$1 - (a:real^2)$1))` THEN
    ASM_SMT_TAC[REAL_ABS_MUL; REAL_LE_LMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs((u:real^2)$1) * M <= (u:real^2)$2 * (a:real^2)$2`
  ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `abs((u:real^2)$1) * (M + &1)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(u:real^2)$2 * (a:real^2)$2 =
                  ((a:real^2)$2 / (M + &1) * (u:real^2)$2) * (M + &1)`
    SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < M + &1` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(u:real^2)$2 * (x:real^2)$2 <= &0` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 <= u * --x ==> u * x <= &0`) THEN
    ASM_SMT_TAC[REAL_LE_MUL];
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;
let RH_REFLECTION_MIRROR_CAPACITY_CONE_LEMMA = prove
 (`!(a:real^2) u d e s.
        &0 < d /\ abs s = &1 /\
        u dot a < u dot (a + d % vector[s; e]) /\
        u dot (a + d % vector[&2 * s; &0]) < u dot (a + d % vector[s; e])
        ==> abs((u:real^2)$1) < e * u$2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[DOT_RADD; DOT_RMUL; REAL_ARITH `x < x + y <=> &0 < y`;
    REAL_LT_LADD] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&0 < (u:real^2) dot vector[s; e] /\
                (u:real^2) dot vector[&2 * s; &0] < u dot vector[s; e]`
  MP_TAC THENL
   [CONJ_TAC THEN ASM_SIMP_TAC[REAL_LT_LCANCEL_IMP; REAL_MUL_RZERO];
    ALL_TAC] THEN
  REWRITE_TAC[DOT_2; VECTOR_2] THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o MATCH_MP (REAL_ARITH
    `abs s = &1 ==> s = &1 \/ s = -- &1`)) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let RH_REFLECTION_MIRROR_CAPACITY_CONE_INCREMENT = prove
 (`!(S:real^2->bool) (a:real^2).
        rh_reflection_mirror_controls S /\ &0 < a$2
        ==> ?e. &0 < e /\
                !d s. &0 < d /\ abs s = &1
                      ==> tr_tensor_flat_width
                            {a + d % vector[s; e], a,
                             a + d % vector[&2 * s; &0]} -
                          tr_tensor_flat_width
                            {a, a + d % vector[&2 * s; &0]} =
                          tr_tensor_flat_width
                            ((a + d % vector[s; e]) INSERT
                             ({a, a + d % vector[&2 * s; &0]} UNION S)) -
                          tr_tensor_flat_width
                            ({a, a + d % vector[&2 * s; &0]} UNION S)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_REFLECTION_MIRROR_CAPACITY_CONE_DOMINATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `e:real` THEN ASM_SMT_TAC[RH_REFLECTION_MIRROR_CAPACITY_CONE_INC_LEMMA;
    FINITE_INSERT; FINITE_EMPTY; NOT_INSERT_EMPTY; rh_reflection_mirror_controls;
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SUPPORT_INSERT;
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SUPPORT_SING;
      RH_REFLECTION_MIRROR_CAPACITY_CONE_LEMMA]);;
