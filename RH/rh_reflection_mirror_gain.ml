(* ========================================================================= *)
(* The gain from the mixed increment (the mirror gain of the ERH paper).     *)
(* The angular integral of P$2 - P$1 over the truncated cone                 *)
(* 0 < P$1 < P$2 <= tc * P$1 is at most the mixed increment                  *)
(* (RH_REFLECTION_MIRROR_TRUNCATED_LE_MIXED), and the full cone integral     *)
(* exceeds the truncated one by at most 4 / tc                               *)
(* (RH_REFLECTION_MIRROR_FULL_LE_TRUNCATED; a vertical strip bound instead   *)
(* of the exact evaluation).                                                 *)
(*                                                                           *)
(* Encoding (RH/rh_angular_defs.ml, RH/rh_reflection_mirror_cross.ml): the   *)
(* integrals over the cone and the truncated cone are rh_angular_integral    *)
(* of P$2 - P$1 times the indicator (as in                                   *)
(* RH/rh_reflection_mirror_spec.ml); the cutoff is tc; the mixed increment   *)
(* is rh_reflection_mirror_mixed tc K0 K1. The lemmas                        *)
(* RH_REFLECTION_MIRROR_GAIN_... are internal to the proofs.                 *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_angular_defs.ml";;
needs "RH/rh_angular_width.ml";;
needs "RH/rh_reflection_mirror_cross.ml";;
needs "Tensor/tr_tensor_flat_geometry.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_REFLECTION_MIRROR_GAIN_SUPPORT_CONTINUOUS = prove
 (`!s:real^2->bool.
        FINITE s
        ==> continuous_map (euclidean,euclideanreal)
              (tr_tensor_flat_cap_support s)`,
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[TR_TENSOR_FLAT_GEOMETRY_SUPPORT_EMPTY; CONTINUOUS_MAP_REAL_CONST] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `continuous_map (euclidean,euclideanreal) (\g:real^2. x dot g)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[DOT_2; CONTINUOUS_MAP_REAL_ADD; CONTINUOUS_MAP_REAL_LMUL;
      CONTINUOUS_MAP_EUCLIDEAN_COMPONENT; CONTINUOUS_MAP_ID];
    ALL_TAC] THEN
  ASM_CASES_TAC `s:real^2->bool = {}` THENL
   [ASM_SMT_TAC[FUN_EQ_THM; TR_TENSOR_FLAT_CAP_SUPPORT_ONE];
    SUBGOAL_THEN
     `tr_tensor_flat_cap_support (x INSERT s) =
      \g:real^2. max (x dot g) (tr_tensor_flat_cap_support s g)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[FUN_EQ_THM; TR_TENSOR_FLAT_CAP_INS];
      ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_MAX THEN ASM_REWRITE_TAC[ETA_AX]]);;

let RH_REFLECTION_MIRROR_GAIN_WIDTH = prove
 (`!s:real^2->bool.
        FINITE s /\ ~(s = {})
        ==> rh_angular_integrable
              (\P. tr_tensor_flat_cap_support s (rh_reflection_mirror_refl_y P)) /\
            tr_tensor_flat_width s =
            rh_angular_integral
              (\P. tr_tensor_flat_cap_support s (rh_reflection_mirror_refl_y P))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `rh_reflection_mirror_refl_y` RH_MEASURE_PRESERVING_ANGULAR) THEN
  REWRITE_TAC[RH_REFLECTION_MIRROR_REFL_Y] THEN
  ASM_SMT_TAC[RH_CONTINUOUS_INTEGRABLE_ANGULAR;
    RH_REFLECTION_MIRROR_GAIN_SUPPORT_CONTINUOUS; RH_WIDTH_EQ_ANGULAR; FUN_EQ_THM;
    tr_tensor_flat_cap_support]);;

let RH_REFLECTION_MIRROR_GAIN_SUB4 = prove
 (`!f1 f2 f3 f4:real^2->real.
        rh_angular_integrable f1 /\ rh_angular_integrable f2 /\
        rh_angular_integrable f3 /\ rh_angular_integrable f4
        ==> rh_angular_integrable (\x. (f1 x - f2 x) - (f3 x - f4 x)) /\
            rh_angular_integral (\x. (f1 x - f2 x) - (f3 x - f4 x)) =
            (rh_angular_integral f1 - rh_angular_integral f2) -
            (rh_angular_integral f3 - rh_angular_integral f4)`,
  ASM_SIMP_TAC[RH_ANGULAR_INTEGRAL_SUB]);;

let RH_REFLECTION_MIRROR_GAIN_MONO = prove
 (`!h g:real^2->real.
        rh_angular_integrable g /\ (!x. &0 <= h x) /\ (!x. h x <= g x)
        ==> rh_angular_integral h <= rh_angular_integral g`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `rh_angular_integrable (h:real^2->real)` THENL
   [MATCH_MP_TAC RH_ANGULAR_INTEGRAL_MONO_AE THEN ASM_SIMP_TAC[];
    GEN_REWRITE_TAC LAND_CONV [rh_angular_integral] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(BETA_RULE(ISPECL [`\x:real^2. &0`; `g:real^2->real`]
      RH_ANGULAR_INTEGRAL_MONO_AE)) THEN
    REWRITE_TAC[RH_ANGULAR_INTEGRAL_CONST; REAL_MUL_RZERO] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[REAL_LE_TRANS]]);;

let RH_REFLECTION_MIRROR_GAIN_POINTWISE = prove
 (`!tc s r a b.
        &0 <= a /\ (&0 < s /\ r <= tc * s ==> b <= a) /\
        (&0 < s /\ s < r ==> a <= &0) /\ &1 <= tc
        ==> (if (&0 < s /\ s < r) /\ r <= tc * s then r - s else &0) <=
            max ((tc - &1) * s) b - b -
            (max ((tc - &1) * s) (max (r - s) a) - max (r - s) a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  DISJ_CASES_TAC(REAL_ARITH `s <= &0 \/ &0 < s`) THENL
   [SUBGOAL_THEN `(tc - &1) * s <= &0` MP_TAC THENL
     [REWRITE_TAC[REAL_ARITH `x * s <= &0 <=> &0 <= x * --s`] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      COND_CASES_TAC THEN ASM_REAL_ARITH_TAC];
    ASM_SMT_TAC[]]);;

let RH_REFLECTION_MIRROR_GAIN_INTEGRAND = prove
 (`!tc K0 K1 (S:real^2->bool) P.
        rh_reflection_mirror_mirror_data tc K0 K1 S
        ==> (if (&0 < P$1 /\ P$1 < P$2) /\ P$2 <= tc * P$1
             then P$2 - P$1 else &0) <=
            (tr_tensor_flat_cap_support
               (rh_reflection_mirror_axis_site tc INSERT K1)
               (rh_reflection_mirror_refl_y P) -
             tr_tensor_flat_cap_support K1 (rh_reflection_mirror_refl_y P)) -
            (tr_tensor_flat_cap_support
               (rh_reflection_mirror_axis_site tc INSERT
                rh_reflection_mirror_reflected INSERT K0)
               (rh_reflection_mirror_refl_y P) -
             tr_tensor_flat_cap_support (rh_reflection_mirror_reflected INSERT K0)
               (rh_reflection_mirror_refl_y P))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_reflection_mirror_mirror_data] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(K0:real^2->bool = {}) /\ ~(K1:real^2->bool = {})`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_TENSOR_FLAT_CAP_INS; FINITE_INSERT; NOT_INSERT_EMPTY] THEN
  ABBREV_TAC `y = rh_reflection_mirror_refl_y P` THEN
  SUBGOAL_THEN
   `rh_reflection_mirror_axis_site tc dot y = (tc - &1) * (P:real^2)$1 /\
    rh_reflection_mirror_reflected dot y = P$2 - P$1 /\
    y$1 = P$1 /\ y$2 = --(P$2)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN
    REWRITE_TAC[rh_reflection_mirror_axis_site; rh_reflection_mirror_reflected;
                rh_reflection_mirror_refl_y; DOT_2; VECTOR_2] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RH_REFLECTION_MIRROR_GAIN_POINTWISE THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_FLAT_CAP_LE_SUPPORT; DOT_LZERO];
    STRIP_TAC THEN
    GEN_REWRITE_TAC LAND_CONV [tr_tensor_flat_cap_support] THEN
    ASM_SIMP_TAC[REAL_SUP_LE_FINITE; FINITE_IMAGE; IMAGE_EQ_EMPTY;
                 FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[DOT_SYM; TR_TENSOR_FLAT_CAP_LE_SUPPORT];
    STRIP_TAC THEN
    ASM_SIMP_TAC[tr_tensor_flat_cap_support; REAL_SUP_LE_FINITE; FINITE_IMAGE;
      IMAGE_EQ_EMPTY; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[DOT_SYM]]);;

let RH_REFLECTION_MIRROR_TRUNCATED_LE_MIXED = prove
 (`!tc K0 K1 (S:real^2->bool).
        rh_reflection_mirror_mirror_data tc K0 K1 S
        ==> rh_angular_integral
              (\P:real^2. if (&0 < P$1 /\ P$1 < P$2) /\ P$2 <= tc * P$1
                          then P$2 - P$1 else &0) <=
            rh_reflection_mirror_mixed tc K0 K1`,
  ASM_SMT_TAC[rh_reflection_mirror_mirror_data; rh_reflection_mirror_mixed;
    RH_REFLECTION_MIRROR_GAIN_WIDTH; FINITE_INSERT; RH_REFLECTION_MIRROR_GAIN_SUB4;
      RH_REFLECTION_MIRROR_GAIN_MONO;
    RH_REFLECTION_MIRROR_GAIN_INTEGRAND]);;

let RH_REFLECTION_MIRROR_GAIN_OPEN_INTEGRABLE = prove
 (`!(s:real^2->bool) g.
        open s /\ continuous_map (euclidean,euclideanreal) g
        ==> rh_angular_integrable (\x. if x IN s then g x else &0)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RH_CONTINUOUS_INTEGRABLE_ANGULAR) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RH_ANGULAR_INDICATOR_INTEGRABLE) THEN
  REWRITE_TAC[rh_angular_integrable] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`\t. if vector[cos t; sin t] IN (s:real^2->bool) then &1 else &0`;
                 `\t. (g:real^2->real) (vector[cos t; sin t])`;
                 `real_interval[&0,&2 * pi]`]
    ABSOLUTELY_REAL_INTEGRABLE_BOUNDED_MEASURABLE_PRODUCT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[ABSOLUTELY_REAL_INTEGRABLE_REAL_MEASURABLE];
      REWRITE_TAC[real_bounded; FORALL_IN_IMAGE] THEN ASM_SMT_TAC[]];
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_SMT_TAC[]]);;

let RH_REFLECTION_MIRROR_FULL_LE_TRUNCATED = prove
 (`!tc. &0 < tc
        ==> rh_angular_integral
              (\P:real^2. if &0 < P$1 /\ P$1 < P$2 then P$2 - P$1 else &0) -
            &4 / tc <=
            rh_angular_integral
              (\P:real^2. if (&0 < P$1 /\ P$1 < P$2) /\ P$2 <= tc * P$1
                          then P$2 - P$1 else &0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `continuous_map (euclidean,euclideanreal) (\P:real^2. P$2 - P$1)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_REAL_SUB THEN
   ASM_SMT_TAC[CONTINUOUS_MAP_EUCLIDEAN_COMPONENT; CONTINUOUS_MAP_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_angular_integrable
      (\P:real^2. if &0 < P$1 /\ P$1 < P$2 then P$2 - P$1 else &0)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`{P:real^2 | &0 < P$1 /\ P$1 < P$2}`; `\P:real^2. P$2 - P$1`]
      RH_REFLECTION_MIRROR_GAIN_OPEN_INTEGRABLE) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    SUBGOAL_THEN
     `{P:real^2 | &0 < P$1 /\ P$1 < P$2} =
      {x | x$1 > &0} INTER {x | vector[&1; -- &1] dot x < &0}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER; DOT_2; VECTOR_2] THEN
      REAL_ARITH_TAC;
      SIMP_TAC[OPEN_INTER; OPEN_HALFSPACE_COMPONENT_GT; OPEN_HALFSPACE_LT]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_angular_integrable
      (\P:real^2. if &0 < P$1 /\ P$1 < P$2 /\ tc * P$1 < P$2
                  then P$2 - P$1 else &0)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`{P:real^2 | &0 < P$1 /\ P$1 < P$2 /\ tc * P$1 < P$2}`;
                   `\P:real^2. P$2 - P$1`]
      RH_REFLECTION_MIRROR_GAIN_OPEN_INTEGRABLE) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    SUBGOAL_THEN
     `{P:real^2 | &0 < P$1 /\ P$1 < P$2 /\ tc * P$1 < P$2} =
      {x | x$1 > &0} INTER {x | vector[&1; -- &1] dot x < &0} INTER
      {x | vector[tc; -- &1] dot x < &0}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER; DOT_2; VECTOR_2] THEN
      REAL_ARITH_TAC;
      SIMP_TAC[OPEN_INTER; OPEN_HALFSPACE_COMPONENT_GT; OPEN_HALFSPACE_LT]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_angular_integrable
      (\P:real^2. if abs(vector[&1; &0] dot P) <= &1 / tc then &1 else &0)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\P:real^2. &1`;
       `\P:real^2. if P IN {P:real^2 | P$1 > &1 / tc} UNION {P | P$1 < --(&1 / tc)}
                   then &1 else &0`] RH_ANGULAR_INTEGRAL_SUB) THEN
    ASM_SIMP_TAC[RH_ANGULAR_INTEGRAL_CONST;
      RH_REFLECTION_MIRROR_GAIN_OPEN_INTEGRABLE; OPEN_UNION;
      OPEN_HALFSPACE_COMPONENT_GT; OPEN_HALFSPACE_COMPONENT_LT;
      CONTINUOUS_MAP_REAL_CONST] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN ASM_SMT_TAC[DOT_2; VECTOR_2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\P:real^2. if (&0 < P$1 /\ P$1 < P$2) /\ P$2 <= tc * P$1
                then P$2 - P$1 else &0) =
    (\P. (if &0 < P$1 /\ P$1 < P$2 then P$2 - P$1 else &0) -
         (if &0 < P$1 /\ P$1 < P$2 /\ tc * P$1 < P$2 then P$2 - P$1 else &0))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`\P:real^2. if &0 < P$1 /\ P$1 < P$2 then P$2 - P$1 else &0`;
    `\P:real^2. if &0 < P$1 /\ P$1 < P$2 /\ tc * P$1 < P$2
                then P$2 - P$1 else &0`] RH_ANGULAR_INTEGRAL_SUB)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC(REAL_ARITH `w <= c ==> f - c <= f - w`) THEN
  TRANS_TAC REAL_LE_TRANS
   `rh_angular_integral
      (\P:real^2. if abs(vector[&1; &0] dot P) <= &1 / tc then &1 else &0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_ANGULAR_INTEGRAL_MONO_AE THEN ASM_SMT_TAC[DOT_2; VECTOR_2;
     COMPONENT_LE_NORM; REAL_LE_RDIV_EQ];
    MP_TAC(ISPECL [`vector[&1; &0]:real^2`; `&1 / tc`] RH_ANGULAR_REAL_STRIP_LE) THEN
    ASM_SMT_TAC[REAL_LE_DIV; vector_norm; DOT_2; VECTOR_2;
      SQRT_1]]);;
