(* ========================================================================= *)
(* The calculus part of the controlled vectors geometry (the capacity lemma  *)
(* of the ERH paper). If at every point of the open upper half plane the     *)
(* squared distance from a point to an isometric plane has a symmetric pair  *)
(* of tilted horizontal steps without average drop                           *)
(* (rh_reflection_mirror_capacity_up_steps), then the point is at distance   *)
(* at least 1 from the image of tip                                          *)
(* (RH_REFLECTION_MIRROR_CAPACITY_VERTICAL), by CAT(0) comparison along      *)
(* vertical segments and a.e. differentiability (Rademacher).                *)
(*                                                                           *)
(*   rh_reflection_mirror_capacity_up_steps g a   g has at a a symmetric     *)
(*                    pair of tilted horizontal steps without average drop   *)
(*                                                                           *)
(* Encoding (Tensor/tr_schanuel_cat_basic.ml): the CAT(0) space is a metric  *)
(* m:A metric with tr_schanuel_cat_space m; that f is an isometry is         *)
(* written out (f maps into mspace m, preserving distances); the point is    *)
(* pt IN mspace m (o is a HOL constant). The vectors with entries 1, e and   *)
(* -1, e are vector[&1; e] and vector[-- &1; e]. The lemmas                  *)
(* RH_REFLECTION_MIRROR_CAPACITY_VERTICAL_DIR, _VERTICAL_UP,                 *)
(* _VERTICAL_SQ_SHIFT, _VERTICAL_SHIFT and _VERTICAL_COMPONENT_LEMMA are     *)
(* internal to the proof.                                                    *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Multivariate/measure.ml";;
needs "RH/rh_reflection_mirror_pages.ml";;
needs "Tensor/tr_schanuel_cat_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_reflection_mirror_capacity_up_steps = new_definition
 `rh_reflection_mirror_capacity_up_steps (g:real^2->real) (a:real^2) <=>
    ?e. &0 < e /\
        !d. &0 < d
            ==> g a + g a <=
                g (a + d % vector[&1; e]) + g (a + d % vector[-- &1; e])`;;

let RH_REFLECTION_MIRROR_CAPACITY_VERTICAL_DIR = prove
 (`!(fu:real^2->real) L a w e.
        ((lift o fu) has_derivative L) (at a) /\ &0 < e
        ==> ?r. &0 < r /\
                !t. &0 < t /\ t < r
                    ==> abs(fu(a + t % w) - fu a - t * drop(L w)) <= e * t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HAS_DERIVATIVE_AT_ALT] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < norm(w:real^2) + &1` ASSUME_TAC THENL
   [MP_TAC(ISPEC `w:real^2` NORM_POS_LE) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / (norm(w:real^2) + &1)`) THEN
  ASM_SIMP_TAC[REAL_LT_DIV] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `d / (norm(w:real^2) + &1)` THEN ASM_SIMP_TAC[REAL_LT_DIV] THEN
  X_GEN_TAC `t:real` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a + t % w:real^2`) THEN
  ASM_SIMP_TAC[VECTOR_ARITH `(a + t % w) - a:real^2 = t % w`; NORM_MUL;
    REAL_ARITH `&0 < t ==> abs t = t`] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[REAL_LT_RDIV_EQ];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP LINEAR_CMUL th]) THEN
  SUBGOAL_THEN
   `(lift o fu) (a + t % w) - (lift o fu) a - t % (L:real^2->real^1) w =
    lift((fu:real^2->real)(a + t % w) - fu a - t * drop(L w))`
  SUBST1_TAC THENL
   [REWRITE_TAC[o_THM; LIFT_SUB; LIFT_CMUL; LIFT_DROP]; ALL_TAC] THEN
  REWRITE_TAC[NORM_LIFT] THEN
  MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z`) THEN
  REWRITE_TAC[REAL_ARITH `e / n * t * w = (e * t) * (w / n)`] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
  ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_LDIV_EQ]);;

let RH_REFLECTION_MIRROR_CAPACITY_VERTICAL_UP = prove
 (`!(fu:real^2->real) L a.
        (!z. &0 <= fu z) /\
        rh_reflection_mirror_capacity_up_steps (\z. fu z pow 2) a /\
        ((lift o fu) has_derivative L) (at a)
        ==> &0 <= fu a * drop(L rh_reflection_mirror_tip)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_reflection_mirror_capacity_up_steps] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "up"))) THEN
  ABBREV_TAC `p = (fu:real^2->real) a` THEN
  ABBREV_TAC `l = drop((L:real^2->real^1) rh_reflection_mirror_tip)` THEN
  ABBREV_TAC `l1 = drop((L:real^2->real^1) (vector[&1; e]))` THEN
  ABBREV_TAC `l2 = drop((L:real^2->real^1) (vector[-- &1; e]))` THEN
  SUBGOAL_THEN `l1 + l2 = &2 * e * l` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["l1"; "l2"; "l"] THEN
    REWRITE_TAC[GSYM DROP_ADD; GSYM DROP_CMUL] THEN AP_TERM_TAC THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [has_derivative]) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM(MATCH_MP LINEAR_ADD th);
                                     GSYM(MATCH_MP LINEAR_CMUL th)]) THEN
    AP_TERM_TAC THEN
    REWRITE_TAC[rh_reflection_mirror_tip; CART_EQ; DIMINDEX_2; FORALL_2;
                VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; VECTOR_2] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `p = &0` THENL
   [ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_LE_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < p` ASSUME_TAC THENL
   [ASM_MESON_TAC[REAL_LT_LE]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_MUL_EQ; GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  ABBREV_TAC `h = --(e * l) / &2` THEN
  SUBGOAL_THEN `&0 < h` ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN
    MATCH_MP_TAC(REAL_ARITH `&0 < --x ==> &0 < --x / &2`) THEN
    REWRITE_TAC[REAL_ARITH `--(e * l) = e * --l`] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`fu:real^2->real`; `L:real^2->real^1`; `a:real^2`;
                 `vector[&1; e]:real^2`; `h:real`]
                RH_REFLECTION_MIRROR_CAPACITY_VERTICAL_DIR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r1:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "d1"))) THEN
  MP_TAC(ISPECL [`fu:real^2->real`; `L:real^2->real^1`; `a:real^2`;
                 `vector[-- &1; e]:real^2`; `h:real`]
                RH_REFLECTION_MIRROR_CAPACITY_VERTICAL_DIR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r2:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "d2"))) THEN
  ABBREV_TAC `c = (l1 + h) pow 2 + (l2 + h) pow 2` THEN
  ABBREV_TAC `d = min (r1 / &2) (min (r2 / &2) ((p * --(e * l)) / (c + &1)))` THEN
  SUBGOAL_THEN `&0 < p * --(e * l)` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < d /\ d < r1 /\ d < r2 /\ d * (c + &1) <= p * --(e * l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_DIV; REAL_LE_RMUL; REAL_DIV_RMUL; REAL_LE_POW_2];
    ALL_TAC] THEN
  REMOVE_THEN "up" (MP_TAC o SPEC `d:real`) THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `(fu:real^2->real) (a + d % vector[&1; e]) pow 2 <= (p + d * (l1 + h)) pow 2 /\
    (fu:real^2->real) (a + d % vector[-- &1; e]) pow 2 <= (p + d * (l2 + h)) pow 2`
  MP_TAC THENL
   [ASM_SMT_TAC[REAL_POW_LE2];
    ALL_TAC] THEN
  SUBGOAL_THEN `d * d * c <= d * (p * --(e * l))` MP_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < d * (p * --(e * l))` MP_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `p * d * (l1 + l2) = p * d * (&2 * e * l)` MP_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  EXPAND_TAC "c" THEN EXPAND_TAC "h" THEN CONV_TAC REAL_ARITH);;

let RH_REFLECTION_MIRROR_CAPACITY_VERTICAL_SQ_SHIFT = prove
 (`!(m:A metric) (f:real^2->A) pt a t.
        tr_schanuel_cat_space m /\
        (!x. f x IN mspace m) /\ (!x y. mdist m (f x,f y) = dist(x,y)) /\
        pt IN mspace m /\ &0 <= t /\ t <= &1
        ==> mdist m (pt,f(a + t % rh_reflection_mirror_tip)) pow 2 <=
            (&1 - t) * mdist m (pt,f a) pow 2 +
            t * mdist m (pt,f(a + rh_reflection_mirror_tip)) pow 2 -
            (&1 - t) * t`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(f:real^2->A)(a + t % rh_reflection_mirror_tip) =
    tr_schanuel_cat_chord m (f a) (f(a + rh_reflection_mirror_tip)) t`
  SUBST1_TAC THENL
   [MATCH_MP_TAC TR_SCHANUEL_CAT_EQ_CHORD THEN
    ASM_REWRITE_TAC[NORM_ARITH `dist(a + b:real^2,a) = norm b`;
      NORM_ARITH `dist(a:real^2,a + b) = norm b`;
      NORM_ARITH `dist(a + b:real^2,a + c) = norm(b - c)`;
      VECTOR_ARITH `t % x - x:real^2 = (t - &1) % x`; NORM_MUL;
      RH_REFLECTION_MIRROR_NORM_TIP; REAL_MUL_RID] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A metric`; `(f:real^2->A) a`;
                 `(f:real^2->A)(a + rh_reflection_mirror_tip)`; `t:real`; `pt:A`]
                TR_SCHANUEL_CAT_CN) THEN
  ASM_REWRITE_TAC[NORM_ARITH `dist(a:real^2,a + b) = norm b`;
    RH_REFLECTION_MIRROR_NORM_TIP; REAL_POW_ONE; REAL_MUL_RID]);;

let RH_REFLECTION_MIRROR_CAPACITY_VERTICAL_SHIFT = prove
 (`!(m:A metric) (f:real^2->A) pt a L.
        tr_schanuel_cat_space m /\
        (!x. f x IN mspace m) /\ (!x y. mdist m (f x,f y) = dist(x,y)) /\
        pt IN mspace m /\
        rh_reflection_mirror_capacity_up_steps (\z. mdist m (pt,f z) pow 2) a /\
        ((lift o (\z. mdist m (pt,f z))) has_derivative L) (at a)
        ==> &1 <= mdist m (pt,f(a + rh_reflection_mirror_tip))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\z. mdist m (pt:A,(f:real^2->A) z)`; `L:real^2->real^1`;
                 `a:real^2`] RH_REFLECTION_MIRROR_CAPACITY_VERTICAL_UP) THEN
  ASM_SIMP_TAC[MDIST_POS_LE] THEN DISCH_TAC THEN
  ABBREV_TAC `p = mdist m (pt:A,(f:real^2->A) a)` THEN
  ABBREV_TAC `l = drop((L:real^2->real^1) rh_reflection_mirror_tip)` THEN
  ABBREV_TAC `G = mdist m (pt:A,(f:real^2->A)(a + rh_reflection_mirror_tip))` THEN
  SUBGOAL_THEN `&0 <= p /\ &0 <= G` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["p"; "G"] THEN ASM_SIMP_TAC[MDIST_POS_LE]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_POW_LE2_REV THEN
  EXISTS_TAC `2` THEN ASM_REWRITE_TAC[ARITH_EQ; REAL_POW_ONE; GSYM REAL_NOT_LT] THEN
  DISCH_TAC THEN
  ABBREV_TAC `k = &1 - G pow 2` THEN
  ABBREV_TAC `h = k / (&6 * (p + &1))` THEN
  SUBGOAL_THEN `&0 < h /\ &2 * p * h <= k / &3` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_ARITH `&2 * p * k / q = (&2 * p * k) / q`] THEN
      ASM_SMT_TAC[REAL_LE_LDIV_EQ]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\z. mdist m (pt:A,(f:real^2->A) z)`; `L:real^2->real^1`;
                 `a:real^2`; `rh_reflection_mirror_tip`; `h:real`]
                RH_REFLECTION_MIRROR_CAPACITY_VERTICAL_DIR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dir"))) THEN
  ABBREV_TAC `t = min (r / &2) (min (k / &3) (&1))` THEN
  SUBGOAL_THEN `&0 < t /\ t < r /\ t <= k / &3 /\ t <= &1` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REMOVE_THEN "dir" (MP_TAC o SPEC `t:real`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL RH_REFLECTION_MIRROR_CAPACITY_VERTICAL_SQ_SHIFT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `q = mdist m (pt:A,(f:real^2->A)(a + t % rh_reflection_mirror_tip))` THEN
  SUBGOAL_THEN `p pow 2 - &2 * p * t * h <= q pow 2` ASSUME_TAC THENL
   [ASM_CASES_TAC `p - t * h <= &0` THENL
     [TRANS_TAC REAL_LE_TRANS `&0` THEN
      REWRITE_TAC[REAL_LE_POW_2] THEN
      MATCH_MP_TAC(REAL_ARITH
        `&0 <= p * (&2 * t * h - p) ==> p pow 2 - &2 * p * t * h <= &0`) THEN
      ASM_SMT_TAC[REAL_LE_MUL];
      SUBGOAL_THEN `&0 <= l` ASSUME_TAC THENL
       [ASM_SMT_TAC[REAL_LE_MUL_EQ];
        ALL_TAC] THEN
      TRANS_TAC REAL_LE_TRANS `(p - t * h) pow 2` THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[REAL_LE_POW_2];
        ASM_SMT_TAC[REAL_POW_LE2; REAL_LE_MUL]]];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `t * (p pow 2 - &2 * p * h - G pow 2 + &1 - t) <= t * &0` MP_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_LMUL_EQ; REAL_LE_POW_2]);;

let RH_REFLECTION_MIRROR_CAPACITY_VERTICAL_COMPONENT_LEMMA = prove
 (`!c y:real^2. abs(c$1 - y$1) <= dist(c,y) /\ abs(c$2 - y$2) <= dist(c,y)`,
  ASM_SMT_TAC[dist; VECTOR_SUB_COMPONENT; COMPONENT_LE_NORM]);;

let RH_REFLECTION_MIRROR_CAPACITY_VERTICAL = prove
 (`!(m:A metric) (f:real^2->A) (pt:A).
        tr_schanuel_cat_space m /\
        (!x. f x IN mspace m) /\ (!x y. mdist m (f x,f y) = dist(x,y)) /\
        pt IN mspace m /\
        (!a. &0 < a$2
             ==> rh_reflection_mirror_capacity_up_steps
                   (\z. mdist m (pt,f z) pow 2) a)
        ==> &1 <= mdist m (pt,f rh_reflection_mirror_tip)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x y:real^2. abs(mdist m (pt:A,f x) - mdist m (pt,f y)) <= dist(x,y)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[MDIST_REVERSE_TRIANGLE; MDIST_SYM];
    ALL_TAC] THEN
  MP_TAC(ISPEC `lift o (\z:real^2. mdist m (pt:A,(f:real^2->A) z))`
               RADEMACHER_UNIV) THEN
  ANTS_TAC THENL
   [EXISTS_TAC `&1` THEN
    ASM_REWRITE_TAC[o_DEF; REAL_MUL_LID; GSYM dist; DIST_LIFT];
    DISCH_TAC] THEN
  REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  ABBREV_TAC `k = &1 - mdist m (pt:A,(f:real^2->A) rh_reflection_mirror_tip)` THEN
  SUBGOAL_THEN
   `?a:real^2. a IN ball(vector[&0; k / &2],k / &2) /\
               (lift o (\z. mdist m (pt:A,(f:real^2->A) z))) differentiable at a`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(SET_RULE
     `~((s:real^2->bool) SUBSET {x | ~P x}) ==> ?a. a IN s /\ P a`) THEN
    ASM_SMT_TAC[OPEN_NOT_NEGLIGIBLE; OPEN_BALL; BALL_EQ_EMPTY; NEGLIGIBLE_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (a:real^2)$2 /\ norm(a:real^2) < k` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(a:real^2) IN ball(vector[&0; k / &2],k / &2)` THEN
    REWRITE_TAC[IN_BALL] THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RH_REFLECTION_MIRROR_CAPACITY_VERTICAL_COMPONENT_LEMMA; VECTOR_2];
      SUBGOAL_THEN `norm(vector[&0; k / &2]:real^2) = k / &2` MP_TAC THENL
       [ASM_SMT_TAC[vector_norm; DOT_2; VECTOR_2; REAL_POW_2; POW_2_SQRT];
        UNDISCH_TAC `dist(vector[&0; k / &2]:real^2,a) < k / &2` THEN
        NORM_ARITH_TAC]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `L:real^2->real^1` o
    GEN_REWRITE_RULE I [differentiable]) THEN
  MP_TAC(SPEC_ALL RH_REFLECTION_MIRROR_CAPACITY_VERTICAL_SHIFT) THEN
  ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`a + rh_reflection_mirror_tip:real^2`;
                                `rh_reflection_mirror_tip`]) THEN
  REWRITE_TAC[NORM_ARITH `dist(a + b:real^2,b) = norm a`] THEN
  ASM_SMT_TAC[]);;
