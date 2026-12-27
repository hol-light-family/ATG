(* ========================================================================= *)
(* The metric part of the unfolding argument of the ERH paper (after the     *)
(* unfolding lemma). The vertical reflection of the plane, the vertical      *)
(* strip over an interval of the horizontal axis, and the strip chart: two   *)
(* isometric planes in a CAT(0) space sharing two points of the axis on both *)
(* sides of 0, with distance 2 between the two copies of the tip             *)
(* rh_reflection_mirror_tip, glue (the second one reflected) to an isometric *)
(* chart of the strip.                                                       *)
(*                                                                           *)
(*   rh_reflection_mirror_refl_y x        the vertical reflection of x       *)
(*   rh_reflection_mirror_vertical a b    the vertical strip over [a,b]      *)
(*                                                                           *)
(* Encoding (Tensor/tr_schanuel_cat_basic.ml).                               *)
(* - The vertical reflection is the function                                 *)
(*   rh_reflection_mirror_refl_y x = vector[x$1; --(x$2)];                   *)
(*   RH_REFLECTION_MIRROR_REFL_Y states that it is an orthogonal             *)
(*   transformation, preserves norms and distances and is an involution.     *)
(* - rh_reflection_mirror_vertical a b is the set of the x:real^2 with       *)
(*   a <= x$1 <= b; it is convex (RH_REFLECTION_MIRROR_CONVEX_VERTICAL).     *)
(* - RH_REFLECTION_MIRROR_STRIP_CHART: the CAT(0) space is a metric          *)
(*   m:A metric with tr_schanuel_cat_space m; that f is an isometry of the   *)
(*   plane into it is written out: f maps into mspace m and                  *)
(*   mdist m (f x,f y) = dist(x,y) for all x, y. The chart is a function     *)
(*   real^2 to A with values in mspace m.                                    *)
(* - The lemmas RH_REFLECTION_MIRROR_STRIP_MAP_LINE and                      *)
(*   RH_REFLECTION_MIRROR_STRIP_PROPAGATE are internal to the proof of       *)
(*   RH_REFLECTION_MIRROR_STRIP_CHART.                                       *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 15 of the 16 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_reflection_mirror_pages.ml";;
needs "Tensor/tr_schanuel_cat_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Vertical reflection.                                                      *)
(* ------------------------------------------------------------------------- *)

let rh_reflection_mirror_refl_y = new_definition
 `rh_reflection_mirror_refl_y (x:real^2) = vector[x$1; --(x$2)]:real^2`;;

let RH_REFLECTION_MIRROR_REFL_Y_ZERO = prove
 (`!x:real^2. (rh_reflection_mirror_refl_y x)$1 = x$1`,
  REWRITE_TAC[rh_reflection_mirror_refl_y; VECTOR_2]);;

let RH_REFLECTION_MIRROR_REFL_Y_ONE = prove
 (`!x:real^2. (rh_reflection_mirror_refl_y x)$2 = --(x$2)`,
  REWRITE_TAC[rh_reflection_mirror_refl_y; VECTOR_2]);;

let RH_REFLECTION_MIRROR_REFL_Y_REFL_Y = prove
 (`!x:real^2.
        rh_reflection_mirror_refl_y (rh_reflection_mirror_refl_y x) = x`,
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; RH_REFLECTION_MIRROR_REFL_Y_ZERO;
              RH_REFLECTION_MIRROR_REFL_Y_ONE; REAL_NEG_NEG]);;

let RH_REFLECTION_MIRROR_REFL_Y = prove
 (`orthogonal_transformation rh_reflection_mirror_refl_y /\
   (!x:real^2. norm(rh_reflection_mirror_refl_y x) = norm x) /\
   (!x y:real^2. dist(rh_reflection_mirror_refl_y x,
                      rh_reflection_mirror_refl_y y) = dist(x,y)) /\
   (!x:real^2.
        rh_reflection_mirror_refl_y (rh_reflection_mirror_refl_y x) = x)`,
  SUBGOAL_THEN `!x:real^2. norm(rh_reflection_mirror_refl_y x) = norm x`
  ASSUME_TAC THENL
   [REWRITE_TAC[vector_norm; DOT_2; RH_REFLECTION_MIRROR_REFL_Y_ZERO;
                RH_REFLECTION_MIRROR_REFL_Y_ONE; REAL_MUL_LNEG; REAL_MUL_RNEG;
                REAL_NEG_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN `linear rh_reflection_mirror_refl_y` ASSUME_TAC THENL
   [REWRITE_TAC[linear; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_ADD_COMPONENT;
                VECTOR_MUL_COMPONENT; RH_REFLECTION_MIRROR_REFL_Y_ZERO;
                RH_REFLECTION_MIRROR_REFL_Y_ONE] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SMT_TAC[ORTHOGONAL_TRANSFORMATION; RH_REFLECTION_MIRROR_REFL_Y_REFL_Y; dist;
    LINEAR_SUB]);;

let RH_REFLECTION_MIRROR_REFL_Y_EQ = prove
 (`!x:real^2. x$2 = &0 ==> rh_reflection_mirror_refl_y x = x`,
  SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; RH_REFLECTION_MIRROR_REFL_Y_ZERO;
           RH_REFLECTION_MIRROR_REFL_Y_ONE; REAL_NEG_0]);;

(* ------------------------------------------------------------------------- *)
(* The vertical strip.                                                       *)
(* ------------------------------------------------------------------------- *)

let rh_reflection_mirror_vertical = new_definition
 `rh_reflection_mirror_vertical (a:real) (b:real) =
    {x:real^2 | a <= x$1 /\ x$1 <= b}`;;

let RH_REFLECTION_MIRROR_CONVEX_VERTICAL = prove
 (`!a b. convex (rh_reflection_mirror_vertical a b)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `rh_reflection_mirror_vertical a b =
                {x:real^2 | basis 1 dot x >= a} INTER {x | basis 1 dot x <= b}`
  SUBST1_TAC THENL
   [SIMP_TAC[rh_reflection_mirror_vertical; EXTENSION; IN_INTER;
             IN_ELIM_THM; DOT_BASIS; DIMINDEX_2; ARITH] THEN
    REAL_ARITH_TAC;
    ASM_SIMP_TAC[CONVEX_INTER; CONVEX_HALFSPACE_GE; CONVEX_HALFSPACE_LE]]);;

(* ------------------------------------------------------------------------- *)
(* The strip chart.                                                          *)
(* ------------------------------------------------------------------------- *)

let RH_REFLECTION_MIRROR_STRIP_DIST_LEMMA = prove
 (`!p q:real^2 t.
        dist((&1 - t) % p + t % q,p) = abs t * dist(p,q) /\
        dist((&1 - t) % p + t % q,q) = abs(&1 - t) * dist(p,q)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[dist] THEN CONJ_TAC THENL
   [REWRITE_TAC[VECTOR_ARITH `((&1 - t) % p + t % q) - p:real^2 = t % (q - p)`];
    REWRITE_TAC[VECTOR_ARITH
      `((&1 - t) % p + t % q) - q:real^2 = (&1 - t) % (p - q)`]] THEN
  REWRITE_TAC[NORM_MUL] THEN MESON_TAC[NORM_SUB]);;

let RH_REFLECTION_MIRROR_STRIP_MAP_LINE = prove
 (`!(m:A metric) (f:real^2->A) p q t.
        tr_schanuel_cat_space m /\
        (!x. f x IN mspace m) /\ (!x y. mdist m (f x,f y) = dist(x,y)) /\
        &0 <= t /\ t <= &1
        ==> f((&1 - t) % p + t % q) = tr_schanuel_cat_chord m (f p) (f q) t`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_SCHANUEL_CAT_EQ_CHORD THEN
  ASM_SIMP_TAC[RH_REFLECTION_MIRROR_STRIP_DIST_LEMMA; REAL_ARITH `&0 <= t ==> abs t = t`;
    REAL_ARITH `t <= &1 ==> abs(&1 - t) = &1 - t`; REAL_LE_REFL] THEN
  REAL_ARITH_TAC);;

let RH_REFLECTION_MIRROR_STRIP_EUCLID_LEMMA = prove
 (`!v x y:real^2 t.
        dist(v,(&1 - t) % y + t % x) pow 2 =
        (&1 - t) * dist(v,y) pow 2 + t * dist(v,x) pow 2 -
        (&1 - t) * t * dist(y,x) pow 2`,
  REWRITE_TAC[dist; NORM_POW_2; DOT_2; VECTOR_SUB_COMPONENT;
              VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  CONV_TAC REAL_RING);;

let RH_REFLECTION_MIRROR_STRIP_PROPAGATE_CORE = prove
 (`!(m:A metric) (f:real^2->A) z (v:real^2) x y t.
        tr_schanuel_cat_space m /\
        (!x. f x IN mspace m) /\ (!x y. mdist m (f x,f y) = dist(x,y)) /\
        z IN mspace m /\ &0 < t /\ t < &1 /\
        mdist m (z,f y) <= dist(v,y) /\ mdist m (z,f x) <= dist(v,x) /\
        mdist m (z,f((&1 - t) % y + t % x)) = dist(v,(&1 - t) % y + t % x)
        ==> mdist m (z,f x) = dist(v,x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A metric`; `f:real^2->A`; `y:real^2`; `x:real^2`; `t:real`]
                RH_REFLECTION_MIRROR_STRIP_MAP_LINE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`m:A metric`; `(f:real^2->A) y`; `(f:real^2->A) x`; `t:real`;
                 `z:A`] TR_SCHANUEL_CAT_CN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[RH_REFLECTION_MIRROR_STRIP_EUCLID_LEMMA] THEN
  SUBGOAL_THEN `mdist m (z:A,f(y:real^2)) pow 2 <= dist(v:real^2,y) pow 2`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC[MDIST_POS_LE];
    ALL_TAC] THEN
  UNDISCH_TAC `mdist m (z:A,f(x:real^2)) <= dist(v:real^2,x)` THEN
  MP_TAC(ISPECL [`m:A metric`; `z:A`; `(f:real^2->A) x`] MDIST_POS_LE) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`v:real^2`; `x:real^2`] DIST_POS_LE) THEN
  SPEC_TAC(`mdist m (z:A,f(x:real^2))`,`D:real`) THEN
  SPEC_TAC(`dist(v:real^2,x)`,`w:real`) THEN
  SPEC_TAC(`mdist m (z:A,f(y:real^2))`,`a:real`) THEN
  SPEC_TAC(`dist(v:real^2,y)`,`b:real`) THEN
  SPEC_TAC(`dist(y:real^2,x)`,`c:real`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `w pow 2 <= D pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LCANCEL_IMP THEN EXISTS_TAC `t:real` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(&1 - t) * a pow 2 <= (&1 - t) * b pow 2` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_POW_LE2_REV]);;

let RH_REFLECTION_MIRROR_STRIP_PROPAGATE = prove
 (`!(m:A metric) (f:real^2->A) R z (v:real^2) x0 e.
        tr_schanuel_cat_space m /\
        (!x. f x IN mspace m) /\ (!x y. mdist m (f x,f y) = dist(x,y)) /\
        z IN mspace m /\ &0 < e /\ ball(x0,e) SUBSET R /\
        (!x. x IN R ==> mdist m (z,f x) <= dist(v,x)) /\
        mdist m (z,f x0) = dist(v,x0)
        ==> !x. x IN R ==> mdist m (z,f x) = dist(v,x)`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `x:real^2 = x0` THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `d = dist(x0:real^2,x)` THEN
  SUBGOAL_THEN `&0 < d` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN MATCH_MP_TAC DIST_POS_LT THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `y:real^2 = x0 + ((e / &2) / d) % (x0 - x)` THEN
  ABBREV_TAC `t = (e / &2) / (e / &2 + d)` THEN
  SUBGOAL_THEN `(y:real^2) IN R` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    EXPAND_TAC "y" THEN
    REWRITE_TAC[IN_BALL; NORM_ARITH `dist(a:real^2,a + b) = norm b`; NORM_MUL] THEN
    ASM_SMT_TAC[dist; REAL_ABS_DIV; REAL_DIV_RMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `x0:real^2 = (&1 - t) % y + t % x` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["y"; "t"] THEN
    REWRITE_TAC[VECTOR_ARITH
     `(&1 - t) % (x0 + c % (x0 - x)) + t % x:real^2 =
      x0 + ((&1 - t) * c - t) % (x0 - x)`] THEN
    MATCH_MP_TAC(MESON[VECTOR_MUL_LZERO; VECTOR_ADD_RID]
     `!c. c = &0 ==> x0:real^2 = x0 + c % (x0 - x)`) THEN
    SUBGOAL_THEN `~(e / &2 + d = &0) /\ ~(d = &0)` MP_TAC THENL
     [ASM_REAL_ARITH_TAC; CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_REFLECTION_MIRROR_STRIP_PROPAGATE_CORE; REAL_LT_DIV; REAL_LT_LDIV_EQ]);;

let RH_REFLECTION_MIRROR_STRIP_COMPONENT_LEMMA = prove
 (`!c y:real^2. abs(c$1 - y$1) <= dist(c,y) /\ abs(c$2 - y$2) <= dist(c,y)`,
  REPEAT GEN_TAC THEN SIMP_TAC[dist; GSYM VECTOR_SUB_COMPONENT; COMPONENT_LE_NORM]);;

let RH_REFLECTION_MIRROR_STRIP_CHART = prove
 (`!(m:A metric) (f:real^2->A) (g:real^2->A) a b.
        tr_schanuel_cat_space m /\
        (!x. f x IN mspace m) /\ (!x y. mdist m (f x,f y) = dist(x,y)) /\
        (!x. g x IN mspace m) /\ (!x y. mdist m (g x,g y) = dist(x,y)) /\
        a < &0 /\ &0 < b /\
        f(vector[a; &0]) = g(vector[a; &0]) /\
        f(vector[b; &0]) = g(vector[b; &0]) /\
        mdist m (f rh_reflection_mirror_tip,g rh_reflection_mirror_tip) = &2
        ==> ?chart:real^2->A.
                (!x. chart x IN mspace m) /\
                (!x y. x IN rh_reflection_mirror_vertical a b /\
                       y IN rh_reflection_mirror_vertical a b
                       ==> mdist m (chart x,chart y) = dist(x,y)) /\
                (!x. x IN rh_reflection_mirror_vertical a b /\ &0 <= x$2
                     ==> chart x = f x) /\
                (!x. x IN rh_reflection_mirror_vertical a b /\ x$2 <= &0
                     ==> chart x = g (rh_reflection_mirror_refl_y x))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `h = \x:real^2. (g:real^2->A) (rh_reflection_mirror_refl_y x)` THEN
  SUBGOAL_THEN `(!x:real^2. (h:real^2->A) x IN mspace m) /\
                (!x y:real^2. mdist m (h x,h y) = dist(x,y))` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN ASM_REWRITE_TAC[RH_REFLECTION_MIRROR_REFL_Y]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:real^2. x IN rh_reflection_mirror_vertical a b /\ x$2 = &0
                           ==> (f:real^2->A) x = g x /\ (h:real^2->A) x = g x`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:real^2` THEN
    REWRITE_TAC[rh_reflection_mirror_vertical; IN_ELIM_THM] THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [ALL_TAC; EXPAND_TAC "h" THEN ASM_SIMP_TAC[RH_REFLECTION_MIRROR_REFL_Y_EQ]] THEN
    ABBREV_TAC `t = ((x:real^2)$1 - a) / (b - a)` THEN
    SUBGOAL_THEN `x:real^2 = (&1 - t) % vector[a; &0] + t % vector[b; &0]`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_ADD_COMPONENT;
        VECTOR_MUL_COMPONENT; VECTOR_2; REAL_MUL_RZERO; REAL_ADD_RID] THEN EXPAND_TAC "t" THEN
      SUBGOAL_THEN `~(b - a = &0)` MP_TAC THENL [ASM_REAL_ARITH_TAC; CONV_TAC REAL_FIELD];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m:A metric`; `f:real^2->A`; `vector[a; &0]:real^2`;
                   `vector[b; &0]:real^2`; `t:real`] RH_REFLECTION_MIRROR_STRIP_MAP_LINE) THEN
    ASM_SMT_TAC[RH_REFLECTION_MIRROR_STRIP_MAP_LINE; REAL_LE_DIV; REAL_LE_LDIV_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:real^2. x IN rh_reflection_mirror_vertical a b /\ &0 <= x$2 /\
                 y IN rh_reflection_mirror_vertical a b /\ y$2 <= &0
                 ==> mdist m ((f:real^2->A) x,(h:real^2->A) y) <= dist(x,y)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `?s. &0 <= s /\ s <= &1 /\ ((&1 - s) % x + s % y:real^2)$2 = &0`
    STRIP_ASSUME_TAC THENL
     [ASM_CASES_TAC `(x:real^2)$2 = &0` THENL
       [EXISTS_TAC `&0` THEN
        ASM_REWRITE_TAC[VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
        REAL_ARITH_TAC;
        EXISTS_TAC `(x:real^2)$2 / ((x:real^2)$2 - (y:real^2)$2)` THEN
        SUBGOAL_THEN `&0 < (x:real^2)$2 - (y:real^2)$2` ASSUME_TAC THENL
         [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE; REAL_LE_LDIV_EQ;
                     VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
        CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        UNDISCH_TAC `&0 < (x:real^2)$2 - (y:real^2)$2` THEN CONV_TAC REAL_FIELD];
      ALL_TAC] THEN
    ABBREV_TAC `w:real^2 = (&1 - s) % x + s % y` THEN
    SUBGOAL_THEN `w IN rh_reflection_mirror_vertical a b` ASSUME_TAC THENL
     [EXPAND_TAC "w" THEN
      MATCH_MP_TAC(REWRITE_RULE[convex] RH_REFLECTION_MIRROR_CONVEX_VERTICAL) THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `mdist m ((f:real^2->A) x,f w) + mdist m (f w,(h:real^2->A) y)` THEN
    CONJ_TAC THENL [MATCH_MP_TAC MDIST_TRIANGLE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(f:real^2->A) w = h w` SUBST1_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_THEN `(&1 - s) % x + s % y:real^2 = w` (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[RH_REFLECTION_MIRROR_STRIP_DIST_LEMMA] THEN
    ONCE_REWRITE_TAC[DIST_SYM] THEN
    ASM_SIMP_TAC[RH_REFLECTION_MIRROR_STRIP_DIST_LEMMA; REAL_ARITH `&0 <= s ==> abs s = s`;
      REAL_ARITH `s <= &1 ==> abs(&1 - s) = &1 - s`; DIST_SYM] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `e0 = min (--a) (min b (&1))` THEN
  SUBGOAL_THEN `&0 < e0` ASSUME_TAC THENL
   [EXPAND_TAC "e0" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:real^2. x IN rh_reflection_mirror_vertical a b /\ x$2 <= &0
               ==> mdist m ((f:real^2->A) rh_reflection_mirror_tip,(h:real^2->A) x) =
                   dist(rh_reflection_mirror_tip,x)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`m:A metric`; `h:real^2->A`;
                   `{x:real^2 | x IN rh_reflection_mirror_vertical a b /\ x$2 <= &0}`;
                   `(f:real^2->A) rh_reflection_mirror_tip`; `rh_reflection_mirror_tip`;
                   `rh_reflection_mirror_refl_y rh_reflection_mirror_tip`; `e0:real`]
                  RH_REFLECTION_MIRROR_STRIP_PROPAGATE) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_BALL; IN_ELIM_THM; rh_reflection_mirror_vertical] THEN
      X_GEN_TAC `y:real^2` THEN
      ASM_SMT_TAC[RH_REFLECTION_MIRROR_STRIP_COMPONENT_LEMMA;
        RH_REFLECTION_MIRROR_REFL_Y_ZERO; RH_REFLECTION_MIRROR_REFL_Y_ONE;
        RH_REFLECTION_MIRROR_TIP_ZERO; RH_REFLECTION_MIRROR_TIP_ONE];
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[rh_reflection_mirror_vertical; IN_ELIM_THM;
                      RH_REFLECTION_MIRROR_TIP_ZERO; RH_REFLECTION_MIRROR_TIP_ONE] THEN
      ASM_REAL_ARITH_TAC;
      EXPAND_TAC "h" THEN ASM_REWRITE_TAC[RH_REFLECTION_MIRROR_REFL_Y_REFL_Y] THEN
      REWRITE_TAC[rh_reflection_mirror_refl_y; rh_reflection_mirror_tip; dist;
                  vector_norm; DOT_2; VECTOR_SUB_COMPONENT; VECTOR_2] THEN
      ASM_SMT_TAC[SQRT_UNIQUE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:real^2. x IN rh_reflection_mirror_vertical a b /\ &0 <= x$2 /\
                 y IN rh_reflection_mirror_vertical a b /\ y$2 <= &0
                 ==> mdist m ((f:real^2->A) x,(h:real^2->A) y) = dist(x,y)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `mdist m ((f:real^2->A) x,(h:real^2->A) y) = mdist m (h y,f x)`
    SUBST1_TAC THENL [MATCH_MP_TAC MDIST_SYM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ONCE_REWRITE_TAC[DIST_SYM] THEN
    MP_TAC(ISPECL [`m:A metric`; `f:real^2->A`;
                   `{x:real^2 | x IN rh_reflection_mirror_vertical a b /\ &0 <= x$2}`;
                   `(h:real^2->A) y`; `y:real^2`;
                   `rh_reflection_mirror_tip`; `e0:real`]
                  RH_REFLECTION_MIRROR_STRIP_PROPAGATE) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
     [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_BALL; IN_ELIM_THM; rh_reflection_mirror_vertical] THEN
      X_GEN_TAC `w:real^2` THEN
      MP_TAC(ISPECL [`rh_reflection_mirror_tip`; `w:real^2`]
                    RH_REFLECTION_MIRROR_STRIP_COMPONENT_LEMMA) THEN
      ASM_SMT_TAC[RH_REFLECTION_MIRROR_TIP_ZERO; RH_REFLECTION_MIRROR_TIP_ONE];
      ASM_SMT_TAC[MDIST_SYM; DIST_SYM];
      ASM_SMT_TAC[MDIST_SYM]];
    ALL_TAC] THEN
  EXISTS_TAC `\x:real^2. if &0 <= x$2 then (f:real^2->A) x else (h:real^2->A) x` THEN
  ASM_SMT_TAC[MDIST_SYM]);;
