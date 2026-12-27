(* ========================================================================= *)
(* Nonpositive curvature: CAT(0) comparison by strong convexity of squared   *)
(* distance on chords, the chord (constant speed geodesic, determined by     *)
(* two distance bounds), geodesically convex sets, and polarization          *)
(* (tr_schanuel_cat_cross) with its Cauchy-Schwarz bound.                    *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - A metric space is a metric m:A metric of Multivariate/metric.ml;        *)
(*   points are the elements of mspace m, distances mdist m (x,y). That      *)
(*   the space is CAT(0) is the predicate tr_schanuel_cat_space m.           *)
(*   Statements carry the hypotheses that the points involved lie in         *)
(*   mspace m.                                                               *)
(* - The unit interval: a real t with 0 <= t <= 1; its symmetry is 1 - t.    *)
(*   The half time is the real 1 / 2 itself (no constant), as in             *)
(*   TR_SCHANUEL_CAT_CHORD_HALF_TIME_SYMM.                                   *)
(* - tr_schanuel_cat_chord m a b t is defined by choice as a point           *)
(*   satisfying the CAT(0) inequality; it is meaningful when the space is    *)
(*   CAT(0), a, b are points and t is in the unit interval                   *)
(*   (TR_SCHANUEL_CAT_CHORD_IN_MSPACE).                                      *)
(* - A subset is s:A->bool; the closed ball is mcball m (x,r).               *)
(* Priority: prioritize_real, mostly real arithmetic on distances.           *)
(* ========================================================================= *)
(* Pruned for this repository: 26 of the 63 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Multivariate/metric.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The CAT(0) comparison and the chord.                                      *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_cat_space = new_definition
 `tr_schanuel_cat_space (m:A metric) <=>
        !a b t. a IN mspace m /\ b IN mspace m /\ &0 <= t /\ t <= &1
                ==> ?c. c IN mspace m /\
                        !z. z IN mspace m
                            ==> mdist m (z,c) pow 2 <=
                                (&1 - t) * mdist m (z,a) pow 2 +
                                t * mdist m (z,b) pow 2 -
                                (&1 - t) * t * mdist m (a,b) pow 2`;;

let tr_schanuel_cat_chord = new_definition
 `tr_schanuel_cat_chord (m:A metric) a b t =
        @c. c IN mspace m /\
            !z. z IN mspace m
                ==> mdist m (z,c) pow 2 <=
                    (&1 - t) * mdist m (z,a) pow 2 +
                    t * mdist m (z,b) pow 2 -
                    (&1 - t) * t * mdist m (a,b) pow 2`;;

let TR_SCHANUEL_CAT_CHORD_SPEC = prove
 (`!(m:A metric) a b t.
        tr_schanuel_cat_space m /\ a IN mspace m /\ b IN mspace m /\
        &0 <= t /\ t <= &1
        ==> tr_schanuel_cat_chord m a b t IN mspace m /\
            !z. z IN mspace m
                ==> mdist m (z,tr_schanuel_cat_chord m a b t) pow 2 <=
                    (&1 - t) * mdist m (z,a) pow 2 + t * mdist m (z,b) pow 2 -
                    (&1 - t) * t * mdist m (a,b) pow 2`,
  ASM_SMT_TAC[tr_schanuel_cat_space; tr_schanuel_cat_chord]);;

let TR_SCHANUEL_CAT_SQ_LE_LEMMA = prove
 (`!x y. &0 <= y /\ x pow 2 <= y pow 2 ==> x <= y`,
  ASM_SMT_TAC[REAL_POW_LE2_REV]);;

let TR_SCHANUEL_CAT_SQ_EQ_0_LEMMA = prove
 (`!x. x pow 2 <= &0 ==> x = &0`,
  ASM_SMT_TAC[REAL_LE_POW_2; REAL_POW_EQ_0]);;

let TR_SCHANUEL_CAT_EQ_CHORD_LEMMA = prove
 (`!a b d c t.
        &0 <= a /\ &0 <= b /\ &0 <= d /\ &0 <= t /\ t <= &1 /\
        a <= t * d /\ b <= (&1 - t) * d /\
        c pow 2 <= (&1 - t) * a pow 2 + t * b pow 2 - (&1 - t) * t * d pow 2
        ==> c = &0`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_SCHANUEL_CAT_SQ_EQ_0_LEMMA THEN
  SUBGOAL_THEN
   `(&1 - t) * a pow 2 <= (&1 - t) * (t * d) pow 2 /\
    t * b pow 2 <= t * ((&1 - t) * d) pow 2`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LMUL; REAL_POW_LE2];
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let TR_SCHANUEL_CAT_CHORD_IN_MSPACE = prove
 (`!(m:A metric) a b t.
        tr_schanuel_cat_space m /\ a IN mspace m /\ b IN mspace m /\
        &0 <= t /\ t <= &1
        ==> tr_schanuel_cat_chord m a b t IN mspace m`,
  MESON_TAC[TR_SCHANUEL_CAT_CHORD_SPEC]);;

let TR_SCHANUEL_CAT_CN = prove
 (`!(m:A metric) a b t z.
        tr_schanuel_cat_space m /\ a IN mspace m /\ b IN mspace m /\
        &0 <= t /\ t <= &1 /\ z IN mspace m
        ==> mdist m (z,tr_schanuel_cat_chord m a b t) pow 2 <=
            (&1 - t) * mdist m (z,a) pow 2 + t * mdist m (z,b) pow 2 -
            (&1 - t) * t * mdist m (a,b) pow 2`,
  MESON_TAC[TR_SCHANUEL_CAT_CHORD_SPEC]);;

let TR_SCHANUEL_CAT_EQ_CHORD = prove
 (`!(m:A metric) a b z t.
        tr_schanuel_cat_space m /\
        a IN mspace m /\ b IN mspace m /\ z IN mspace m /\
        &0 <= t /\ t <= &1 /\
        mdist m (z,a) <= t * mdist m (a,b) /\
        mdist m (z,b) <= (&1 - t) * mdist m (a,b)
        ==> z = tr_schanuel_cat_chord m a b t`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_CAT_CHORD_SPEC) THEN
  ASM_SMT_TAC[TR_SCHANUEL_CAT_EQ_CHORD_LEMMA; MDIST_POS_LE; MDIST_0]);;

let TR_SCHANUEL_CAT_CHORD_SAME = prove
 (`!(m:A metric) a t.
        tr_schanuel_cat_space m /\ a IN mspace m /\ &0 <= t /\ t <= &1
        ==> tr_schanuel_cat_chord m a a t = a`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC TR_SCHANUEL_CAT_EQ_CHORD THEN
  ASM_SIMP_TAC[MDIST_REFL; REAL_MUL_RZERO; REAL_LE_REFL]);;

let TR_SCHANUEL_CAT_CHORD_ENDPOINTS = prove
 (`!(m:A metric) a b t.
        tr_schanuel_cat_space m /\ a IN mspace m /\ b IN mspace m /\
        &0 <= t /\ t <= &1
        ==> mdist m (tr_schanuel_cat_chord m a b t,a) = t * mdist m (a,b) /\
            mdist m (tr_schanuel_cat_chord m a b t,b) =
            (&1 - t) * mdist m (a,b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_CAT_CHORD_SPEC) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`tr_schanuel_cat_chord (m:A metric) a b t`,`c:A`) THEN
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (fun th -> MP_TAC(SPEC `a:A` th) THEN MP_TAC(SPEC `b:A` th))) THEN
  ASM_SIMP_TAC[MDIST_REFL] THEN
  SUBGOAL_THEN `mdist m (b:A,a) = mdist m (a,b) /\
                mdist m (c:A,a) = mdist m (a,c) /\
                mdist m (c:A,b) = mdist m (b,c)`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_MESON_TAC[MDIST_SYM]; ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_ZERO; ARITH_EQ; REAL_MUL_RZERO; REAL_ADD_LID] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `mdist m (a:A,c) <= t * mdist m (a,b) /\
                mdist m (b:A,c) <= (&1 - t) * mdist m (a,b)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC TR_SCHANUEL_CAT_SQ_LE_LEMMA THEN
    ASM_SMT_TAC[REAL_LE_MUL; MDIST_POS_LE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A metric`; `a:A`; `c:A`; `b:A`] MDIST_TRIANGLE) THEN
  ASM_SMT_TAC[MDIST_SYM]);;

let TR_SCHANUEL_CAT_DIST_CHORD_LEFT = prove
 (`!(m:A metric) a b t.
        tr_schanuel_cat_space m /\ a IN mspace m /\ b IN mspace m /\
        &0 <= t /\ t <= &1
        ==> mdist m (tr_schanuel_cat_chord m a b t,a) = t * mdist m (a,b)`,
  SIMP_TAC[TR_SCHANUEL_CAT_CHORD_ENDPOINTS]);;

let TR_SCHANUEL_CAT_DIST_CHORD_RIGHT = prove
 (`!(m:A metric) a b t.
        tr_schanuel_cat_space m /\ a IN mspace m /\ b IN mspace m /\
        &0 <= t /\ t <= &1
        ==> mdist m (tr_schanuel_cat_chord m a b t,b) =
            (&1 - t) * mdist m (a,b)`,
  SIMP_TAC[TR_SCHANUEL_CAT_CHORD_ENDPOINTS]);;

let TR_SCHANUEL_CAT_CHORD_SYMM = prove
 (`!(m:A metric) a b t.
        tr_schanuel_cat_space m /\ a IN mspace m /\ b IN mspace m /\
        &0 <= t /\ t <= &1
        ==> tr_schanuel_cat_chord m a b (&1 - t) =
            tr_schanuel_cat_chord m b a t`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_SCHANUEL_CAT_EQ_CHORD THEN
  ASM_SMT_TAC[TR_SCHANUEL_CAT_CHORD_IN_MSPACE; TR_SCHANUEL_CAT_DIST_CHORD_LEFT;
    TR_SCHANUEL_CAT_DIST_CHORD_RIGHT; MDIST_SYM]);;

let TR_SCHANUEL_CAT_TIP_LEMMA = prove
 (`!x y ab ac bc t.
        &0 <= t /\ &0 <= bc /\
        x pow 2 <= (&1 - t) * (t * ab) pow 2 + t * y pow 2 -
                   (&1 - t) * t * ac pow 2 /\
        y pow 2 <= (&1 - t) * ac pow 2 + t * bc pow 2 -
                   (&1 - t) * t * ab pow 2
        ==> x <= t * bc`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_SCHANUEL_CAT_SQ_LE_LEMMA THEN
  ASM_SIMP_TAC[REAL_LE_MUL] THEN
  ASM_SMT_TAC[REAL_LE_LMUL]);;

let TR_SCHANUEL_CAT_DIST_CHORD_TIP = prove
 (`!(m:A metric) a b c t.
        tr_schanuel_cat_space m /\
        a IN mspace m /\ b IN mspace m /\ c IN mspace m /\
        &0 <= t /\ t <= &1
        ==> mdist m (tr_schanuel_cat_chord m a b t,
                     tr_schanuel_cat_chord m a c t) <= t * mdist m (b,c)`,
  ASM_SMT_TAC[TR_SCHANUEL_CAT_TIP_LEMMA; MDIST_POS_LE; TR_SCHANUEL_CAT_CHORD_IN_MSPACE;
    TR_SCHANUEL_CAT_DIST_CHORD_LEFT; TR_SCHANUEL_CAT_CN; MDIST_SYM]);;

let TR_SCHANUEL_CAT_DIST_CHORD_LE = prove
 (`!(m:A metric) a b c d t.
        tr_schanuel_cat_space m /\
        a IN mspace m /\ b IN mspace m /\ c IN mspace m /\ d IN mspace m /\
        &0 <= t /\ t <= &1
        ==> mdist m (tr_schanuel_cat_chord m a b t,
                     tr_schanuel_cat_chord m c d t) <=
            (&1 - t) * mdist m (a,c) + t * mdist m (b,d)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `mdist m (tr_schanuel_cat_chord m a b t,tr_schanuel_cat_chord m c b t)
    + mdist m (tr_schanuel_cat_chord m c b t, tr_schanuel_cat_chord (m:A metric) c d t)` THEN
  ASM_SMT_TAC[TR_SCHANUEL_CAT_CHORD_IN_MSPACE; MDIST_TRIANGLE; TR_SCHANUEL_CAT_DIST_CHORD_TIP;
    TR_SCHANUEL_CAT_CHORD_SYMM]);;

let TR_SCHANUEL_CAT_CHORD_HALF_TIME_SYMM = prove
 (`!(m:A metric) a b.
        tr_schanuel_cat_space m /\ a IN mspace m /\ b IN mspace m
        ==> tr_schanuel_cat_chord m a b (&1 / &2) =
            tr_schanuel_cat_chord m b a (&1 / &2)`,
  ASM_SMT_TAC[TR_SCHANUEL_CAT_CHORD_SYMM]);;

(* ------------------------------------------------------------------------- *)
(* Geodesically convex sets.                                                 *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_cat_geoconvex = new_definition
 `tr_schanuel_cat_geoconvex (m:A metric) s <=>
        !a b t. a IN s /\ b IN s /\ &0 <= t /\ t <= &1
                ==> tr_schanuel_cat_chord m a b t IN s`;;

let TR_SCHANUEL_CAT_GEOCONVEX_CLOSED_BALL = prove
 (`!(m:A metric) x r.
        tr_schanuel_cat_space m
        ==> tr_schanuel_cat_geoconvex m (mcball m (x,r))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_schanuel_cat_geoconvex; IN_MCBALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[TR_SCHANUEL_CAT_CHORD_IN_MSPACE] THEN
  MP_TAC(ISPECL [`m:A metric`; `a:A`; `b:A`; `x:A`; `x:A`; `t:real`]
    TR_SCHANUEL_CAT_DIST_CHORD_LE) THEN
  ASM_SIMP_TAC[TR_SCHANUEL_CAT_CHORD_SAME] THEN
  SUBGOAL_THEN
   `mdist m (x:A,tr_schanuel_cat_chord m a b t) =
    mdist m (tr_schanuel_cat_chord m a b t,x) /\
    mdist m (a:A,x) = mdist m (x,a) /\ mdist m (b:A,x) = mdist m (x,b)`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_MESON_TAC[MDIST_SYM; TR_SCHANUEL_CAT_CHORD_IN_MSPACE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(&1 - t) * mdist m (x:A,a) <= (&1 - t) * r /\
    t * mdist m (x:A,b) <= t * r`
  MP_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Polarization on two directed chords.                                      *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_cat_cross = new_definition
 `tr_schanuel_cat_cross (m:A metric) a b c d =
        (mdist m (a,d) pow 2 + mdist m (b,c) pow 2 -
         mdist m (a,c) pow 2 - mdist m (b,d) pow 2) / &2`;;

let TR_SCHANUEL_CAT_CROSS_NEG = prove
 (`!(m:A metric) a b c d.
        tr_schanuel_cat_cross m a b d c = --(tr_schanuel_cat_cross m a b c d)`,
  REWRITE_TAC[tr_schanuel_cat_cross] THEN REAL_ARITH_TAC);;

let TR_SCHANUEL_CAT_JOINT_LEMMA = prove
 (`!x p q ab bc ac ad cd bd t.
        &0 <= t /\ t <= &1 /\
        x <= (&1 - t) * p + t * q - (&1 - t) * t * bd /\
        p <= (&1 - t) * ab + t * bc - (&1 - t) * t * ac /\
        q <= (&1 - t) * ad + t * cd - (&1 - t) * t * ac
        ==> x <= (&1 - t) pow 2 * ab + t pow 2 * cd +
                 &2 * (&1 - t) * t * ((ad + bc - ac - bd) / &2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(&1 - t) * p <= (&1 - t) * ((&1 - t) * ab + t * bc - (&1 - t) * t * ac) /\
    t * q <= t * ((&1 - t) * ad + t * cd - (&1 - t) * t * ac)`
  MP_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    UNDISCH_TAC `x <= (&1 - t) * p + t * q - (&1 - t) * t * bd` THEN
    REAL_ARITH_TAC]);;

let TR_SCHANUEL_CAT_CN_JOINT = prove
 (`!(m:A metric) a b c d t.
        tr_schanuel_cat_space m /\
        a IN mspace m /\ b IN mspace m /\ c IN mspace m /\ d IN mspace m /\
        &0 <= t /\ t <= &1
        ==> mdist m (tr_schanuel_cat_chord m a c t,
                     tr_schanuel_cat_chord m b d t) pow 2 <=
            (&1 - t) pow 2 * mdist m (a,b) pow 2 +
            t pow 2 * mdist m (c,d) pow 2 +
            &2 * (&1 - t) * t * tr_schanuel_cat_cross m a b c d`,
  ASM_SMT_TAC[tr_schanuel_cat_cross; TR_SCHANUEL_CAT_JOINT_LEMMA;
    TR_SCHANUEL_CAT_CHORD_IN_MSPACE; TR_SCHANUEL_CAT_CN; MDIST_SYM]);;

let TR_SCHANUEL_CAT_POLAR_LEMMA = prove
 (`!a b c.
        &0 < a /\ &0 < b /\
        (!t. &0 <= t /\ t <= &1
             ==> &0 <= (&1 - t) pow 2 * a pow 2 + t pow 2 * b pow 2 +
                       &2 * (&1 - t) * t * --c)
        ==> c <= a * b`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `a / (a + b)`) THEN
  SUBGOAL_THEN `&0 < a + b` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE; REAL_LE_LDIV_EQ] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(&1 - a / (a + b)) pow 2 * a pow 2 + (a / (a + b)) pow 2 * b pow 2 +
    &2 * (&1 - a / (a + b)) * a / (a + b) * --c =
    ((&2 * a * b) * (a * b - c)) / (a + b) pow 2`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < a + b` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_RDIV_EQ; REAL_POW_LT; REAL_LE_MUL_EQ; REAL_LT_MUL]);;

let TR_SCHANUEL_CAT_CROSS_LE = prove
 (`!(m:A metric) a b c d.
        tr_schanuel_cat_space m /\
        a IN mspace m /\ b IN mspace m /\ c IN mspace m /\ d IN mspace m
        ==> tr_schanuel_cat_cross m a b c d <= mdist m (a,b) * mdist m (c,d)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `a:A = b` THENL
   [ASM_SMT_TAC[tr_schanuel_cat_cross; MDIST_REFL];
    ALL_TAC] THEN
  ASM_CASES_TAC `c:A = d` THENL
   [ASM_SMT_TAC[tr_schanuel_cat_cross; MDIST_REFL];
    ALL_TAC] THEN
  MATCH_MP_TAC TR_SCHANUEL_CAT_POLAR_LEMMA THEN
  ASM_SIMP_TAC[MDIST_POS_LT] THEN X_GEN_TAC `t:real` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A metric`; `a:A`; `b:A`; `d:A`; `c:A`; `t:real`]
    TR_SCHANUEL_CAT_CN_JOINT) THEN
  SUBST1_TAC(SPEC_ALL TR_SCHANUEL_CAT_CROSS_NEG) THEN
  MP_TAC(ISPECL [`m:A metric`; `d:A`; `c:A`] MDIST_SYM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPEC `mdist m (tr_schanuel_cat_chord m a d t,
                        tr_schanuel_cat_chord (m:A metric) b c t)`
    REAL_LE_POW_2) THEN
  REAL_ARITH_TAC);;
