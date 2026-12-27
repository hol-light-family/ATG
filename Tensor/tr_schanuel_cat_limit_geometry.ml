(* ========================================================================= *)
(* CAT(0) geometry of pointed ultralimits: the chords between two families   *)
(* of points at bounded distance from the base points stay at bounded        *)
(* distance from them, and the ultralimit of CAT(0) spaces is CAT(0)         *)
(* (TR_SCHANUEL_CAT_UL_SPACE, used by the complete hull,                     *)
(* RH/rh_tensor_rate_hull.ml).                                               *)
(*                                                                           *)
(* Encoding: as in Tensor/tr_schanuel_cat_pointed_limit.ml.                  *)
(* - Common type for the complete hull (RH/rh_tensor_rate_hull.ml): the      *)
(*   index type is I = (S->bool)#num (a site set and a natural number),      *)
(*   all the approximating finite CAT hulls are on one carrier type A, and   *)
(*   the complete CAT(0) ultralimit is a metric on the type                  *)
(*   ((I->A)->bool), the classes of families of points                       *)
(*   (TR_SCHANUEL_CAT_UL_SPACE, TR_SCHANUEL_CAT_UL_MCOMPLETE).               *)
(* Priority: prioritize_real, mostly real arithmetic on distances.           *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 16 theorems of this file are kept.   *)

type_invention_error := false;;
needs "Tensor/tr_schanuel_cat_basic.ml";;
needs "Tensor/tr_schanuel_cat_pointed_limit.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Chords in the ultralimit.                                                 *)
(* ------------------------------------------------------------------------- *)

let TR_SCHANUEL_CAT_UL_NEAR_CHORD = prove
 (`!(u:I net) (m:I->A metric) bp x y t.
        (!i. tr_schanuel_cat_space(m i)) /\ (!i. bp i IN mspace(m i)) /\
        (!i. x i IN mspace(m i)) /\ (!i. y i IN mspace(m i)) /\
        tr_schanuel_cat_ul_near u m x bp /\ tr_schanuel_cat_ul_near u m y bp /\
        (!i. &0 <= t i /\ t i <= &1)
        ==> tr_schanuel_cat_ul_near u m
              (\i. tr_schanuel_cat_chord (m i) (x i) (y i) (t i)) bp`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC TR_SCHANUEL_CAT_UL_NEAR_TRANS THEN
  EXISTS_TAC `x:I->A` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_CAT_CHORD_IN_MSPACE];
    ALL_TAC] THEN
  SUBGOAL_THEN `tr_schanuel_cat_ul_near u (m:I->A metric) x y` MP_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_CAT_UL_NEAR_TRANS; TR_SCHANUEL_CAT_UL_NEAR_SYMM];
    ALL_TAC] THEN
  REWRITE_TAC[tr_schanuel_cat_ul_near] THEN
  DISCH_THEN(X_CHOOSE_TAC `c:real`) THEN EXISTS_TAC `c:real` THEN
  POP_ASSUM MP_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `i:I` THEN BETA_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[TR_SCHANUEL_CAT_DIST_CHORD_LEFT] THEN
  TRANS_TAC REAL_LE_TRANS `mdist (m i) ((x:I->A) i,(y:I->A) i)` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= (&1 - t) * d ==> t * d <= d`) THEN
  MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[MDIST_POS_LE; REAL_SUB_LE]);;

let TR_SCHANUEL_CAT_UL_REALLIM_POW2 = prove
 (`!(net:K net) f l. (f ---> l) net ==> ((\i. f i pow 2) ---> l pow 2) net`,
  REWRITE_TAC[tendsto_real_def; REAL_POW_2] THEN ASM_SMT_TAC[LIMIT_REAL_MUL]);;

let TR_SCHANUEL_CAT_UL_REALLIM_CN = prove
 (`!(net:K net) f g h l1 l2 l3 t.
        (f ---> l1) net /\ (g ---> l2) net /\ (h ---> l3) net
        ==> ((\i. (&1 - t) * f i pow 2 + t * g i pow 2 -
                  (&1 - t) * t * h i pow 2) --->
             (&1 - t) * l1 pow 2 + t * l2 pow 2 - (&1 - t) * t * l3 pow 2)
            net`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP TR_SCHANUEL_CAT_UL_REALLIM_POW2 (CONJUNCT1 th)) THEN
    MP_TAC(MATCH_MP TR_SCHANUEL_CAT_UL_REALLIM_POW2
      (CONJUNCT1(CONJUNCT2 th))) THEN
    MP_TAC(MATCH_MP TR_SCHANUEL_CAT_UL_REALLIM_POW2
      (CONJUNCT2(CONJUNCT2 th)))) THEN
  REWRITE_TAC[tendsto_real_def] THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC LIMIT_REAL_ADD THEN ASM_SIMP_TAC[LIMIT_REAL_LMUL; LIMIT_REAL_SUB]);;

let TR_SCHANUEL_CAT_UL_SPACE = prove
 (`!(u:I net) (m:I->A metric) bp.
        tr_schanuel_cat_ul_ultrafilter u /\
        (!i. tr_schanuel_cat_space(m i)) /\ (!i. bp i IN mspace(m i))
        ==> tr_schanuel_cat_space(tr_schanuel_cat_ul u m bp)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_schanuel_cat_space] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_CAT_UL_EXISTS_LIM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `x:I->A`) THEN
  MP_TAC(ISPECL [`u:I net`; `m:I->A metric`; `bp:I->A`; `b:(I->A)->bool`]
    TR_SCHANUEL_CAT_UL_EXISTS_LIM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `y:I->A`) THEN
  ABBREV_TAC `w = \i. tr_schanuel_cat_chord (m i) ((x:I->A) i) (y i) t` THEN
  SUBGOAL_THEN `!i. (w:I->A) i IN mspace(m i)` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_CAT_CHORD_IN_MSPACE; TR_SCHANUEL_CAT_UL_LIM_POINTS];
    ALL_TAC] THEN
  SUBGOAL_THEN `tr_schanuel_cat_ul_near u (m:I->A metric) w bp`
  ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN
    ASM_SIMP_TAC[TR_SCHANUEL_CAT_UL_NEAR_CHORD; TR_SCHANUEL_CAT_UL_LIM_POINTS;
      TR_SCHANUEL_CAT_UL_LIM_BOUNDED];
    ALL_TAC] THEN
  EXISTS_TAC `tr_schanuel_cat_ul_near_pt u (m:I->A metric) bp w` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_CAT_UL_LIM_IN_MSPACE; TR_SCHANUEL_CAT_UL_NEAR_LIM_PT];
      ALL_TAC] THEN
  X_GEN_TAC `z:(I->A)->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`u:I net`; `m:I->A metric`; `bp:I->A`; `z:(I->A)->bool`]
    TR_SCHANUEL_CAT_UL_EXISTS_LIM) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `zz:I->A`) THEN
  MATCH_MP_TAC(ISPEC `u:I net` REALLIM_LE) THEN
  EXISTS_TAC `\i. mdist (m i) ((zz:I->A) i,(w:I->A) i) pow 2` THEN
  EXISTS_TAC
   `\i. (&1 - t) * mdist (m i) ((zz:I->A) i,(x:I->A) i) pow 2 +
        t * mdist (m i) (zz i,(y:I->A) i) pow 2 -
        (&1 - t) * t * mdist (m i) (x i,y i) pow 2` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_SCHANUEL_CAT_UL_REALLIM_POW2; TR_SCHANUEL_CAT_UL_LIM_DIST;
      TR_SCHANUEL_CAT_UL_NEAR_LIM_PT];
    ASM_SIMP_TAC[TR_SCHANUEL_CAT_UL_REALLIM_CN; TR_SCHANUEL_CAT_UL_LIM_DIST];
    ASM_SMT_TAC[tr_schanuel_cat_ul_ultrafilter];
    ASM_SMT_TAC[ALWAYS_EVENTUALLY; TR_SCHANUEL_CAT_CN; TR_SCHANUEL_CAT_UL_LIM_POINTS]]);;
