(* ========================================================================= *)
(* The pointed ultralimit of a family of metric spaces: families of points   *)
(* at eventually bounded distance from a base family, identified when their  *)
(* distance tends to 0 along the ultrafilter, with the limit distance. The   *)
(* representation relation tr_schanuel_cat_ul_lim, completeness for          *)
(* countably incomplete ultrafilters (tr_schanuel_cat_ul_free) and the       *)
(* diagonal argument behind it.                                              *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Ultrafilters are nets (Multivariate/metric.ml) with the predicate       *)
(*   tr_schanuel_cat_ul_ultrafilter u: u is not trivial and every predicate  *)
(*   holds eventually or fails eventually. That p holds along u is           *)
(*   eventually p u, convergence to a real limit is ---> and convergence     *)
(*   in a space is limit.                                                    *)
(* - A family of metric spaces on one carrier type A: m:I->A metric. A       *)
(*   family of points is x:I->A with x i IN mspace(m i) for all i, stated    *)
(*   as a hypothesis where needed. The base family is bp.                    *)
(* - The ultralimit is the metric tr_schanuel_cat_ul u m bp on the type of   *)
(*   sets of families: its points are the classes                            *)
(*   tr_schanuel_cat_ul_near_pt u m bp x of the families x near bp, with     *)
(*   the ultralimit of the distances of representatives. It is a metric      *)
(*   space when u is an ultrafilter and bp is a family of points             *)
(*   (TR_SCHANUEL_CAT_UL_MSPACE, TR_SCHANUEL_CAT_UL_LIM_DIST).               *)
(* - Completeness of the ultralimit is TR_SCHANUEL_CAT_UL_MCOMPLETE.         *)
(* - The limit of a real family along u is reallim u.                        *)
(* Priority: prioritize_real, mostly real arithmetic on distances.           *)
(* ========================================================================= *)
(* Pruned for this repository: 35 of the 46 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Multivariate/metric.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Ultrafilters as nets.                                                     *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_cat_ul_ultrafilter = new_definition
 `tr_schanuel_cat_ul_ultrafilter (u:I net) <=>
        ~trivial_limit u /\ !p. eventually p u \/ eventually (\i. ~p i) u`;;

(* ------------------------------------------------------------------------- *)
(* Eventual boundedness of distances.                                        *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_cat_ul_near = new_definition
 `tr_schanuel_cat_ul_near (u:I net) (m:I->A metric) x y <=>
        ?c. eventually (\i. mdist (m i) (x i,y i) <= c) u`;;

let TR_SCHANUEL_CAT_UL_EVENTUALLY_CONST = prove
 (`!(u:I net) p. ~trivial_limit u /\ eventually (\i. p) u ==> p`,
  ASM_SMT_TAC[NOT_EVENTUALLY]);;

let TR_SCHANUEL_CAT_UL_REALLIM_EXISTS = prove
 (`!(u:I net) g c.
        tr_schanuel_cat_ul_ultrafilter u /\
        eventually (\i. &0 <= g i /\ g i <= c) u
        ==> ?l. (g ---> l) u`,
  REWRITE_TAC[tr_schanuel_cat_ul_ultrafilter] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `{r | eventually (\i. r <= (g:I->real) i) u}` SUP) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN EXISTS_TAC `&0` THEN
      ASM_SMT_TAC[EVENTUALLY_MONO];
      EXISTS_TAC `c:real` THEN ASM_SMT_TAC[TR_SCHANUEL_CAT_UL_EVENTUALLY_CONST; EVENTUALLY_AND;
        EVENTUALLY_MONO]];
    ALL_TAC] THEN
  ABBREV_TAC `l = sup {r | eventually (\i. r <= (g:I->real) i) u}` THEN
  STRIP_TAC THEN EXISTS_TAC `l:real` THEN
  REWRITE_TAC[TENDSTO_REAL_EPS_DELTA] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?r. eventually (\i. r <= (g:I->real) i) u /\ l - e < r`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_THEN(ASSUME_TAC o REWRITE_RULE[NOT_EXISTS_THM;
      TAUT `~(p /\ q) <=> p ==> ~q`; REAL_NOT_LT]) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `eventually (\i. (g:I->real) i < l + e / &2) u` ASSUME_TAC THENL
   [FIRST_ASSUM(DISJ_CASES_TAC o SPEC `\i. l + e / &2 <= (g:I->real) i`) THENL
     [ASM_SMT_TAC[];
      ASM_SMT_TAC[EVENTUALLY_MONO]];
    ALL_TAC] THEN
  UNDISCH_TAC `eventually (\i. (g:I->real) i < l + e / &2) u` THEN
  UNDISCH_TAC `eventually (\i. r <= (g:I->real) i) u` THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  ASM_SMT_TAC[EVENTUALLY_MONO]);;

let TR_SCHANUEL_CAT_UL_NEAR_SYMM = prove
 (`!(u:I net) (m:I->A metric) x y.
        (!i. x i IN mspace(m i)) /\ (!i. y i IN mspace(m i)) /\
        tr_schanuel_cat_ul_near u m x y
        ==> tr_schanuel_cat_ul_near u m y x`,
  REWRITE_TAC[tr_schanuel_cat_ul_near] THEN ASM_SMT_TAC[EVENTUALLY_MONO; MDIST_SYM]);;

let TR_SCHANUEL_CAT_UL_NEAR_TRANS = prove
 (`!(u:I net) (m:I->A metric) x y z.
        (!i. x i IN mspace(m i)) /\ (!i. y i IN mspace(m i)) /\
        (!i. z i IN mspace(m i)) /\
        tr_schanuel_cat_ul_near u m x y /\ tr_schanuel_cat_ul_near u m y z
        ==> tr_schanuel_cat_ul_near u m x z`,
  REWRITE_TAC[tr_schanuel_cat_ul_near] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (X_CHOOSE_TAC `c:real`) (X_CHOOSE_TAC `d:real`))))) THEN
  EXISTS_TAC `c + d:real` THEN
  UNDISCH_TAC `eventually (\i. mdist (m i) ((x:I->A) i,y i) <= c) u` THEN
  UNDISCH_TAC `eventually (\i. mdist (m i) ((y:I->A) i,z i) <= d) u` THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  ASM_SMT_TAC[EVENTUALLY_MONO; MDIST_TRIANGLE]);;

let TR_SCHANUEL_CAT_UL_NEAR_OF_LE_TENDSTO = prove
 (`!(u:I net) (m:I->A metric) x y f a.
        (f ---> a) u /\
        eventually (\i. mdist (m i) (x i,y i) <= f i) u
        ==> tr_schanuel_cat_ul_near u m x y`,
  REWRITE_TAC[tr_schanuel_cat_ul_near; TENDSTO_REAL_EPS_DELTA] THEN
  REPEAT STRIP_TAC THEN EXISTS_TAC `a + &1` THEN
  ASM_SMT_TAC[REAL_LT_01; EVENTUALLY_AND; EVENTUALLY_MONO]);;

let TR_SCHANUEL_CAT_UL_NEAR_OF_TENDSTO = prove
 (`!(u:I net) (m:I->A metric) x y a.
        ((\i. mdist (m i) (x i,y i)) ---> a) u
        ==> tr_schanuel_cat_ul_near u m x y`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_SCHANUEL_CAT_UL_NEAR_OF_LE_TENDSTO THEN
  MAP_EVERY EXISTS_TAC [`\i. mdist (m i) ((x:I->A) i,y i)`; `a:real`] THEN
  ASM_REWRITE_TAC[REAL_LE_REFL; EVENTUALLY_TRUE]);;

(* ------------------------------------------------------------------------- *)
(* The pointed ultralimit.                                                   *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_cat_ul_near_pt = new_definition
 `tr_schanuel_cat_ul_near_pt (u:I net) (m:I->A metric) bp x =
        {y | (!i. y i IN mspace(m i)) /\ tr_schanuel_cat_ul_near u m y bp /\
             ((\i. mdist (m i) (x i,y i)) ---> &0) u}`;;

let tr_schanuel_cat_ul = new_definition
 `tr_schanuel_cat_ul (u:I net) (m:I->A metric) bp =
        metric (IMAGE (tr_schanuel_cat_ul_near_pt u m bp)
                      {x | (!i. x i IN mspace(m i)) /\
                           tr_schanuel_cat_ul_near u m x bp},
                (\(a,b). reallim u (\i. mdist (m i) ((@x. x IN a) i,
                                                     (@y. y IN b) i))))`;;

let tr_schanuel_cat_ul_lim = new_definition
 `tr_schanuel_cat_ul_lim (u:I net) (m:I->A metric) bp x a <=>
        (!i. x i IN mspace(m i)) /\ tr_schanuel_cat_ul_near u m x bp /\
        tr_schanuel_cat_ul_near_pt u m bp x = a`;;

let tr_schanuel_cat_ul_rep = new_definition
 `tr_schanuel_cat_ul_rep (u:I net) (m:I->A metric) bp a =
        @x. tr_schanuel_cat_ul_lim u m bp x a`;;

let TR_SCHANUEL_CAT_UL_REALLIM_EQ = prove
 (`!(u:I net) f l. ~trivial_limit u /\ (f ---> l) u ==> reallim u f = l`,
  ASM_SMT_TAC[reallim; REALLIM_UNIQUE]);;

let TR_SCHANUEL_CAT_UL_PT_SELF = prove
 (`!(u:I net) (m:I->A metric) bp x.
        (!i. x i IN mspace(m i)) /\ tr_schanuel_cat_ul_near u m x bp
        ==> x IN tr_schanuel_cat_ul_near_pt u m bp x`,
  ASM_SIMP_TAC[tr_schanuel_cat_ul_near_pt; IN_ELIM_THM; REALLIM_EVENTUALLY; ALWAYS_EVENTUALLY;
    MDIST_REFL]);;

let TR_SCHANUEL_CAT_UL_DIST_SYM_FUN = prove
 (`!(m:I->A metric) x y.
        (!i. x i IN mspace(m i)) /\ (!i. y i IN mspace(m i))
        ==> (\i. mdist (m i) (y i,x i)) = (\i. mdist (m i) (x i,y i))`,
  ASM_SMT_TAC[MDIST_SYM]);;

let TR_SCHANUEL_CAT_UL_NULL_TRANS = prove
 (`!(u:I net) (m:I->A metric) x y z.
        (!i. x i IN mspace(m i)) /\ (!i. y i IN mspace(m i)) /\
        (!i. z i IN mspace(m i)) /\
        ((\i. mdist (m i) (x i,y i)) ---> &0) u /\
        ((\i. mdist (m i) (y i,z i)) ---> &0) u
        ==> ((\i. mdist (m i) (x i,z i)) ---> &0) u`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN
  EXISTS_TAC `\i. mdist (m i) ((x:I->A) i,y i) + mdist (m i) (y i,(z:I->A) i)` THEN
  ASM_SMT_TAC[ALWAYS_EVENTUALLY; MDIST_TRIANGLE; MDIST_POS_LE; REALLIM_ADD]);;

let TR_SCHANUEL_CAT_UL_PT_EQ = prove
 (`!(u:I net) (m:I->A metric) bp x y.
        (!i. x i IN mspace(m i)) /\ tr_schanuel_cat_ul_near u m x bp /\
        (!i. y i IN mspace(m i)) /\ tr_schanuel_cat_ul_near u m y bp
        ==> (tr_schanuel_cat_ul_near_pt u m bp x =
             tr_schanuel_cat_ul_near_pt u m bp y <=>
             ((\i. mdist (m i) (x i,y i)) ---> &0) u)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`u:I net`; `m:I->A metric`; `bp:I->A`; `y:I->A`]
      TR_SCHANUEL_CAT_UL_PT_SELF) THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    SIMP_TAC[tr_schanuel_cat_ul_near_pt; IN_ELIM_THM];
    DISCH_TAC THEN
    REWRITE_TAC[EXTENSION; tr_schanuel_cat_ul_near_pt; IN_ELIM_THM] THEN
    X_GEN_TAC `z:I->A` THEN EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[TR_SCHANUEL_CAT_UL_NULL_TRANS; TR_SCHANUEL_CAT_UL_DIST_SYM_FUN]]);;

let TR_SCHANUEL_CAT_UL_DIST_CONGR = prove
 (`!(u:I net) (m:I->A metric) x x' y y' l.
        (!i. x i IN mspace(m i)) /\ (!i. x' i IN mspace(m i)) /\
        (!i. y i IN mspace(m i)) /\ (!i. y' i IN mspace(m i)) /\
        ((\i. mdist (m i) (x i,x' i)) ---> &0) u /\
        ((\i. mdist (m i) (y i,y' i)) ---> &0) u /\
        ((\i. mdist (m i) (x i,y i)) ---> l) u
        ==> ((\i. mdist (m i) (x' i,y' i)) ---> l) u`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REALLIM_TRANSFORM THEN
  EXISTS_TAC `\i. mdist (m i) ((x:I->A) i,y i)` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN
  EXISTS_TAC `\i. mdist (m i) ((x:I->A) i,x' i) + mdist (m i) ((y:I->A) i,y' i)` THEN
  ASM_SMT_TAC[ALWAYS_EVENTUALLY; MDIST_TRIANGLE; MDIST_SYM; REALLIM_ADD]);;

let TR_SCHANUEL_CAT_UL_DIST_EXISTS = prove
 (`!(u:I net) (m:I->A metric) bp x y.
        tr_schanuel_cat_ul_ultrafilter u /\ (!i. bp i IN mspace(m i)) /\
        (!i. x i IN mspace(m i)) /\ tr_schanuel_cat_ul_near u m x bp /\
        (!i. y i IN mspace(m i)) /\ tr_schanuel_cat_ul_near u m y bp
        ==> ?l. ((\i. mdist (m i) (x i,y i)) ---> l) u`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `tr_schanuel_cat_ul_near u (m:I->A metric) x y` MP_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_CAT_UL_NEAR_TRANS; TR_SCHANUEL_CAT_UL_NEAR_SYMM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[tr_schanuel_cat_ul_near; TR_SCHANUEL_CAT_UL_REALLIM_EXISTS; MDIST_POS_LE]);;

let TR_SCHANUEL_CAT_UL_MDIST_PT = prove
 (`!(u:I net) (m:I->A metric) bp x y l.
        tr_schanuel_cat_ul_ultrafilter u /\ (!i. bp i IN mspace(m i)) /\
        (!i. x i IN mspace(m i)) /\ tr_schanuel_cat_ul_near u m x bp /\
        (!i. y i IN mspace(m i)) /\ tr_schanuel_cat_ul_near u m y bp /\
        ((\i. mdist (m i) (x i,y i)) ---> l) u
        ==> reallim u (\i. mdist (m i)
                        ((@z. z IN tr_schanuel_cat_ul_near_pt u m bp x) i,
                         (@z. z IN tr_schanuel_cat_ul_near_pt u m bp y) i)) = l`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC TR_SCHANUEL_CAT_UL_REALLIM_EQ THEN
  CONJ_TAC THENL [ASM_SMT_TAC[tr_schanuel_cat_ul_ultrafilter]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_CAT_UL_PT_SELF) THEN
  MP_TAC(ISPECL [`u:I net`; `m:I->A metric`; `bp:I->A`; `y:I->A`]
    TR_SCHANUEL_CAT_UL_PT_SELF) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SELECT_RULE o EXISTS
    (`?z. z IN tr_schanuel_cat_ul_near_pt u (m:I->A metric) bp y`,`y:I->A`)) THEN
  DISCH_THEN(fun th -> DISCH_THEN(MP_TAC o SELECT_RULE o EXISTS
    (`?z. z IN tr_schanuel_cat_ul_near_pt u (m:I->A metric) bp x`,`x:I->A`)) THEN
    MP_TAC th) THEN
  SPEC_TAC(`@z. z IN tr_schanuel_cat_ul_near_pt u (m:I->A metric) bp y`,`y':I->A`) THEN
  SPEC_TAC(`@z. z IN tr_schanuel_cat_ul_near_pt u (m:I->A metric) bp x`,`x':I->A`) THEN
  REWRITE_TAC[tr_schanuel_cat_ul_near_pt; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  ASM_MESON_TAC[TR_SCHANUEL_CAT_UL_DIST_CONGR]);;

let TR_SCHANUEL_CAT_UL_CORE = prove
 (`!(u:I net) (m:I->A metric) bp.
        tr_schanuel_cat_ul_ultrafilter u /\ (!i. bp i IN mspace(m i))
        ==> mspace(tr_schanuel_cat_ul u m bp) =
            IMAGE (tr_schanuel_cat_ul_near_pt u m bp)
                  {x | (!i. x i IN mspace(m i)) /\
                       tr_schanuel_cat_ul_near u m x bp} /\
            !x y l. (!i. x i IN mspace(m i)) /\ tr_schanuel_cat_ul_near u m x bp /\
                    (!i. y i IN mspace(m i)) /\ tr_schanuel_cat_ul_near u m y bp /\
                    ((\i. mdist (m i) (x i,y i)) ---> l) u
                    ==> mdist (tr_schanuel_cat_ul u m bp)
                          (tr_schanuel_cat_ul_near_pt u m bp x,
                           tr_schanuel_cat_ul_near_pt u m bp y) = l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~trivial_limit(u:I net)` ASSUME_TAC THENL
   [ASM_MESON_TAC[tr_schanuel_cat_ul_ultrafilter]; ALL_TAC] THEN
  REWRITE_TAC[tr_schanuel_cat_ul] THEN
  W(MP_TAC o PART_MATCH (rand o lhand o lhand o rand) METRIC o
    rand o lhand o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[is_metric_space; IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THEN
    X_GEN_TAC `x:I->A` THEN REPEAT DISCH_TAC THEN
    X_GEN_TAC `y:I->A` THEN REPEAT DISCH_TAC THEN
    MP_TAC(SPEC_ALL TR_SCHANUEL_CAT_UL_DIST_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `l:real`) THEN
    ASM_SIMP_TAC[TR_SCHANUEL_CAT_UL_MDIST_PT] THENL
     [ASM_SMT_TAC[REALLIM_LBOUND; ALWAYS_EVENTUALLY; MDIST_POS_LE];
      ASM_SMT_TAC[TR_SCHANUEL_CAT_UL_PT_EQ; REALLIM_UNIQUE];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC TR_SCHANUEL_CAT_UL_MDIST_PT THEN
      ASM_SIMP_TAC[TR_SCHANUEL_CAT_UL_DIST_SYM_FUN];
      X_GEN_TAC `z:I->A` THEN REPEAT DISCH_TAC THEN
      MP_TAC(ISPECL [`u:I net`; `m:I->A metric`; `bp:I->A`; `x:I->A`; `z:I->A`]
        TR_SCHANUEL_CAT_UL_DIST_EXISTS) THEN
      MP_TAC(ISPECL [`u:I net`; `m:I->A metric`; `bp:I->A`; `y:I->A`; `z:I->A`]
        TR_SCHANUEL_CAT_UL_DIST_EXISTS) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_TAC `l2:real`) THEN DISCH_THEN(X_CHOOSE_TAC `l1:real`) THEN
      MP_TAC(ISPECL [`u:I net`; `m:I->A metric`; `bp:I->A`; `x:I->A`; `z:I->A`;
                     `l1:real`] TR_SCHANUEL_CAT_UL_MDIST_PT) THEN
      MP_TAC(ISPECL [`u:I net`; `m:I->A metric`; `bp:I->A`; `y:I->A`; `z:I->A`;
                     `l2:real`] TR_SCHANUEL_CAT_UL_MDIST_PT) THEN
      ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
      MATCH_MP_TAC(ISPEC `u:I net` REALLIM_LE) THEN
      MAP_EVERY EXISTS_TAC [`\i. mdist (m i) ((x:I->A) i,z i)`;
        `\i. mdist (m i) ((x:I->A) i,y i) + mdist (m i) (y i,(z:I->A) i)`] THEN
      ASM_SIMP_TAC[REALLIM_ADD; ALWAYS_EVENTUALLY; MDIST_TRIANGLE]];
    ASM_SIMP_TAC[TR_SCHANUEL_CAT_UL_MDIST_PT]]);;

let TR_SCHANUEL_CAT_UL_MSPACE = prove
 (`!(u:I net) (m:I->A metric) bp.
        tr_schanuel_cat_ul_ultrafilter u /\ (!i. bp i IN mspace(m i))
        ==> mspace(tr_schanuel_cat_ul u m bp) =
            IMAGE (tr_schanuel_cat_ul_near_pt u m bp)
                  {x | (!i. x i IN mspace(m i)) /\
                       tr_schanuel_cat_ul_near u m x bp}`,
  SIMP_TAC[TR_SCHANUEL_CAT_UL_CORE]);;

let TR_SCHANUEL_CAT_UL_NEAR_LIM_PT = prove
 (`!(u:I net) (m:I->A metric) bp x.
        (!i. x i IN mspace(m i)) /\ tr_schanuel_cat_ul_near u m x bp
        ==> tr_schanuel_cat_ul_lim u m bp x
              (tr_schanuel_cat_ul_near_pt u m bp x)`,
  SIMP_TAC[tr_schanuel_cat_ul_lim]);;

let TR_SCHANUEL_CAT_UL_LIM_BOUNDED = prove
 (`!(u:I net) (m:I->A metric) bp x a.
        tr_schanuel_cat_ul_lim u m bp x a ==> tr_schanuel_cat_ul_near u m x bp`,
  SIMP_TAC[tr_schanuel_cat_ul_lim]);;

let TR_SCHANUEL_CAT_UL_LIM_POINTS = prove
 (`!(u:I net) (m:I->A metric) bp x a.
        tr_schanuel_cat_ul_lim u m bp x a ==> !i. x i IN mspace(m i)`,
  SIMP_TAC[tr_schanuel_cat_ul_lim]);;

let TR_SCHANUEL_CAT_UL_LIM_IN_MSPACE = prove
 (`!(u:I net) (m:I->A metric) bp x a.
        tr_schanuel_cat_ul_ultrafilter u /\ (!i. bp i IN mspace(m i)) /\
        tr_schanuel_cat_ul_lim u m bp x a
        ==> a IN mspace(tr_schanuel_cat_ul u m bp)`,
  ASM_SMT_TAC[tr_schanuel_cat_ul_lim; TR_SCHANUEL_CAT_UL_MSPACE; IN_IMAGE]);;

let TR_SCHANUEL_CAT_UL_LIM_DIST = prove
 (`!(u:I net) (m:I->A metric) bp x y a b.
        tr_schanuel_cat_ul_ultrafilter u /\ (!i. bp i IN mspace(m i)) /\
        tr_schanuel_cat_ul_lim u m bp x a /\ tr_schanuel_cat_ul_lim u m bp y b
        ==> ((\i. mdist (m i) (x i,y i)) --->
             mdist (tr_schanuel_cat_ul u m bp) (a,b)) u`,
  REWRITE_TAC[tr_schanuel_cat_ul_lim] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_CAT_UL_DIST_EXISTS) THEN
  ASM_SMT_TAC[TR_SCHANUEL_CAT_UL_CORE]);;

let TR_SCHANUEL_CAT_UL_EXISTS_LIM = prove
 (`!(u:I net) (m:I->A metric) bp a.
        tr_schanuel_cat_ul_ultrafilter u /\ (!i. bp i IN mspace(m i)) /\
        a IN mspace(tr_schanuel_cat_ul u m bp)
        ==> ?x. tr_schanuel_cat_ul_lim u m bp x a`,
  ASM_SMT_TAC[TR_SCHANUEL_CAT_UL_MSPACE; IN_IMAGE; tr_schanuel_cat_ul_lim]);;

let TR_SCHANUEL_CAT_UL_LIM_REP = prove
 (`!(u:I net) (m:I->A metric) bp a.
        tr_schanuel_cat_ul_ultrafilter u /\ (!i. bp i IN mspace(m i)) /\
        a IN mspace(tr_schanuel_cat_ul u m bp)
        ==> tr_schanuel_cat_ul_lim u m bp (tr_schanuel_cat_ul_rep u m bp a) a`,
  ASM_SMT_TAC[tr_schanuel_cat_ul_rep; TR_SCHANUEL_CAT_UL_EXISTS_LIM]);;

let TR_SCHANUEL_CAT_UL_LIM_EQ_IFF = prove
 (`!(u:I net) (m:I->A metric) bp x y a b.
        tr_schanuel_cat_ul_ultrafilter u /\ (!i. bp i IN mspace(m i)) /\
        tr_schanuel_cat_ul_lim u m bp x a /\ tr_schanuel_cat_ul_lim u m bp y b
        ==> (a = b <=> ((\i. mdist (m i) (x i,y i)) ---> &0) u)`,
  ASM_SMT_TAC[tr_schanuel_cat_ul_lim; TR_SCHANUEL_CAT_UL_PT_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Countable incompleteness and completeness.                                *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_cat_ul_free = new_definition
 `tr_schanuel_cat_ul_free (u:I net) <=>
        ?n:I->num. !k. eventually (\i. k <= n i) u`;;

let TR_SCHANUEL_CAT_UL_DIAGONAL = prove
 (`!(u:I net) (p:num->I->bool).
        tr_schanuel_cat_ul_free u /\ (!n. eventually (\i. p n i) u)
        ==> ?d:I->num. (!k. eventually (\i. k <= d i) u) /\
                       eventually (\i. p (d i) i) u`,
  REWRITE_TAC[tr_schanuel_cat_ul_free] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `n:I->num`) ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!i:I. (p:num->I->bool) 0 i
          ==> ?k. (k <= n i /\ p k i) /\ !j. j <= n i /\ p j i ==> j <= k`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `\k. k <= (n:I->num) i /\ (p:num->I->bool) k i` num_MAX) THEN
    ASM_SMT_TAC[];
    DISCH_THEN(X_CHOOSE_TAC `d:I->num` o
      REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])] THEN
  EXISTS_TAC `d:I->num` THEN CONJ_TAC THENL
   [X_GEN_TAC `k:num` THEN
    MP_TAC(SPEC `k:num` (ASSUME `!k. eventually (\i:I. k <= (n:I->num) i) u`)) THEN
    MP_TAC(SPEC `k:num` (ASSUME `!n. eventually (\i:I. (p:num->I->bool) n i) u`)) THEN
    MP_TAC(SPEC `0` (ASSUME `!n. eventually (\i:I. (p:num->I->bool) n i) u`)) THEN
    REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
    ASM_SMT_TAC[EVENTUALLY_MONO];
    ASM_SMT_TAC[EVENTUALLY_MONO]]);;

let TR_SCHANUEL_CAT_UL_CAUCHY_CONTROLLED = prove
 (`!(mm:B metric) (p:num->B).
        cauchy_in mm p
        ==> ?r. (!j k. j < k ==> r j < r k) /\
                (!j k. j <= k ==> mdist mm (p(r j),p(r k)) < inv(&j + &1))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cauchy_in] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!k. ?N. !n n'. N <= n /\ N <= n' ==> mdist mm ((p:num->B) n,p n') < inv(&k + &1)`
  MP_TAC THENL
   [ASM_SMT_TAC[REAL_LT_INV_EQ];
    REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_TAC `N:num->num`)] THEN
  MP_TAC(ISPECL [`(N:num->num) 0`; `\x k. MAX (x + 1) ((N:num->num)(SUC k))`]
    num_RECURSION) THEN
  REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `r:num->num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `r:num->num` THEN
  SUBGOAL_THEN `!k. (N:num->num) k <= r k` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[LE_REFL] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!j k. j < k ==> (r:num->num) j < r k` ASSUME_TAC THENL
   [MATCH_MP_TAC TRANSITIVE_STEPWISE_LT THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_SMT_TAC[LE_TRANS; LT_IMP_LE]);;

let TR_SCHANUEL_CAT_UL_CONTROLLED_LIMIT = prove
 (`!(u:I net) (m:I->A metric) bp q.
        tr_schanuel_cat_ul_ultrafilter u /\ tr_schanuel_cat_ul_free u /\
        (!i. bp i IN mspace(m i)) /\
        (!k. q k IN mspace(tr_schanuel_cat_ul u m bp)) /\
        (!j k. j <= k ==> mdist (tr_schanuel_cat_ul u m bp) (q j,q k) < inv(&j + &1))
        ==> ?a. limit (mtopology(tr_schanuel_cat_ul u m bp)) q a sequentially`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `R = \k. tr_schanuel_cat_ul_rep u (m:I->A metric) bp ((q:num->(I->A)->bool) k)` THEN
  SUBGOAL_THEN `!k. tr_schanuel_cat_ul_lim u (m:I->A metric) bp ((R:num->I->A) k) ((q:num->(I->A)->bool) k)` ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN ASM_SIMP_TAC[TR_SCHANUEL_CAT_UL_LIM_REP]; ALL_TAC] THEN
  SUBGOAL_THEN `!k i. (R:num->I->A) k i IN mspace(m i)` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_CAT_UL_LIM_POINTS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. eventually (\i. !j. j <= k ==> mdist (m i) ((R:num->I->A) j i,R k i) < inv(&j + &1)) u`
  ASSUME_TAC THENL
   [X_GEN_TAC `k:num` THEN
    MP_TAC(ISPECL [`u:I net`; `\j i. mdist (m i) ((R:num->I->A) j i,R k i) < inv(&j + &1)`; `{j:num | j <= k}`] EVENTUALLY_FORALL) THEN
    REWRITE_TAC[FINITE_NUMSEG_LE; IN_ELIM_THM] THEN
    ANTS_TAC THENL [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN MESON_TAC[LE_0]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`u:I net`; `m:I->A metric`; `bp:I->A`; `(R:num->I->A) j`; `(R:num->I->A) k`; `(q:num->(I->A)->bool) j`; `(q:num->(I->A)->bool) k`] TR_SCHANUEL_CAT_UL_LIM_DIST) THEN
    ASM_REWRITE_TAC[TENDSTO_REAL_EPS_DELTA] THEN
    DISCH_THEN(MP_TAC o SPEC `inv(&j + &1) - mdist (tr_schanuel_cat_ul u m bp) ((q:num->(I->A)->bool) j,q k)`) THEN
    ASM_SMT_TAC[EVENTUALLY_MONO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`u:I net`; `\k i. !j. j <= k ==> mdist (m i) ((R:num->I->A) j i,R k i) < inv(&j + &1)`] TR_SCHANUEL_CAT_UL_DIAGONAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:I->num`
    (CONJUNCTS_THEN2 (LABEL_TAC "dk") ASSUME_TAC)) THEN
  ABBREV_TAC `x = \i. (R:num->I->A) (d i) i` THEN
  SUBGOAL_THEN `!i. (x:I->A) i IN mspace(m i)` ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!j. eventually (\i. mdist (m i) ((R:num->I->A) j i,(x:I->A) i) < inv(&j + &1)) u` ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN
    UNDISCH_TAC `eventually (\i. !j. j <= (d:I->num) i ==> mdist (m i) ((R:num->I->A) j i,R (d i) i) < inv(&j + &1)) u` THEN
    REMOVE_THEN "dk" (MP_TAC o SPEC `j:num`) THEN
    REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
    ASM_SMT_TAC[EVENTUALLY_MONO];
    ALL_TAC] THEN
  SUBGOAL_THEN `tr_schanuel_cat_ul_near u (m:I->A metric) x bp` ASSUME_TAC THENL
   [MATCH_MP_TAC TR_SCHANUEL_CAT_UL_NEAR_TRANS THEN EXISTS_TAC `(R:num->I->A) 0` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC TR_SCHANUEL_CAT_UL_NEAR_SYMM THEN ASM_REWRITE_TAC[tr_schanuel_cat_ul_near] THEN
      EXISTS_TAC `&1` THEN
      ASM_SMT_TAC[EVENTUALLY_MONO];
      ASM_SMT_TAC[TR_SCHANUEL_CAT_UL_LIM_BOUNDED]];
    ALL_TAC] THEN
  EXISTS_TAC `tr_schanuel_cat_ul_near_pt u (m:I->A metric) bp x` THEN
  SUBGOAL_THEN `tr_schanuel_cat_ul_lim u (m:I->A metric) bp x (tr_schanuel_cat_ul_near_pt u m bp x)` ASSUME_TAC THENL
   [MATCH_MP_TAC TR_SCHANUEL_CAT_UL_NEAR_LIM_PT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LIMIT_METRIC] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[TR_SCHANUEL_CAT_UL_LIM_IN_MSPACE]; ALL_TAC] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPEC `e:real` REAL_ARCH_INV) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `N0:num` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `N0:num` THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  TRANS_TAC REAL_LET_TRANS `inv(&k + &1)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC(ISPEC `u:I net` REALLIM_UBOUND) THEN
    EXISTS_TAC `\i. mdist (m i) ((R:num->I->A) k i,(x:I->A) i)` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC(ISPECL [`u:I net`; `m:I->A metric`; `bp:I->A`; `(R:num->I->A) k`; `x:I->A`; `(q:num->(I->A)->bool) k`; `tr_schanuel_cat_ul_near_pt u (m:I->A metric) bp x`] TR_SCHANUEL_CAT_UL_LIM_DIST) THEN ASM_REWRITE_TAC[];
      ASM_SMT_TAC[tr_schanuel_cat_ul_ultrafilter];
      ASM_SMT_TAC[EVENTUALLY_MONO]];
    TRANS_TAC REAL_LET_TRANS `inv(&N0)` THEN ASM_SMT_TAC[REAL_LE_INV2]]);;

let TR_SCHANUEL_CAT_UL_MCOMPLETE = prove
 (`!(u:I net) (m:I->A metric) bp.
        tr_schanuel_cat_ul_ultrafilter u /\ tr_schanuel_cat_ul_free u /\
        (!i. bp i IN mspace(m i))
        ==> mcomplete(tr_schanuel_cat_ul u m bp)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[mcomplete] THEN
  X_GEN_TAC `p:num->(I->A)->bool` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TR_SCHANUEL_CAT_UL_CAUCHY_CONTROLLED) THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num->num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`u:I net`; `m:I->A metric`; `bp:I->A`;
                 `(p:num->(I->A)->bool) o (r:num->num)`]
    TR_SCHANUEL_CAT_UL_CONTROLLED_LIMIT) THEN
  ASM_SMT_TAC[o_THM; cauchy_in; CAUCHY_IN_CONVERGENT_SUBSEQUENCE]);;
