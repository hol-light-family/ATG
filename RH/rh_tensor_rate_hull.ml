(* ========================================================================= *)
(* The complete hull of a price (RH_TENSOR_RATE_CROSSING_HULL). Every price  *)
(* embeds isometrically, through a pullback, into a price whose wire         *)
(* distance is the metric of a complete CAT(0) space: finite CAT hulls of    *)
(* geodesic terms on the finite site sets                                    *)
(* (Tensor/tr_schanuel_cube_geodesic.ml, with the geometry laws              *)
(* RH_TENSOR_RATE_CROSSING_GEOMETRY of RH/rh_tensor_rate_no_fork.ml), then a *)
(* pointed metric ultralimit of these hulls (tr_schanuel_cat_ul of           *)
(* Tensor/tr_schanuel_cat_pointed_limit.ml) along an ultrafilter refining    *)
(* the finite site sets and the natural numbers.                             *)
(*                                                                           *)
(* Encoding (Tensor/tr_schanuel_cube_geodesic.ml;                            *)
(* Tensor/tr_schanuel_cat_limit_geometry.ml and                              *)
(* Tensor/tr_schanuel_cat_pointed_limit.ml).                                 *)
(* - A price is p with tr_schanuel_tensor_price_is_price k p, for a field k. *)
(*   The complete CAT(0) space is a metric m with mcomplete m and            *)
(*   tr_schanuel_cat_space m; the wire distance                              *)
(*   tr_schanuel_tensor_price_price_d k r is mdist m on mspace m; f maps the *)
(*   sites into mspace m; tr_schanuel_tensor_price_price_pull k r f = p is   *)
(*   equality of the pulled-back price (a function).                         *)
(* - The space has the fixed type of the construction: the finite hulls are  *)
(*   metrics on sets of terms, (S)tr_schanuel_cube_geodesic_term->bool       *)
(*   (TR_SCHANUEL_CUBE_GEODESIC_REALIZE), indexed by (S->bool)#num (a site   *)
(*   set and a natural number), and the ultralimit is a metric on families   *)
(*   of their points, the type                                               *)
(*   (((S->bool)#num)->((S)tr_schanuel_cube_geodesic_term->bool))->bool.     *)
(* Lemmas: RH_TENSOR_RATE_HULL_APPROX (the hull over a finite nonempty site  *)
(* set: the price is pulled back along a retraction onto the set, so that    *)
(* TR_SCHANUEL_CUBE_GEODESIC_REALIZE applies with a distance bound),         *)
(* RH_TENSOR_RATE_HULL_NET (the ultrafilter refining the finite site sets    *)
(* and the naturals) and RH_TENSOR_RATE_HULL_LIMIT (for metric spaces M i    *)
(* of any type over any index type: the price ultralimit of the pullbacks    *)
(* along chosen representatives, with the sites off the limit space sent to  *)
(* the base family). RH_TENSOR_RATE_CROSSING_HULL applies the last lemma to  *)
(* the hulls of the first along the net of the second.                       *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_tensor_rate_no_fork.ml";;
needs "Tensor/tr_schanuel_cat_limit_geometry.ml";;
needs "Tensor/tr_schanuel_cube_geodesic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_TENSOR_RATE_HULL_APPROX = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) s.
        field k /\ tr_schanuel_tensor_price_is_price k p /\ FINITE s /\ ~(s = {})
        ==> ?(m:(geodesic_term->bool)metric) q
             (f:S->(geodesic_term->bool)).
              tr_schanuel_cat_space m /\ tr_schanuel_tensor_price_is_price k q /\
              (!a. f a IN mspace m) /\
              (!x y. x IN mspace m /\ y IN mspace m
                     ==> tr_schanuel_tensor_price_price_d k q x y = mdist m (x,y)) /\
              (!x. x IN tr_schanuel_tensor_price_obj k /\
                   tr_schanuel_tensor_price_obj_supp k x SUBSET s
                   ==> q (tr_schanuel_tensor_price_obj_map k f x) = p x)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `o0:S` o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
  ABBREV_TAC `ret = \a:S. if a IN s then a else o0` THEN
  SUBGOAL_THEN `!a:S. (ret:S->S) a IN s` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\z:S#S. tr_schanuel_tensor_price_price_d (k:A ring)
                     (p:(S)layout#(idx->A)->real) (FST z) (SND z)`;
                 `(s:S->bool) CROSS s`] UPPER_BOUND_FINITE_SET_REAL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[FINITE_CROSS]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:real`
    (ASSUME_TAC o REWRITE_RULE[FORALL_PAIR_THM; IN_CROSS])) THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `tr_schanuel_tensor_price_price_pull (k:A ring)
                    (p:(S)layout#(idx->A)->real) (ret:S->S)`; `M:real`]
    TR_SCHANUEL_CUBE_GEODESIC_REALIZE) THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_PULL; TR_SCHANUEL_TENSOR_PRICE_PRICE_D_PULL;
               RH_TENSOR_RATE_CROSSING_GEOMETRY] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:(S)layout#(idx->A)` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM TR_SCHANUEL_TENSOR_PRICE_BASIC_PULL_APPLY] THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_PULL_APPLY] THEN
  AP_TERM_TAC THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_CONGR; TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_ID]);;

let RH_TENSOR_RATE_HULL_NET = prove
 (`?u:((S->bool)#num) net.
        lib_ultrafilter u /\
        (!s. FINITE s ==> eventually (\i. FINITE (FST i) /\ s SUBSET FST i) u) /\
        (!N. eventually (\i. N <= SND i) u)`,
  ABBREV_TAC
   `fb = {t | ?s N. FINITE s /\
                    t = {i:(S->bool)#num | FINITE (FST i) /\ s SUBSET FST i /\
                                           N <= SND i}}` THEN
  SUBGOAL_THEN `!s t. s IN fb /\ t IN fb ==> s INTER t IN (fb:((S->bool)#num->bool)->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "fb" THEN REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`s' UNION (s'':S->bool)`; `MAX N N'`] THEN
    ASM_REWRITE_TAC[FINITE_UNION; EXTENSION; IN_INTER; IN_ELIM_THM; UNION_SUBSET;
      ARITH_RULE `MAX a b <= c <=> a <= c /\ b <= c`] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `lib_net_of (fb:((S->bool)#num->bool)->bool)` LIB_ULTRAFILTER_EXISTS) THEN
  ASM_SIMP_TAC[trivial_limit; LIB_EVENTUALLY_NET_OF] THEN ANTS_TAC THENL
   [REWRITE_TAC[DE_MORGAN_THM] THEN CONJ_TAC THENL
     [EXPAND_TAC "fb" THEN REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
      ASM_SMT_TAC[FINITE_EMPTY];
      REWRITE_TAC[NOT_EXISTS_THM] THEN X_GEN_TAC `w:(S->bool)#num->bool` THEN
      EXPAND_TAC "fb" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2
        (X_CHOOSE_THEN `s:S->bool` (X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC))
        (MP_TAC o SPEC `(s:S->bool),(N:num)`)) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; SUBSET_REFL; LE_REFL]];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `u:((S->bool)#num) net` THEN
  REWRITE_TAC[lib_tendsto] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `s:S->bool` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[LIB_EVENTUALLY_NET_OF] THEN DISJ2_TAC THEN
    EXISTS_TAC `{i:(S->bool)#num | FINITE (FST i) /\ s SUBSET FST i /\ 0 <= SND i}` THEN
    EXPAND_TAC "fb" THEN REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC [`s:S->bool`; `0`] THEN ASM_REWRITE_TAC[]; SIMP_TAC[]];
    X_GEN_TAC `N:num` THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[LIB_EVENTUALLY_NET_OF] THEN DISJ2_TAC THEN
    EXISTS_TAC `{i:(S->bool)#num | FINITE (FST i) /\ {} SUBSET FST i /\ N <= SND i}` THEN
    EXPAND_TAC "fb" THEN ASM_SMT_TAC[FINITE_EMPTY]]);;

(* The ultralimit of prices on metric spaces M i along an ultrafilter u, for *)
(* site maps Fm i whose distances and pulled-back prices are eventually      *)
(* those of p: a price on the pointed ultralimit of the M i that pulls back  *)
(* to p.                                                                     *)

let RH_TENSOR_RATE_HULL_LIMIT = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (u:(I)net) (M:I->(X)metric)
    (Q:I->(X)layout#(idx->A)->real) (Fm:I->S->X).
        field k /\ tr_schanuel_tensor_price_is_price k p /\
        lib_ultrafilter u /\ tr_schanuel_cat_ul_free u /\
        (!i. tr_schanuel_cat_space (M i)) /\
        (!i. tr_schanuel_tensor_price_is_price k (Q i)) /\
        (!i a. Fm i a IN mspace (M i)) /\
        (!i x y. x IN mspace (M i) /\ y IN mspace (M i)
                 ==> tr_schanuel_tensor_price_price_d k (Q i) x y = mdist (M i) (x,y)) /\
        (!x. x IN tr_schanuel_tensor_price_obj k
             ==> eventually
                   (\i. Q i (tr_schanuel_tensor_price_obj_map k (Fm i) x) = p x) u) /\
        (!a b. eventually (\i. mdist (M i) (Fm i a,Fm i b) =
                               tr_schanuel_tensor_price_price_d k p a b) u)
        ==> ?(m:((I->X)->bool)metric) r (f:S->(I->X)->bool).
              mcomplete m /\ tr_schanuel_cat_space m /\
              tr_schanuel_tensor_price_is_price k r /\
              (!a b. a IN mspace m /\ b IN mspace m
                     ==> tr_schanuel_tensor_price_price_d k r a b = mdist m (a,b)) /\
              (!a. f a IN mspace m) /\
              tr_schanuel_tensor_price_price_pull k r f = p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `tr_schanuel_cat_ul_ultrafilter (u:(I)net) /\ ~trivial_limit u`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [lib_ultrafilter]) THEN
    SIMP_TAC[tr_schanuel_cat_ul_ultrafilter];
    ALL_TAC] THEN
  ABBREV_TAC `bp = \i:I. (Fm:I->S->X) i ARB` THEN
  SUBGOAL_THEN `!i. bp i IN mspace ((M:I->(X)metric) i)` ASSUME_TAC THENL
   [EXPAND_TAC "bp" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. ((\i. mdist ((M:I->(X)metric) i) (Fm i a,Fm i b)) --->
           tr_schanuel_tensor_price_price_d k (p:(S)layout#(idx->A)->real) a b) u`
  (LABEL_TAC "lim") THENL
   [ASM_SMT_TAC[tendsto_real_def; LIMIT_EVENTUALLY; TOPSPACE_EUCLIDEANREAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:S. tr_schanuel_cat_ul_lim u (M:I->(X)metric) bp (\i. Fm i a)
            (tr_schanuel_cat_ul_near_pt u M bp (\i. Fm i a))`
  (LABEL_TAC "flim") THENL
   [GEN_TAC THEN MATCH_MP_TAC TR_SCHANUEL_CAT_UL_NEAR_LIM_PT THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC TR_SCHANUEL_CAT_UL_NEAR_OF_TENDSTO THEN
    EXISTS_TAC `tr_schanuel_tensor_price_price_d k (p:(S)layout#(idx->A)->real) a ARB` THEN
    EXPAND_TAC "bp" THEN USE_THEN "lim" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  ABBREV_TAC `mU = tr_schanuel_cat_ul u (M:I->(X)metric) bp` THEN
  ABBREV_TAC `fU = \a:S. tr_schanuel_cat_ul_near_pt u (M:I->(X)metric) bp (\i. Fm i a)` THEN
  SUBGOAL_THEN `!a:S. fU a IN mspace (mU:((I->X)->bool)metric)` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_CAT_UL_LIM_IN_MSPACE]; ALL_TAC] THEN
  ABBREV_TAC `base = tr_schanuel_cat_ul_near_pt u (M:I->(X)metric) bp bp` THEN
  ABBREV_TAC `rp = \a. if a IN mspace (mU:((I->X)->bool)metric)
                       then tr_schanuel_cat_ul_rep u (M:I->(X)metric) bp a else bp` THEN
  ABBREV_TAC `ct = \a. if a IN mspace (mU:((I->X)->bool)metric) then a else base` THEN
  SUBGOAL_THEN
   `!a:(I->X)->bool. tr_schanuel_cat_ul_lim u (M:I->(X)metric) bp (rp a) (ct a)`
  (LABEL_TAC "rlim") THENL
   [ASM_SMT_TAC[TR_SCHANUEL_CAT_UL_LIM_REP]; ALL_TAC] THEN
  SUBGOAL_THEN `!(a:(I->X)->bool) i. rp a i IN mspace ((M:I->(X)metric) i)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_CAT_UL_LIM_POINTS]; ALL_TAC] THEN
  ABBREV_TAC `P = \i. tr_schanuel_tensor_price_price_pull k
                        ((Q:I->(X)layout#(idx->A)->real) i) (\a:(I->X)->bool. rp a i)` THEN
  SUBGOAL_THEN
   `!a b. ((\i. tr_schanuel_tensor_price_price_d k
                  ((P:I->((I->X)->bool)layout#(idx->A)->real) i) a b) --->
           mdist (mU:((I->X)->bool)metric) (ct a,ct b)) u`
  (LABEL_TAC "plim") THENL
   [REPEAT GEN_TAC THEN EXPAND_TAC "P" THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_D_PULL] THEN
    EXPAND_TAC "mU" THEN ASM_SIMP_TAC[TR_SCHANUEL_CAT_UL_LIM_DIST; ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `\a b:(I->X)->bool. mdist (mU:((I->X)->bool)metric) (ct a,ct b) + &1`;
                 `P:I->((I->X)->bool)layout#(idx->A)->real`; `u:(I)net`]
    TR_SCHANUEL_TENSOR_PRICE_PRICE_ULTRALIMIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [GEN_TAC THEN EXPAND_TAC "P" THEN
      REWRITE_TAC[tr_schanuel_tensor_price_price; IN_ELIM_THM] THEN
      MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_PRICE_PULL THEN ASM_REWRITE_TAC[];
      ASM_SMT_TAC[TENDSTO_REAL_EPS_DELTA; REAL_LT_01; EVENTUALLY_MONO]];
    DISCH_THEN(X_CHOOSE_THEN `qU:((I->X)->bool)layout#(idx->A)->real` (LABEL_TAC "qlim"))] THEN
  SUBGOAL_THEN
   `tr_schanuel_tensor_price_is_price k (qU:((I->X)->bool)layout#(idx->A)->real)`
  ASSUME_TAC THENL
   [USE_THEN "qlim" (MP_TAC o CONJUNCT1 o REWRITE_RULE[limit]) THEN
    REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_LABELS_TOPSPACE_PRICE;
                tr_schanuel_tensor_price_price; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. a IN mspace (mU:((I->X)->bool)metric) /\ b IN mspace mU
          ==> tr_schanuel_tensor_price_price_d k
                (qU:((I->X)->bool)layout#(idx->A)->real) a b = mdist mU (a,b)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC(ISPEC `u:(I)net` LIMIT_HAUSDORFF_UNIQUE) THEN
    MAP_EVERY EXISTS_TAC
     [`euclideanreal`;
      `\i. tr_schanuel_tensor_price_price_d k
             ((P:I->((I->X)->bool)layout#(idx->A)->real) i) a b`] THEN
    ASM_REWRITE_TAC[HAUSDORFF_SPACE_EUCLIDEANREAL] THEN CONJ_TAC THENL
     [USE_THEN "qlim" (MP_TAC o ISPECL
       [`euclideanreal`;
        `\pr. tr_schanuel_tensor_price_price_d (k:A ring) pr (a:(I->X)->bool) b`] o
        MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ_ALT] CONTINUOUS_MAP_LIMIT)) THEN
      REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_CONTINUOUS_D; o_DEF];
      ASM_SMT_TAC[tendsto_real_def]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`mU:((I->X)->bool)metric`; `qU:((I->X)->bool)layout#(idx->A)->real`;
    `fU:S->(I->X)->bool`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [EXPAND_TAC "mU" THEN MATCH_MP_TAC TR_SCHANUEL_CAT_UL_MCOMPLETE THEN ASM_REWRITE_TAC[];
    EXPAND_TAC "mU" THEN MATCH_MP_TAC TR_SCHANUEL_CAT_UL_SPACE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_PRICE_EXT THEN EXISTS_TAC `k:A ring` THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_PULL;
               TR_SCHANUEL_TENSOR_PRICE_BASIC_PULL_APPLY] THEN
  X_GEN_TAC `x:(S)layout#(idx->A)` THEN DISCH_TAC THEN
  MATCH_MP_TAC(ISPEC `u:(I)net` LIMIT_HAUSDORFF_UNIQUE) THEN
  MAP_EVERY EXISTS_TAC
   [`euclideanreal`;
    `\i. (Q:I->(X)layout#(idx->A)->real) i
           (tr_schanuel_tensor_price_obj_map k (Fm i) (x:(S)layout#(idx->A)))`] THEN
  ASM_REWRITE_TAC[HAUSDORFF_SPACE_EUCLIDEANREAL] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_SMT_TAC[LIMIT_EVENTUALLY; TOPSPACE_EUCLIDEANREAL]] THEN
  USE_THEN "qlim" (MP_TAC o ISPECL
   [`euclideanreal`;
    `\pr:((I->X)->bool)layout#(idx->A)->real.
        pr (tr_schanuel_tensor_price_obj_map k fU (x:(S)layout#(idx->A)))`] o
    MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ_ALT] CONTINUOUS_MAP_LIMIT)) THEN
  REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_CONTINUOUS_EVAL; o_DEF] THEN
  DISCH_THEN(LABEL_TAC "Plim") THEN
  SUBGOAL_THEN
   `!i. (P:I->((I->X)->bool)layout#(idx->A)->real) i
          (tr_schanuel_tensor_price_obj_map k fU (x:(S)layout#(idx->A))) =
        (Q:I->(X)layout#(idx->A)->real) i
          (tr_schanuel_tensor_price_obj_map k (\j. rp (fU j) i) x)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_PULL_APPLY; TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN;
     TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_MAP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `limit euclideanreal
      (\i. (Q:I->(X)layout#(idx->A)->real) i
             (tr_schanuel_tensor_price_obj_map k
                (\j. (rp:((I->X)->bool)->I->X) (fU j) i) (x:(S)layout#(idx->A))) -
           Q i (tr_schanuel_tensor_price_obj_map k (Fm i) x))
      (&0) u`
  (LABEL_TAC "dlim") THENL
   [MATCH_MP_TAC LIMIT_NULL_REAL_COMPARISON THEN
    EXISTS_TAC
     `\i. sum (tr_tensor_layout_supp (FST (x:(S)layout#(idx->A))))
            (\j. tr_schanuel_tensor_price_price_d k ((Q:I->(X)layout#(idx->A)->real) i)
                   ((rp:((I->X)->bool)->I->X) (fU j) i) (Fm i j)) *
          tr_tensor_bits (tr_tensor_layout_fmt (FST x))` THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN
       `&0 = sum (tr_tensor_layout_supp (FST (x:(S)layout#(idx->A)))) (\j:S. &0) *
             tr_tensor_bits (tr_tensor_layout_fmt (FST x))`
      SUBST1_TAC THENL [REWRITE_TAC[SUM_0; REAL_MUL_LZERO]; ALL_TAC] THEN
      MATCH_MP_TAC LIMIT_REAL_RMUL THEN MATCH_MP_TAC LIMIT_SUM THEN
      REWRITE_TAC[TR_TENSOR_LAYOUT_FINITE_SUPP] THEN
      X_GEN_TAC `j:S` THEN DISCH_TAC THEN
      MATCH_MP_TAC LIMIT_TRANSFORM_EVENTUALLY THEN
      EXISTS_TAC `\i. mdist ((M:I->(X)metric) i)
                        ((rp:((I->X)->bool)->I->X) (fU (j:S)) i,Fm i j)` THEN
      ASM_SMT_TAC[ALWAYS_EVENTUALLY; tendsto_real_def; TR_SCHANUEL_CAT_UL_LIM_EQ_IFF];
      MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `i:I` THEN REWRITE_TAC[] THEN
      MAP_EVERY (fun (f,g) -> MP_TAC(ISPECL
        [`k:A ring`; `(Q:I->(X)layout#(idx->A)->real) i`; `x:(S)layout#(idx->A)`;
         `tr_tensor_layout_supp (FST (x:(S)layout#(idx->A)))`; f; g]
        TR_SCHANUEL_TENSOR_PRICE_PRICE_MOVE))
       [`(Fm:I->S->X) i`,`\j:S. (rp:((I->X)->bool)->I->X) (fU j) i`;
        `\j:S. (rp:((I->X)->bool)->I->X) (fU j) i`,`(Fm:I->S->X) i`] THEN
      ASM_SMT_TAC[TR_TENSOR_LAYOUT_FINITE_SUPP; SUM_EQ;
        TR_SCHANUEL_TENSOR_PRICE_PRICE_D_SYMM; TR_SCHANUEL_TENSOR_PRICE_OBJ_REP]];
    ALL_TAC] THEN
  USE_THEN "Plim" (fun th ->
    REMOVE_THEN "dlim" (MP_TAC o MATCH_MP LIMIT_REAL_SUB o CONJ th)) THEN
  ASM_SIMP_TAC[REAL_SUB_RZERO] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN REAL_ARITH_TAC);;

let RH_TENSOR_RATE_CROSSING_HULL = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real).
        field k /\ tr_schanuel_tensor_price_is_price k p
        ==> ?(m:((((S->bool)#num)->(geodesic_term->bool))
                 ->bool) metric)
             (r:((((S->bool)#num)->(geodesic_term->bool))
                 ->bool)layout#(idx->A)->real)
             (f:S->((((S->bool)#num)->(geodesic_term->bool))
                    ->bool)).
              mcomplete m /\ tr_schanuel_cat_space m /\
              tr_schanuel_tensor_price_is_price k r /\
              (!a b. a IN mspace m /\ b IN mspace m
                     ==> tr_schanuel_tensor_price_price_d k r a b = mdist m (a,b)) /\
              (!a. f a IN mspace m) /\
              tr_schanuel_tensor_price_price_pull k r f = p`,
  REPEAT STRIP_TAC THEN
  X_CHOOSE_THEN `u:((S->bool)#num)net`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "fin") ASSUME_TAC))
    RH_TENSOR_RATE_HULL_NET THEN
  SUBGOAL_THEN `!i:(S->bool)#num. FINITE (if FINITE (FST i) then FST i else {})`
  ASSUME_TAC THENL [MESON_TAC[FINITE_EMPTY]; ALL_TAC] THEN
  MP_TAC(GEN `i:(S->bool)#num` (ISPECL
   [`k:A ring`; `p:(S)layout#(idx->A)->real`;
    `(ARB:S) INSERT (if FINITE (FST (i:(S->bool)#num)) then FST i else {})`]
   RH_TENSOR_RATE_HULL_APPROX)) THEN
  ASM_REWRITE_TAC[NOT_INSERT_EMPTY; FINITE_INSERT; SKOLEM_THM] THEN
  DISCH_THEN(LABEL_TAC "hulls") THEN MATCH_MP_TAC RH_TENSOR_RATE_HULL_LIMIT THEN
  EXISTS_TAC `u:((S->bool)#num)net` THEN REMOVE_THEN "hulls" MP_TAC THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  REWRITE_TAC[FORALL_AND_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "d") (LABEL_TAC "e"))))) THEN
  ASM_REWRITE_TAC[tr_schanuel_cat_ul_free] THEN REPEAT CONJ_TAC THENL
   [EXISTS_TAC `SND:(S->bool)#num->num` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `x:(S)layout#(idx->A)` THEN DISCH_TAC THEN
    USE_THEN "fin" (MP_TAC o SPEC `tr_schanuel_tensor_price_obj_supp (k:A ring)
                                     (x:(S)layout#(idx->A))`) THEN
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_FINITE_SUPP; EVENTUALLY_MONO];
    REPEAT GEN_TAC THEN
    USE_THEN "fin" (MP_TAC o SPEC `{a:S,b}`) THEN
    REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; INSERT_SUBSET; EMPTY_SUBSET] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
    X_GEN_TAC `i:(S->bool)#num` THEN BETA_TAC THEN STRIP_TAC THEN
    REMOVE_THEN "d" (fun th -> ASM_SIMP_TAC[GSYM th]) THEN
    ASM_SIMP_TAC[tr_schanuel_tensor_price_price_d; GSYM TR_SCHANUEL_CUBE_GEODESIC_EDGE_MAP;
      RH_TENSOR_RATE_NO_FORK_EDGE_SUPP; IN_INSERT]]);;
