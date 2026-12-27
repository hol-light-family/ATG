(* ========================================================================= *)
(* Rigid approximation of linear observations: the filter                    *)
(* rh_rigid_approx_at_value t of extended reals approaching t (exactly t     *)
(* when t is finite), the rigid approximation filter of a family of          *)
(* observations, and its nontriviality for linear observations of a          *)
(* finite-dimensional space.                                                 *)
(*                                                                           *)
(* Encoding. The extended reals are the type lib_ereal of the shared file    *)
(* Tensor/lib_ereal.ml (lib_ereal_bot, lib_ereal x, lib_ereal_top, order     *)
(* lib_ereal_le, order topology lib_ereal_topology). Filters are nets as in  *)
(* Tensor/lib_nets.ml: f tends to F along l is lib_tendsto f l F,            *)
(* convergence to a point is limit, nontrivial is not trivial_limit, and a   *)
(* filter given by a basis is lib_net_of of the basis. The filter of         *)
(* extended reals approaching t is the net rh_rigid_approx_at_value t        *)
(* (basis: the open neighbourhoods of t intersected with the set of u such   *)
(* that t finite implies u = t); the rigid approximation filter is the net   *)
(* rh_rigid_approx_approx obs t (basis: the finite intersections of          *)
(* preimages of basic sets of the nets rh_rigid_approx_at_value (t i)).      *)
(*                                                                           *)
(* That rh_rigid_approx_at_value t is finer than the neighbourhoods of t is  *)
(* stated in the composed form RH_RIGID_APPROX_LIMIT_OF_TENDSTO_AT_VALUE.    *)
(* In RH_RIGID_APPROX_APPROX_NE_BOT the finite-dimensional real vector space *)
(* is real^N and the linear maps obs i are functions real^N -> real with     *)
(* linear (\y. lift (obs i y)).                                              *)
(*                                                                           *)
(* The binder of the set comprehension in the definition of                  *)
(* rh_rigid_approx_at_value is explicit (u): without it the comprehension    *)
(* would capture the parameter t.                                            *)
(*                                                                           *)
(* Priority: prioritize_real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 16 of the 17 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Multivariate/metric.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Tensor/lib_ereal.ml";;
needs "Tensor/lib_nets.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The filter rh_rigid_approx_at_value t of extended reals approaching t.    *)
(* ------------------------------------------------------------------------- *)

let rh_rigid_approx_at_value = new_definition
 `rh_rigid_approx_at_value (t:lib_ereal) =
    lib_net_of
      {u INTER {s | ~(t = lib_ereal_bot) /\ ~(t = lib_ereal_top) ==> s = t} |
       u | open_in lib_ereal_topology u /\ t IN u}`;;

let RH_RIGID_APPROX_EVENTUALLY_AT_VALUE = prove
 (`!t p. eventually p (rh_rigid_approx_at_value t) <=>
         ?u. open_in lib_ereal_topology u /\ t IN u /\
             !s. s IN u /\ (~(t = lib_ereal_bot) /\ ~(t = lib_ereal_top)
                            ==> s = t)
                 ==> p s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_rigid_approx_at_value] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) LIB_EVENTUALLY_NET_OF o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (X_CHOOSE_THEN `u1:lib_ereal->bool` STRIP_ASSUME_TAC)
      (X_CHOOSE_THEN `u2:lib_ereal->bool` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `u1 INTER u2:lib_ereal->bool` THEN
    ASM_SIMP_TAC[OPEN_IN_INTER; IN_INTER] THEN SET_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC(TAUT `~p /\ (q <=> r) ==> (p \/ q <=> r)`) THEN CONJ_TAC THENL
   [ASM_SMT_TAC[MEMBER_NOT_EMPTY; LIB_EREAL_TOPSPACE;
      OPEN_IN_TOPSPACE];
    REWRITE_TAC[IN_ELIM_THM] THEN EQ_TAC THEN ASM_SMT_TAC[]]);;

let RH_RIGID_APPROX_LIMIT_OF_TENDSTO_AT_VALUE = prove
 (`!(f:A->lib_ereal) l t.
        lib_tendsto f l (rh_rigid_approx_at_value t)
        ==> limit lib_ereal_topology f t l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[lib_tendsto] THEN DISCH_TAC THEN
  REWRITE_TAC[limit; LIB_EREAL_TOPSPACE; IN_UNIV] THEN
  X_GEN_TAC `v:lib_ereal->bool` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `\s:lib_ereal. s IN v`) THEN
  ASM_SMT_TAC[RH_RIGID_APPROX_EVENTUALLY_AT_VALUE]);;

let RH_RIGID_APPROX_EVENTUALLY_EQ = prove
 (`!x. eventually (\u. u = lib_ereal x)
                  (rh_rigid_approx_at_value (lib_ereal x))`,
  ASM_SMT_TAC[RH_RIGID_APPROX_EVENTUALLY_AT_VALUE; LIB_EREAL_TOPSPACE;
    OPEN_IN_TOPSPACE]);;

let RH_RIGID_APPROX_EVENTUALLY_CMP = prove
 (`!t x. eventually
           (\u. (lib_ereal_le u (lib_ereal x) <=>
                 lib_ereal_le t (lib_ereal x)) /\
                (lib_ereal_le (lib_ereal x) u <=>
                 lib_ereal_le (lib_ereal x) t))
           (rh_rigid_approx_at_value t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[RH_RIGID_APPROX_EVENTUALLY_AT_VALUE] THEN
  MP_TAC(SPEC_ALL LIB_EREAL_CASES) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[LIB_EREAL_DISTINCT_ALL] THENL
   [EXISTS_TAC `{s | lib_ereal_lt s (lib_ereal x)}` THEN
    REWRITE_TAC[LIB_EREAL_OPEN_HALFLINES; IN_ELIM_THM; LIB_EREAL_LT] THEN
    MESON_TAC[LIB_EREAL_LE; LIB_EREAL_LT_IMP_LE; LIB_EREAL_NOT_LE];
    EXISTS_TAC `{s | lib_ereal_lt (lib_ereal x) s}` THEN
    REWRITE_TAC[LIB_EREAL_OPEN_HALFLINES; IN_ELIM_THM; LIB_EREAL_LT] THEN
    MESON_TAC[LIB_EREAL_LE; LIB_EREAL_LT_IMP_LE; LIB_EREAL_NOT_LE];
    ASM_SMT_TAC[LIB_EREAL_TOPSPACE; OPEN_IN_TOPSPACE]]);;

(* ------------------------------------------------------------------------- *)
(* The rigid approximation filter and its properties.                        *)
(* ------------------------------------------------------------------------- *)

let rh_rigid_approx_approx = new_definition
 `rh_rigid_approx_approx (obs:I->E->lib_ereal) (t:I->lib_ereal) =
    lib_net_of
      {s | ?ks us. FINITE ks /\
                   (!i. i IN ks
                        ==> us i IN netfilter (rh_rigid_approx_at_value (t i))) /\
                   s = {x | !i. i IN ks ==> obs i x IN us i}}`;;

let RH_RIGID_APPROX_AT_VALUE_NET = prove
 (`!t. ~(netfilter(rh_rigid_approx_at_value t) = {}) /\
       netlimits(rh_rigid_approx_at_value t) = {}`,
  GEN_TAC THEN REWRITE_TAC[rh_rigid_approx_at_value] THEN
  W(fun (_,w) -> MP_TAC(ISPEC (rand(rand(lhand(rand(lhand w))))) LIB_NET_OF)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (X_CHOOSE_THEN `u1:lib_ereal->bool` STRIP_ASSUME_TAC)
      (X_CHOOSE_THEN `u2:lib_ereal->bool` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `u1 INTER u2:lib_ereal->bool` THEN
    ASM_SIMP_TAC[OPEN_IN_INTER; IN_INTER] THEN SET_TAC[];
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  ASM_SMT_TAC[MEMBER_NOT_EMPTY; LIB_EREAL_TOPSPACE;
    OPEN_IN_TOPSPACE]);;

let RH_RIGID_APPROX_APPROX_BASIS = prove
 (`!(obs:I->E->lib_ereal) t s s'.
        s IN {s | ?ks us. FINITE ks /\
                          (!i. i IN ks
                               ==> us i IN
                                   netfilter (rh_rigid_approx_at_value (t i))) /\
                          s = {x | !i. i IN ks ==> obs i x IN us i}} /\
        s' IN {s | ?ks us. FINITE ks /\
                          (!i. i IN ks
                               ==> us i IN
                                   netfilter (rh_rigid_approx_at_value (t i))) /\
                          s = {x | !i. i IN ks ==> obs i x IN us i}}
        ==> s INTER s' IN
            {s | ?ks us. FINITE ks /\
                         (!i. i IN ks
                              ==> us i IN
                                  netfilter (rh_rigid_approx_at_value (t i))) /\
                         s = {x | !i. i IN ks ==> obs i x IN us i}}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `k1:I->bool` (X_CHOOSE_THEN `u1:I->lib_ereal->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))))
   (X_CHOOSE_THEN `k2:I->bool` (X_CHOOSE_THEN `u2:I->lib_ereal->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))))) THEN
  EXISTS_TAC `k1 UNION k2:I->bool` THEN
  EXISTS_TAC `\i:I. if i IN k1 /\ i IN k2 then u1 i INTER u2 i
                    else if i IN k1 then u1 i else (u2 i:lib_ereal->bool)` THEN
  ASM_REWRITE_TAC[FINITE_UNION; IN_UNION] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[NET];
    REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN ASM_SMT_TAC[]]);;

let RH_RIGID_APPROX_EVENTUALLY_APPROX = prove
 (`!(obs:I->E->lib_ereal) t p.
        eventually p (rh_rigid_approx_approx obs t) <=>
        ?ks us. FINITE ks /\
                (!i. i IN ks
                     ==> us i IN netfilter (rh_rigid_approx_at_value (t i))) /\
                (!x. (!i. i IN ks ==> obs i x IN us i) ==> p x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_rigid_approx_approx] THEN
  W(fun (_,w) -> MP_TAC(ISPECL [rand(rand(lhand w)); `p:E->bool`]
                          LIB_EVENTUALLY_NET_OF)) THEN
  REWRITE_TAC[RH_RIGID_APPROX_APPROX_BASIS] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(TAUT `~p /\ (q <=> r) ==> (p \/ q <=> r)`) THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC [`(:E)`; `{}:I->bool`] THEN
    REWRITE_TAC[FINITE_EMPTY; NOT_IN_EMPTY; UNIV_GSPEC];
    REWRITE_TAC[IN_ELIM_THM] THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `s:E->bool` (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `ks:I->bool` (X_CHOOSE_THEN `us:I->lib_ereal->bool`
         STRIP_ASSUME_TAC)) (LABEL_TAC "P"))) THEN
      MAP_EVERY EXISTS_TAC [`ks:I->bool`; `us:I->lib_ereal->bool`] THEN
      ASM_SIMP_TAC[IN_ELIM_THM];
      ASM_SMT_TAC[]]]);;

let RH_RIGID_APPROX_TENDSTO_APPROX = prove
 (`!(f:A->E) l (obs:I->E->lib_ereal) t.
        lib_tendsto f l (rh_rigid_approx_approx obs t) <=>
        !i. lib_tendsto (\x. obs i (f x)) l (rh_rigid_approx_at_value (t i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[lib_tendsto; RH_RIGID_APPROX_EVENTUALLY_APPROX] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN X_GEN_TAC `i:I` THEN X_GEN_TAC `p:lib_ereal->bool` THEN
    DISCH_THEN(MP_TAC o REWRITE_RULE[eventually; RH_RIGID_APPROX_AT_VALUE_NET;
                                     DIFF_EMPTY]) THEN
    DISCH_THEN(X_CHOOSE_THEN `v:lib_ereal->bool` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `\x:E. p((obs:I->E->lib_ereal) i x):bool`) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`{i:I}`; `\j:I. (v:lib_ereal->bool)`] THEN
    ASM_REWRITE_TAC[FINITE_SING; IN_SING] THEN ASM_MESON_TAC[];
    DISCH_TAC THEN X_GEN_TAC `p:E->bool` THEN
    DISCH_THEN(X_CHOOSE_THEN `ks:I->bool` (X_CHOOSE_THEN `us:I->lib_ereal->bool`
      STRIP_ASSUME_TAC)) THEN
    MATCH_MP_TAC EVENTUALLY_MONO THEN
    EXISTS_TAC `\a:A. !i:I. i IN ks ==>
      (obs:I->E->lib_ereal) i ((f:A->E) a) IN (us:I->lib_ereal->bool) i` THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `ks:I->bool = {}` THENL
     [ASM_SMT_TAC[ALWAYS_EVENTUALLY];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:A net`;
      `\i:I a:A. (obs:I->E->lib_ereal) i ((f:A->E) a) IN (us:I->lib_ereal->bool) i`;
                   `ks:I->bool`] EVENTUALLY_FORALL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`i:I`;
      `\z:lib_ereal. z IN (us:I->lib_ereal->bool) i`]) THEN
    ASM_SMT_TAC[eventually]]);;

let RH_RIGID_APPROX_TENDSTO_OBS = prove
 (`!(obs:I->E->lib_ereal) t i.
        lib_tendsto (obs i) (rh_rigid_approx_approx obs t)
                    (rh_rigid_approx_at_value (t i))`,
  ASM_SMT_TAC[RH_RIGID_APPROX_TENDSTO_APPROX; LIB_TENDSTO_ID; ETA_AX]);;

let RH_RIGID_APPROX_ORTHO_PROJ = prove
 (`!(B:real^N->bool) v.
        FINITE B /\ pairwise orthogonal B /\ (!x. x IN B ==> norm x = &1)
        ==> !z. z IN span B ==> z dot vsum B (\b. (b dot v) % b) = z dot v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SPAN_INDUCT THEN
  CONJ_TAC THENL
   [X_GEN_TAC `a:real^N` THEN DISCH_TAC THEN ASM_SIMP_TAC[IN; DOT_RSUM; DOT_RMUL] THEN
    TRANS_TAC EQ_TRANS `sum B (\b:real^N. if b = a then a dot v else &0)` THEN
    ASM_SMT_TAC[SUM_EQ; NORM_EQ_1; pairwise; orthogonal; SUM_DELTA];
    ASM_SMT_TAC[subspace; DOT_LZERO; DOT_LADD; DOT_LMUL]]);;

let RH_RIGID_APPROX_PROJECTION = prove
 (`!(K:I->bool) (w:I->real^N) (c:I->real) (x:A->real^N) l.
        FINITE K /\ ~trivial_limit l /\
        (!i. i IN K ==> ((\j. w i dot x j) ---> c i) l)
        ==> ?y. (!j i. i IN K ==> w i dot y j = c i) /\
                ((\j. y j - x j) --> vec 0) l`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `span(IMAGE (w:I->real^N) K)` ORTHONORMAL_BASIS_SUBSPACE) THEN
  REWRITE_TAC[SUBSPACE_SPAN; HAS_SIZE] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real^N->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `FINITE(IMAGE (w:I->real^N) K)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?U. !b:real^N. b IN B ==> vsum (IMAGE (w:I->real^N) K) (\v. U b v % v) = b`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `b:real^N` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(b:real^N) IN span(IMAGE (w:I->real^N) K)` MP_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[SPAN_FINITE; IN_ELIM_THM];
    ALL_TAC] THEN
  ABBREV_TAC
   `g = \b:real^N. sum (IMAGE (w:I->real^N) K)
                     (\v. U b v * c(@i:I. i IN K /\ w i = v))` THEN
  SUBGOAL_THEN `!b:real^N. b IN B ==> ((\j. b dot (x:A->real^N) j) ---> g b) l`
  ASSUME_TAC THENL
   [X_GEN_TAC `b:real^N` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (RATOR_CONV o LAND_CONV o ABS_CONV o
      LAND_CONV) [GSYM(MATCH_MP th (ASSUME `(b:real^N) IN B`))]) THEN
    ASM_SIMP_TAC[DOT_LSUM; DOT_LMUL] THEN EXPAND_TAC "g" THEN
    MATCH_MP_TAC REALLIM_SUM THEN ASM_REWRITE_TAC[FORALL_IN_IMAGE] THEN
    X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    MATCH_MP_TAC REALLIM_LMUL THEN
    SUBGOAL_THEN `?i'. i' IN K /\ (w:I->real^N) i' = w i` MP_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SELECT_RULE) THEN
    ABBREV_TAC `k = @i':I. i' IN K /\ (w:I->real^N) i' = w i` THEN
    STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `\j. (x:A->real^N) j - vsum B (\b. (b dot x j) % b) +
                  vsum B (\b:real^N. g b % b)` THEN
  SUBGOAL_THEN `!z:real^N. z IN span B
                ==> !v. z dot vsum B (\b. (b dot v) % b) = z dot v`
  ASSUME_TAC THENL
   [MESON_TAC[RH_RIGID_APPROX_ORTHO_PROJ; ASSUME `FINITE(B:real^N->bool)`;
              ASSUME `pairwise orthogonal (B:real^N->bool)`;
              ASSUME `!x:real^N. x IN B ==> norm x = &1`];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `(w:I->real^N) i IN span B` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SPAN_SUPERSET THEN ASM SET_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[DOT_RADD; DOT_RSUB; REAL_SUB_REFL; REAL_ADD_LID] THEN
    MATCH_MP_TAC(ISPEC `l:A net` REALLIM_UNIQUE) THEN
    EXISTS_TAC `\j. (w:I->real^N) i dot vsum B (\b. (b dot (x:A->real^N) j) % b)` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [SIMP_TAC[DOT_RSUM; DOT_RMUL; ASSUME `FINITE(B:real^N->bool)`] THEN
      ASM_SIMP_TAC[REALLIM_SUM; REALLIM_RMUL];
      ASM_SIMP_TAC[]];
    ASM_SIMP_TAC[VECTOR_ARITH `(a - p + q) - a:real^N = q - p`; GSYM VSUM_SUB;
      GSYM VECTOR_SUB_RDISTRIB] THEN
    SUBGOAL_THEN `vec 0:real^N = vsum B (\b:real^N. &0 % b)` SUBST1_TAC THENL
     [REWRITE_TAC[VECTOR_MUL_LZERO; VSUM_0]; ALL_TAC] THEN
    MATCH_MP_TAC LIM_VSUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `b:real^N` THEN DISCH_TAC THEN
    MATCH_MP_TAC LIM_VMUL THEN REWRITE_TAC[GSYM TENDSTO_REAL] THEN
    SUBGOAL_THEN `&0 = (g:real^N->real) b - g b` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REALLIM_SUB THEN ASM_SIMP_TAC[REALLIM_CONST]]);;

let RH_RIGID_APPROX_LINEAR_DOT = prove
 (`!f:real^N->real. linear (\y. lift (f y)) ==> ?w. !y. f y = w dot y`,
  ASM_SMT_TAC[LINEAR_TO_REALS; LIFT_EQ]);;

let RH_RIGID_APPROX_DOT_NULL = prove
 (`!(z:A->real^N) w l. (z --> vec 0) l ==> ((\j. w dot z j) ---> &0) l`,
  ASM_SMT_TAC[TENDSTO_REAL; o_DEF; LIM_LINEAR; LINEAR_LIFT_DOT; DOT_RZERO]);;

let RH_RIGID_APPROX_APPROX_NE_BOT = prove
 (`!(obs:I->real^N->real) (x:A->real^N) l t.
        (!i. linear (\y. lift (obs i y))) /\ ~trivial_limit l /\
        (!i. limit lib_ereal_topology (\j. lib_ereal (obs i (x j))) (t i) l)
        ==> ~trivial_limit
              (rh_rigid_approx_approx (\i y. lib_ereal (obs i y)) t)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lim"))) THEN
  SUBGOAL_THEN `?w:I->real^N. !i y. obs i y = w i dot y`
   (X_CHOOSE_THEN `w:I->real^N` (LABEL_TAC "w")) THENL
   [ASM_SIMP_TAC[GSYM SKOLEM_THM; RH_RIGID_APPROX_LINEAR_DOT];
    ALL_TAC] THEN
  REWRITE_TAC[trivial_limit; RH_RIGID_APPROX_EVENTUALLY_APPROX; NOT_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "us") MP_TAC)) THEN
  REWRITE_TAC[NOT_FORALL_THM] THEN
  ASM_CASES_TAC `ks:I->bool = {}` THENL [ASM_REWRITE_TAC[NOT_IN_EMPTY]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`{i:I | i IN ks /\ ~(t i = lib_ereal_bot) /\ ~(t i = lib_ereal_top)}`;
    `w:I->real^N`; `\i:I. lib_ereal_to_real (t i)`; `x:A->real^N`; `l:A net`]
   RH_RIGID_APPROX_PROJECTION) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT; IN_ELIM_THM] THEN
    X_GEN_TAC `i:I` THEN STRIP_TAC THEN
    MP_TAC(SPEC `(t:I->lib_ereal) i` LIB_EREAL_CASES) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `a:real`) THEN
    REMOVE_THEN "lim" (MP_TAC o SPEC `i:I`) THEN
    ASM_REWRITE_TAC[LIB_EREAL_LIMIT_COE; lib_ereal_to_real];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:A->real^N`
   (CONJUNCTS_THEN2 (LABEL_TAC "eq") (LABEL_TAC "null"))) THEN
  SUBGOAL_THEN
   `eventually (\j. !i:I. i IN ks ==> lib_ereal (obs i ((y:A->real^N) j)) IN us i) l`
  MP_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[EVENTUALLY_HAPPENS]] THEN
  MP_TAC(ISPECL [`l:A net`;
     `\i:I j:A. lib_ereal (obs i ((y:A->real^N) j)) IN us i`; `ks:I->bool`]
     EVENTUALLY_FORALL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  X_GEN_TAC `i:I` THEN DISCH_TAC THEN
  SUBGOAL_THEN `eventually (\s. s IN us (i:I)) (rh_rigid_approx_at_value (t i))`
  MP_TAC THENL
   [ASM_SMT_TAC[eventually];
    ALL_TAC] THEN
  REWRITE_TAC[RH_RIGID_APPROX_EVENTUALLY_AT_VALUE] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:lib_ereal->bool` STRIP_ASSUME_TAC) THEN
  ASM_CASES_TAC `(t:I->lib_ereal) i = lib_ereal_bot \/ t i = lib_ereal_top` THENL
   [MATCH_MP_TAC EVENTUALLY_MONO THEN
    EXISTS_TAC `\j. lib_ereal ((w:I->real^N) i dot (y:A->real^N) j) IN u` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `limit lib_ereal_topology
       (\j. lib_ereal ((w:I->real^N) i dot (y:A->real^N) j)) (t i) l`
    MP_TAC THENL
     [ALL_TAC;
      ASM_SMT_TAC[limit]] THEN
    SUBGOAL_THEN `(\j. lib_ereal ((w:I->real^N) i dot (y:A->real^N) j)) =
                  (\j. lib_ereal_add (lib_ereal (w i dot (x:A->real^N) j))
                                     (lib_ereal (w i dot (y j - x j))))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; lib_ereal_add; DOT_RSUB; LIB_EREAL_INJ] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(t:I->lib_ereal) i = lib_ereal_add (t i) (lib_ereal (&0))`
     (fun th -> GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [th]) THENL
     [REWRITE_TAC[LIB_EREAL_ADD_LID]; ALL_TAC] THEN
    MATCH_MP_TAC LIB_EREAL_LIMIT_ADD THEN REWRITE_TAC[LIB_EREAL_DISTINCT] THEN
    CONJ_TAC THENL
     [USE_THEN "lim" (MP_TAC o SPEC `i:I`) THEN
      USE_THEN "w" (fun th -> REWRITE_TAC[th]);
      ASM_SMT_TAC[LIB_EREAL_LIMIT_COE; RH_RIGID_APPROX_DOT_NULL]];
    ASM_SMT_TAC[LIB_EREAL_CASES; ALWAYS_EVENTUALLY; lib_ereal_to_real]]);;
