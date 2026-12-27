(* ========================================================================= *)
(* General Haar theory.                                                      *)
(*                                                                           *)
(* Themed sections: coset representatives (LEFT_COSET_REPRESENTATIVES);      *)
(* vector-valued integrals (MEASURE_INTEGRAL_INDICATOR_CONST,                *)
(* MEASURE_INTEGRAL_EQ_ON); Haar measure of left cosets                      *)
(* (HAAR_MEASURE_LEFT_COSET).                                                *)
(*                                                                           *)
(* Needs FLT/measureproduct.ml. The real-valued                              *)
(* MEASURE_REAL_INTEGRAL_INDICATOR_CONST after its vector twin; a fourth     *)
(* section with topology and Haar helpers and the uniqueness theorem         *)
(* LEFT_INVARIANT_MEASURE_HAAR_MULTIPLE (Haar measure is unique up to a      *)
(* constant factor).                                                         *)
(*                                                                           *)
(* A fifth section on the modulus haar_modulus (defined in                   *)
(* FLT/measurespace.ml): HAAR_MODULUS_TWISTED, HAAR_MODULUS,                 *)
(* HAAR_MODULUS_UNIQUE and HAAR_MODULUS_COMPOSE, with the helpers            *)
(* RADON_MEASURE_NULL_BOREL_HULL, PUSHFORWARD_MEASURE_EQ_SELF,               *)
(* LEFT_INVARIANT_MEASURE_PREIMAGE and HAAR_MEASURE_OPEN_FINITE_POS.         *)
(* ========================================================================= *)
(* Pruned for this repository: 30 of the 66 theorems of this file are kept.  *)

needs "FLT/measureintegral.ml";;
needs "FLT/measureproduct.ml";;

(* ------------------------------------------------------------------------- *)
(* Coset representatives.                                                    *)
(* ------------------------------------------------------------------------- *)

let LEFT_COSET_REPRESENTATIVES = prove
 (`!G (H:A->bool).
        H subgroup_of G /\ FINITE {left_coset G x H |x| x IN group_carrier G}
        ==> ?r. 0 < CARD {left_coset G x H |x| x IN group_carrier G} /\
                (!i. i < CARD {left_coset G x H |x| x IN group_carrier G}
                     ==> r i IN group_carrier G) /\
                (!v. v IN group_carrier G
                     ==> ?i. i < CARD {left_coset G x H |x|
                                       x IN group_carrier G} /\
                             group_mul G (group_inv G (r i)) v IN H) /\
                (!i j. i < CARD {left_coset G x H |x| x IN group_carrier G} /\
                       j < CARD {left_coset G x H |x| x IN group_carrier G} /\
                       group_mul G (group_inv G (r i)) (r j) IN H
                       ==> i = j)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `C = {left_coset G x H |x| (x:A) IN group_carrier G}` THEN
  ABBREV_TAC `n = CARD(C:(A->bool)->bool)` THEN
  MP_TAC(ISPECL [`C:(A->bool)->bool`; `n:num`] HAS_SIZE_INDEX) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:num->A->bool`
    (CONJUNCTS_THEN2 (LABEL_TAC "in") (LABEL_TAC "un"))) THEN
  SUBGOAL_THEN
   `!i. (i:num) < n ==> ?x:A. x IN group_carrier G /\ f i = left_coset G x H`
  MP_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "in" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "C" THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num->A` (LABEL_TAC "r") o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  EXISTS_TAC `r:num->A` THEN
  SUBGOAL_THEN `!x:A. x IN group_carrier G ==> left_coset G x H IN C`
  ASSUME_TAC THENL
   [EXPAND_TAC "C" THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[GROUP_ID];
    ASM_SMT_TAC[];
    ASM_SMT_TAC[LEFT_COSET_EQ];
    ASM_SMT_TAC[LEFT_COSET_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* Integrals of indicator-type functions.                                    *)
(* ------------------------------------------------------------------------- *)

let MEASURE_INTEGRAL_INDICATOR_CONST = prove
 (`!m s (c:real^N).
        s IN measure_finite m
        ==> measure_integrable m (\x:A. if x IN s then c else vec 0) /\
            measure_integral m (\x:A. if x IN s then c else vec 0) =
            measure_value m s % c`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `measure_real_integrable m (\x:A. if x IN s then &1 else &0) /\
    measure_real_integral m (\x:A. if x IN s then &1 else &0) =
    measure_value m s`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`m:A measure_space`; `\x:A. (&0:real)`; `s:A->bool`;
                   `&1:real`] MEASURE_REAL_INTEGRAL_POS_STEP) THEN
    ASM_REWRITE_TAC[MEASURE_REAL_INTEGRAL_ZERO; REAL_LE_REFL; REAL_LT_01;
                    REAL_ADD_LID; REAL_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. (\x:A. (if x IN s then c else vec 0:real^N)$i) =
        (\x. c$i * (if x IN s then &1 else &0))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[VEC_COMPONENT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MEASURE_INTEGRAL_EQ_COMPONENTS; MEASURE_REAL_INTEGRAL_LMUL;
    VECTOR_MUL_COMPONENT; measure_integrable; REAL_MUL_AC]);;

let MEASURE_REAL_INTEGRAL_INDICATOR_CONST = prove
 (`!m s (c:real).
        s IN measure_finite m
        ==> measure_real_integrable m (\x:A. if x IN s then c else &0) /\
            measure_real_integral m (\x:A. if x IN s then c else &0) =
            c * measure_value m s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\x:A. (&0:real)`; `s:A->bool`;
                 `&1:real`] MEASURE_REAL_INTEGRAL_POS_STEP) THEN
  ASM_REWRITE_TAC[MEASURE_REAL_INTEGRAL_ZERO; REAL_LE_REFL; REAL_LT_01;
                  REAL_ADD_LID; REAL_MUL_LID] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\x:A. if x IN s then &1 else (&0:real)`;
                 `c:real`] MEASURE_REAL_INTEGRAL_LMUL) THEN
  ASM_REWRITE_TAC[COND_RAND; REAL_MUL_RID; REAL_MUL_RZERO]);;

let MEASURE_INTEGRAL_EQ_ON = prove
 (`!m (f:A->real^N) g.
        (!x. x IN measure_carrier m ==> f x = g x)
        ==> (measure_integrable m f <=> measure_integrable m g) /\
            measure_integral m f = measure_integral m g`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!i. (measure_real_integrable m (\x:A. (f:A->real^N) x$i) <=>
         measure_real_integrable m (\x. (g:A->real^N) x$i)) /\
        measure_real_integral m (\x. f x$i) =
        measure_real_integral m (\x. g x$i)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[MEASURE_REAL_INTEGRAL_EQ_ON];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[measure_integrable; measure_integral]);;

(* ------------------------------------------------------------------------- *)
(* Haar measure of left cosets of an open subgroup.                          *)
(* ------------------------------------------------------------------------- *)

let HAAR_MEASURE_LEFT_COSET = prove
 (`!G (top:A topology) m h a.
        haar_measure G top m /\ h subgroup_of G /\ open_in top h /\
        a IN group_carrier G
        ==> left_coset G a h IN measure_sets m /\
            measure_value m (left_coset G a h) = measure_value m h`,
  REPEAT GEN_TAC THEN REWRITE_TAC[haar_measure] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [left_invariant_measure]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [topological_group])
  THEN CONJ_TAC THENL
   [ASM_SMT_TAC[OPEN_IMP_BOREL_IN; OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES];
    ALL_TAC] THEN
  SUBGOAL_THEN `left_coset G (a:A) h SUBSET group_carrier G` ASSUME_TAC THENL
   [REWRITE_TAC[LEFT_COSET_AS_IMAGE; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[GROUP_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | x IN measure_carrier m /\
         group_mul G a x IN left_coset G a h} = (h:A->bool)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC I [EXTENSION] THEN
    ASM_SMT_TAC[IN_LEFT_COSET; GROUP_MUL; GROUP_MUL_ASSOC;
      GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID];
    ALL_TAC] THEN
  ASM_SMT_TAC[GROUP_MUL; PUSHFORWARD_MEASURE]);;

(* ------------------------------------------------------------------------- *)
(* Uniqueness of Haar measure up to a constant factor.                       *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Topology: right sections of compact sets, Borel superlevel sets and       *)
(* preimages.                                                                *)
(* ------------------------------------------------------------------------- *)

let COMPACT_IN_TOPOLOGICAL_GROUP_RIGHT_SECTION = prove
 (`!G (top:A topology) k x.
        topological_group G top /\ compact_in top k /\ x IN group_carrier G
        ==> {y | y IN group_carrier G /\ group_mul G y x IN k} =
            IMAGE (\z. group_mul G z (group_inv G x)) k /\
            compact_in top {y | y IN group_carrier G /\ group_mul G y x IN k}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_group]) THEN
  SUBGOAL_THEN `(k:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`top:A topology`; `k:A->bool`]
      COMPACT_IN_SUBSET_TOPSPACE) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{y | y IN group_carrier G /\ group_mul G y x IN k} =
    IMAGE (\z. group_mul G z (group_inv G x)) (k:A->bool)`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `y:A` THEN
    ASM_SMT_TAC[IN_IMAGE; GROUP_INV; GROUP_MUL_ASSOC;
      GROUP_MUL_RINV; GROUP_MUL_RID; GROUP_MUL; GROUP_MUL_LINV];
    MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `top:A topology` THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_GROUP_MUL; CONTINUOUS_MAP_ID;
      CONTINUOUS_MAP_CONST; GROUP_INV]]);;

let BOREL_IN_CONTINUOUS_MAP_SUPERLEVEL = prove
 (`!top (top':B topology) (f:A->B) (h:B->real) t.
        continuous_map (top,top') f /\
        borel_in top' {z | z IN topspace top' /\ t < h z}
        ==> borel_in top {x | x IN topspace top /\ t < h(f x)}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`top:A topology`; `top':B topology`; `f:A->B`;
                 `{z | z IN topspace top' /\ t < (h:B->real) z}`]
    BOREL_IN_CONTINUOUS_MAP_PREIMAGE) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[continuous_map]);;

let BOREL_IN_PREIMAGE_BOREL_CLOSED = prove
 (`!top0 (top:A topology) (phi1:B->A) phi2 e k.
        continuous_map (top0,top) phi1 /\ continuous_map (top0,top) phi2 /\
        borel_in top e /\ closed_in top k
        ==> borel_in top0 {z | z IN topspace top0 /\ phi1 z IN e /\
                               phi2 z IN k}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{z | z IN topspace top0 /\ (phi1:B->A) z IN e /\ (phi2:B->A) z IN k} =
    {z | z IN topspace top0 /\ phi1 z IN e} INTER
    {z | z IN topspace top0 /\ phi2 z IN k}`
  SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[BOREL_IN_INTER; BOREL_IN_CONTINUOUS_MAP_PREIMAGE;
    CLOSED_IMP_BOREL_IN]);;

(* ------------------------------------------------------------------------- *)
(* Haar measures: translates, open sets, right sections; the uniqueness      *)
(* theorem.                                                                  *)
(* ------------------------------------------------------------------------- *)

let LEFT_INVARIANT_MEASURE_TRANSLATE = prove
 (`!G (m:A measure_space) a s.
        left_invariant_measure G m /\ a IN group_carrier G /\
        s SUBSET group_carrier G
        ==> (left_coset G a s IN measure_sets m <=> s IN measure_sets m) /\
            (left_coset G a s IN measure_finite m <=>
             s IN measure_finite m) /\
            measure_value m (left_coset G a s) = measure_value m s`,
  MATCH_ACCEPT_TAC PROD_MEASURE_SHEAR_LEFT_TRANSLATE);;

let HAAR_MEASURE_OPEN_POS = prove
 (`!G (top:A topology) (m:A measure_space) u.
        haar_measure G top m /\ open_in top u /\ ~(u = {})
        ==> ~measure_null m u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[haar_measure] THEN STRIP_TAC THEN
  DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [topological_group]) THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `z:A` o
    GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> open_in top (left_coset G (group_mul G g (group_inv G z)) u) /\
            measure_null m (left_coset G (group_mul G g (group_inv G z)) u) /\
            (g:A) IN left_coset G (group_mul G g (group_inv G z)) u`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_MUL; GROUP_INV; OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES;
      LEFT_INVARIANT_MEASURE_TRANSLATE; measure_null; LEFT_COSET_AS_IMAGE;
      IN_IMAGE; GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_RID; OPEN_IN_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k. compact_in top k ==> measure_null m (k:A->bool)`
  ASSUME_TAC THENL
   [X_GEN_TAC `k:A->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [compact_in]) THEN
    DISCH_THEN(MP_TAC o SPEC
     `IMAGE (\g. left_coset G (group_mul G g (group_inv G z)) u)
            (k:A->bool)` o CONJUNCT2) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FORALL_IN_IMAGE; UNIONS_IMAGE; SUBSET; IN_ELIM_THM] THEN
      ASM_SMT_TAC[compact_in];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:(A->bool)->bool` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC MEASURE_NULL_SUBSET THEN EXISTS_TAC `UNIONS v:A->bool` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `!s:A->bool. s IN v ==> measure_null m s` MP_TAC THENL
     [ASM_SMT_TAC[IN_IMAGE; compact_in];
      ALL_TAC] THEN
    UNDISCH_TAC `FINITE (v:(A->bool)->bool)` THEN
    SPEC_TAC(`v:(A->bool)->bool`,`v:(A->bool)->bool`) THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    SIMP_TAC[UNIONS_0; UNIONS_INSERT; MEASURE_NULL_EMPTY; IN_INSERT] THEN
    MESON_TAC[MEASURE_NULL_UNION];
    ALL_TAC] THEN
  ASM_SMT_TAC[OPEN_IN_TOPSPACE; measure_null; MEASURE_VALUE_POS]);;

let LEFT_INVARIANT_MEASURE_REAL_INTEGRAL = prove
 (`!G (m:A measure_space) a h.
        left_invariant_measure G m /\ a IN group_carrier G
        ==> (measure_real_integrable m (\x. h(group_mul G a x)) <=>
             measure_real_integrable m h) /\
            measure_real_integral m (\x. h(group_mul G a x)) =
            measure_real_integral m h`,
  ASM_SMT_TAC[left_invariant_measure; MEASURE_REAL_INTEGRAL_PUSHFORWARD;
    GROUP_MUL; o_DEF]);;

let RADON_MEASURE_RIGHT_SECTION_UPPER_SEMICONTINUOUS = prove
 (`!G (top:A topology) (m:A measure_space) k a.
        topological_group G top /\ radon_measure top m /\ compact_in top k
        ==> open_in top
             {x | x IN group_carrier G /\
                  measure_value m
                   {y | y IN group_carrier G /\ group_mul G y x IN k} < a}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_group]) THEN
  SUBGOAL_THEN `(k:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`top:A topology`; `k:A->bool`]
      COMPACT_IN_SUBSET_TOPSPACE) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [OPEN_IN_SUBOPEN] THEN
  X_GEN_TAC `x0:A` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `k:A->bool`; `x0:A`]
    COMPACT_IN_TOPOLOGICAL_GROUP_RIGHT_SECTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `{y | y IN group_carrier G /\ group_mul G y (x0:A) IN k} IN
    measure_finite m`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o el 3 o CONJUNCTS o
      GEN_REWRITE_RULE I [radon_measure]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`{y | y IN group_carrier G /\ group_mul G y (x0:A) IN k}`;
    `a - measure_value m
           {y | y IN group_carrier G /\ group_mul G y (x0:A) IN k}`] o
    el 4 o CONJUNCTS o GEN_REWRITE_RULE I [radon_measure]) THEN
  ASM_REWRITE_TAC[REAL_SUB_LT; REAL_ARITH `(v:real) + (a - v) = a`] THEN
  DISCH_THEN(X_CHOOSE_THEN `w0:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`top:A topology`; `top:A topology`; `k:A->bool`; `x0:A`;
    `{z | z IN topspace(prod_topology top top) /\
          group_mul G (FST z) (group_inv G (SND z)) IN (w0:A->bool)}`]
    TUBE_LEMMA_LEFT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
      EXISTS_TAC `top:A topology` THEN ASM_SIMP_TAC[CONTINUOUS_MAP_GROUP_MUL;
        CONTINUOUS_MAP_FST; CONTINUOUS_MAP_GROUP_INV; CONTINUOUS_MAP_SND];
      REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_CROSS; IN_SING; IN_ELIM_THM;
                  TOPSPACE_PROD_TOPOLOGY] THEN
      ASM_SMT_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_ASSOC;
        GROUP_MUL_LINV; GROUP_MUL_RID]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A->bool`
   (X_CHOOSE_THEN `v:A->bool` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `v:A->bool` THEN ASM_SIMP_TAC[SUBSET;
    IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[OPEN_IN_SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  TRANS_TAC REAL_LET_TRANS `measure_value m (w0:A->bool)` THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC MEASURE_VALUE_MONO THEN ASM_SIMP_TAC[] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[MEASURE_FINITE_IMP_SETS; radon_measure;
     COMPACT_IN_TOPOLOGICAL_GROUP_RIGHT_SECTION];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `y:A` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(group_mul G y x,x):A#A` o
      REWRITE_RULE[SUBSET]) THEN
    ASM_SMT_TAC[IN_CROSS; GROUP_INV; GROUP_MUL_ASSOC; GROUP_MUL_RINV;
      GROUP_MUL_RID]]);;

let HAAR_MEASURE_RIGHT_SECTION_POS = prove
 (`!G (top:A topology) (m:A measure_space) k u x.
        haar_measure G top m /\ compact_in top k /\ open_in top u /\
        u SUBSET k /\ group_id G IN u /\ x IN group_carrier G
        ==> {y | y IN group_carrier G /\ group_mul G y (x:A) IN k} IN
            measure_finite m /\
            &0 < measure_value m
                  {y | y IN group_carrier G /\ group_mul G y (x:A) IN k}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_group]) THEN
  SUBGOAL_THEN
   `{y | y IN group_carrier G /\ group_mul G y (x:A) IN k} IN measure_finite m`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[radon_measure; COMPACT_IN_TOPOLOGICAL_GROUP_RIGHT_SECTION];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `open_in top {y | y IN group_carrier G /\ group_mul G y (x:A) IN u}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\y:A. group_mul G y x`; `top:A topology`;
                   `top:A topology`; `u:A->bool`]
      OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                 `{y | y IN group_carrier G /\ group_mul G y (x:A) IN u}`]
    HAAR_MEASURE_OPEN_POS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[MEMBER_NOT_EMPTY; GROUP_INV; GROUP_MUL_LINV];
    ALL_TAC] THEN
  REWRITE_TAC[measure_null] THEN
  SUBGOAL_THEN
   `{y | y IN group_carrier G /\ group_mul G y (x:A) IN u} IN measure_sets m /\
    {y | y IN group_carrier G /\ group_mul G y (x:A) IN u} SUBSET
    {y | y IN group_carrier G /\ group_mul G y (x:A) IN k}`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[radon_measure; OPEN_IMP_BOREL_IN];
    ALL_TAC] THEN
  ASM_SMT_TAC[MEASURE_FINITE_SUBSET; MEASURE_VALUE_POS;
    MEASURE_VALUE_MONO]);;

let LEFT_INVARIANT_ITERATED_INTEGRAL_SHEAR = prove
 (`!G (n:A measure_space) (m:A measure_space) (f:A#A->real).
        sigma_finite_measure n /\ sigma_finite_measure m /\
        left_invariant_measure G n /\ measure_carrier m = group_carrier G /\
        measure_measurable (prod_measure n m) (lift o f) /\
        measure_measurable (prod_measure n m)
         (lift o (\z. f(group_mul G (group_inv G (SND z)) (FST z),SND z))) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G
               ==> &0 <= f(x,y)) /\
        (!x. x IN group_carrier G
             ==> measure_real_integrable m (\y. f(x,y))) /\
        measure_real_integrable n
         (\x. measure_real_integral m (\y. f(x,y)))
        ==> measure_real_integral n
             (\x. measure_real_integral m
                   (\y. f(group_mul G (group_inv G y) x,y))) =
            measure_real_integral n
             (\x. measure_real_integral m (\y. f(x,y)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [left_invariant_measure]) THEN
  SUBGOAL_THEN
   `!z:A#A. z IN measure_carrier (prod_measure n m)
            ==> &0 <= (f:A#A->real)
                       (group_mul G (group_inv G (SND z)) (FST z),SND z)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[PROD_MEASURE_CARRIER; IN_CROSS; GROUP_MUL; GROUP_INV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`n:A measure_space`; `m:A measure_space`; `f:A#A->real`]
    PROD_FUBINI_POS) THEN
  MP_TAC(ISPECL [`n:A measure_space`; `m:A measure_space`; `f:A#A->real`]
    PROD_FUBINI_POS_SWAP) THEN
  ASM_SIMP_TAC[PROD_TONELLI; MEASURE_AE_TRIVIAL; FORALL_PAIR_THM;
    PROD_MEASURE_CARRIER; IN_CROSS] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier G
        ==> (measure_real_integrable n
              (\x. (f:A#A->real)(group_mul G (group_inv G y) x,y)) <=>
             measure_real_integrable n (\x. f(x,y))) /\
            measure_real_integral n
              (\x. f(group_mul G (group_inv G y) x,y)) =
            measure_real_integral n (\x. f(x,y))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[LEFT_INVARIANT_MEASURE_REAL_INTEGRAL; GROUP_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(measure_real_integrable m
      (\y. measure_real_integral n
            (\x. (f:A#A->real)(group_mul G (group_inv G y) x,y))) <=>
     measure_real_integrable m
      (\y. measure_real_integral n (\x. f(x,y)))) /\
    measure_real_integral m
      (\y. measure_real_integral n
            (\x. f(group_mul G (group_inv G y) x,y))) =
    measure_real_integral m (\y. measure_real_integral n (\x. f(x,y)))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURE_REAL_INTEGRAL_EQ_ON THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_real_integrable (prod_measure n m)
     (\z. (f:A#A->real)(group_mul G (group_inv G (SND z)) (FST z),SND z))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC PROD_TONELLI_SWAP THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[MEASURE_AE_MONO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`n:A measure_space`; `m:A measure_space`;
    `\z. (f:A#A->real)(group_mul G (group_inv G (SND z)) (FST z),SND z)`]
    PROD_FUBINI_POS) THEN
  MP_TAC(ISPECL [`n:A measure_space`; `m:A measure_space`;
    `\z. (f:A#A->real)(group_mul G (group_inv G (SND z)) (FST z),SND z)`]
    PROD_FUBINI_POS_SWAP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let HAAR_MEASURE_RIGHT_SECTION_INV_LOWER_SEMICONTINUOUS = prove
 (`!G (top:A topology) (m:A measure_space) k u t.
        haar_measure G top m /\ compact_in top k /\ open_in top u /\
        u SUBSET k /\ group_id G IN u
        ==> open_in top
             {x | x IN group_carrier G /\
                  t < inv(measure_value m
                       {y | y IN group_carrier G /\ group_mul G y x IN k})}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_group]) THEN
  ASM_CASES_TAC `(t:real) <= &0` THENL
   [MATCH_MP_TAC(MESON[OPEN_IN_TOPSPACE]
     `!top (s:A->bool). s = topspace top ==> open_in top s`) THEN
    ASM_SMT_TAC[HAAR_MEASURE_RIGHT_SECTION_POS; REAL_LT_INV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                 `k:A->bool`; `inv t:real`]
    RADON_MEASURE_RIGHT_SECTION_UPPER_SEMICONTINUOUS) THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN
  AP_TERM_TAC THEN
  ASM_SMT_TAC[REAL_LT_INV2; REAL_INV_INV; HAAR_MEASURE_RIGHT_SECTION_POS]);;

let LEFT_INVARIANT_MEASURE_SECTION_FORMULA = prove
 (`!G (top:A topology) (m:A measure_space) (n:A measure_space) k d e.
        topological_group G top /\ second_countable top /\
        sigma_finite_measure m /\ sigma_finite_measure n /\
        left_invariant_measure G m /\ left_invariant_measure G n /\
        (!s. borel_in top s ==> s IN measure_sets m) /\
        (!s. borel_in top s ==> s IN measure_sets n) /\
        closed_in top k /\ k IN measure_finite n /\
        (!x. &0 <= d x) /\
        (!x. x IN group_carrier G
             ==> {y | y IN group_carrier G /\ group_mul G y x IN k} IN
                 measure_finite m /\
                 measure_value m
                   {y | y IN group_carrier G /\ group_mul G y x IN k} = d x /\
                 &0 < d x) /\
        (!t. open_in top {x | x IN group_carrier G /\ t < inv(d x)}) /\
        borel_in top e /\ e IN measure_finite n
        ==> measure_value n e =
            measure_value n k *
            measure_real_integral m
             (\y. if group_inv G y IN e then inv(d(group_inv G y)) else &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_group]) THEN
  SUBGOAL_THEN `measure_carrier m = group_carrier G /\
                measure_carrier n = group_carrier (G:A group)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM(MATCH_ACCEPT_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [left_invariant_measure]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier G /\ y IN group_carrier G
          ==> group_mul G (group_inv G y) x IN group_carrier G /\
              group_mul G y (group_mul G (group_inv G y) x) = x /\
              group_inv G (group_mul G (group_inv G x) y) =
              group_mul G (group_inv G y) (x:A)`
  ASSUME_TAC THENL
   [SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_ASSOC; GROUP_MUL_RINV;
             GROUP_MUL_LID; GROUP_INV_MUL; GROUP_INV_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. borel_in (prod_topology top top) s
        ==> s IN measure_sets (prod_measure n m:(A#A)measure_space)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BOREL_IN_PROD_MEASURE_SETS; OPEN_IMP_BOREL_IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (prod_topology top top,top)
      (\z:A#A. group_mul G (SND z) (FST z)) /\
    continuous_map (prod_topology top top,top)
      (\z:A#A. group_mul G (group_inv G (SND z)) (FST z))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CONTINUOUS_MAP_GROUP_MUL; CONTINUOUS_MAP_GROUP_INV;
      CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND];
    ALL_TAC] THEN
  ABBREV_TAC
   `r = measure_real_integral m
         (\y:A. if group_inv G y IN e then inv(d(group_inv G y))
               else &0)` THEN
  ABBREV_TAC
   `w = {z:A#A | z IN topspace(prod_topology top top) /\ FST z IN e /\
                 group_mul G (SND z) (FST z) IN k}` THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier G /\ y IN group_carrier G
          ==> ((x,y) IN w <=> x IN e /\ group_mul G y (x:A) IN k)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "w" THEN
    ASM_SIMP_TAC[IN_ELIM_THM; TOPSPACE_PROD_TOPOLOGY; IN_CROSS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G
        ==> measure_real_integrable m
              (\y:A. if (x,y) IN w then inv(d x) else &0) /\
            measure_real_integral m
              (\y:A. if (x,y) IN w then inv(d(x:A)) else &0) =
            (if x IN e then &1 else &0)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[MEASURE_REAL_INTEGRAL_EQ_ON;
     MEASURE_REAL_INTEGRAL_INDICATOR_CONST; MEASURE_REAL_INTEGRAL_ZERO_ON;
       REAL_MUL_LINV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G
        ==> measure_real_integral m
             (\y. if (group_mul G (group_inv G y) x,y) IN w
                  then inv(d(group_mul G (group_inv G y) x)) else &0) =
            (if (x:A) IN k then r else &0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(x:A) IN k` THEN ASM_REWRITE_TAC[] THENL
     [MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `group_inv G x:A`;
        `\y. if group_inv G y IN e then inv(d(group_inv G y:A)) else &0`]
        LEFT_INVARIANT_MEASURE_REAL_INTEGRAL) THEN
      ASM_SIMP_TAC[GROUP_INV] THEN
      ASM_SMT_TAC[MEASURE_REAL_INTEGRAL_EQ_ON];
      ASM_SMT_TAC[MEASURE_REAL_INTEGRAL_ZERO_ON]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_measurable (prod_measure n m)
     (lift o (\z:A#A. if z IN w then inv(d(FST z)) else &0))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURE_MEASURABLE_BOREL_CASES THEN
    EXISTS_TAC `prod_topology top top:(A#A)topology` THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[PROD_MEASURE_CARRIER; TOPSPACE_PROD_TOPOLOGY];
      ASM_REWRITE_TAC[];
      EXPAND_TAC "w" THEN MATCH_MP_TAC BOREL_IN_PREIMAGE_BOREL_CLOSED THEN
      EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[CONTINUOUS_MAP_FST];
      X_GEN_TAC `t:real` THEN
      MP_TAC(ISPECL [`prod_topology top top:(A#A)topology`; `top:A topology`;
        `FST:A#A->A`; `\x:A. inv(d x:real)`; `t:real`]
        BOREL_IN_CONTINUOUS_MAP_SUPERLEVEL) THEN
      ASM_SIMP_TAC[CONTINUOUS_MAP_FST; OPEN_IMP_BOREL_IN]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_measurable (prod_measure n m)
     (lift o (\z:A#A.
        if (group_mul G (group_inv G (SND z)) (FST z),SND z) IN w
                      then inv(d(group_mul G (group_inv G (SND z)) (FST z)))
                      else &0))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURE_MEASURABLE_EQ_ON THEN
    EXISTS_TAC
     `lift o (\z:A#A. if z IN {z | z IN topspace(prod_topology top top) /\
                                  group_mul G (group_inv G (SND z)) (FST z)
                                  IN e /\ FST z IN k}
                      then inv(d(group_mul G (group_inv G (SND z)) (FST z)))
                      else &0)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_MEASURABLE_BOREL_CASES THEN
      EXISTS_TAC `prod_topology top top:(A#A)topology` THEN
      REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[PROD_MEASURE_CARRIER; TOPSPACE_PROD_TOPOLOGY];
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC BOREL_IN_PREIMAGE_BOREL_CLOSED THEN
        EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[CONTINUOUS_MAP_FST];
        X_GEN_TAC `t:real` THEN
        MP_TAC(ISPECL [`prod_topology top top:(A#A)topology`;
          `top:A topology`;
          `\z:A#A. group_mul G (group_inv G (SND z)) (FST z)`;
          `\x:A. inv(d x:real)`; `t:real`]
          BOREL_IN_CONTINUOUS_MAP_SUPERLEVEL) THEN
        ASM_SIMP_TAC[OPEN_IMP_BOREL_IN]];
      ASM_SMT_TAC[PROD_MEASURE_CARRIER; IN_CROSS; o_THM;
        TOPSPACE_PROD_TOPOLOGY]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_real_integrable n
     (\x. measure_real_integral m
           (\y:A. if (x,y) IN w then inv(d(x:A)) else &0)) /\
    measure_real_integral n
     (\x. measure_real_integral m
           (\y:A. if (x,y) IN w then inv(d(x:A)) else &0)) =
    measure_value n e`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`n:A measure_space`;
      `\x. measure_real_integral m
            (\y:A. if (x,y) IN w then inv(d(x:A)) else &0)`;
      `\x:A. if x IN e then &1 else (&0:real)`]
     MEASURE_REAL_INTEGRAL_EQ_ON) THEN
    ASM_SMT_TAC[MEASURE_REAL_INTEGRAL_INDICATOR_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_real_integral n
     (\x. measure_real_integral m
           (\y. if (group_mul G (group_inv G y) x,y) IN w
                then inv(d(group_mul G (group_inv G y) x)) else &0)) =
    r * measure_value n (k:A->bool)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[MEASURE_REAL_INTEGRAL_EQ_ON;
     MEASURE_REAL_INTEGRAL_INDICATOR_CONST];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `n:A measure_space`; `m:A measure_space`;
    `\z:A#A. if z IN w then inv(d(FST z)) else &0`]
    LEFT_INVARIANT_ITERATED_INTEGRAL_SHEAR) THEN
  REWRITE_TAC[] THEN ASM_SMT_TAC[REAL_LE_INV_EQ]);;

let LEFT_INVARIANT_MEASURE_HAAR_MULTIPLE = prove
 (`!(G:A group) (top:A topology) (m:A measure_space) (m':A measure_space).
        haar_measure G top m /\ second_countable top /\
        left_invariant_measure G m' /\
        (!s. borel_in top s ==> s IN measure_sets m') /\
        (!k. compact_in top k ==> k IN measure_finite m')
        ==> ?c. &0 <= c /\
                !s. borel_in top s
                    ==> (s IN measure_finite m' <=>
                         c = &0 \/ s IN measure_finite m) /\
                        measure_value m' s = c * measure_value m s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_group]) THEN
  FIRST_ASSUM(MP_TAC o SPEC `group_id G:A` o
    GEN_REWRITE_RULE I [locally_compact_space]) THEN
  ASM_REWRITE_TAC[GROUP_ID] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A->bool` (X_CHOOSE_THEN `k:A->bool`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `measure_carrier m = group_carrier G /\
                measure_carrier m' = group_carrier (G:A group)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM(MATCH_ACCEPT_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [left_invariant_measure]);
    ALL_TAC] THEN
  SUBGOAL_THEN `(!s. borel_in top s ==> s IN measure_sets m) /\
                (!c. compact_in top c
                    ==> c IN measure_finite (m:A measure_space))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[radon_measure];
    ALL_TAC] THEN
  SUBGOAL_THEN `sigma_finite_measure (m:A measure_space) /\
                sigma_finite_measure (m':A measure_space)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SIGMA_FINITE_COMPACTS_FINITE THEN
    EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN group_carrier G
          ==> {y | y IN group_carrier G /\ group_mul G y x IN k} IN
              measure_finite m /\
              &0 < measure_value m
                    {y | y IN group_carrier G /\ group_mul G y x IN k}`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[HAAR_MEASURE_RIGHT_SECTION_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. open_in top
         {x | x IN group_carrier G /\
              t < inv(measure_value m
                   {y | y IN group_carrier G /\ group_mul G y (x:A) IN k})}`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[HAAR_MEASURE_RIGHT_SECTION_INV_LOWER_SEMICONTINUOUS];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < measure_value m (k:A->bool)` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `{y | y IN group_carrier G /\ group_mul G y (group_id G) IN k} =
      (k:A->bool)`
    (fun th -> FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[th] o
                 SPEC `group_id G:A`)) THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `y:A` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_CASES_TAC `(y:A) IN group_carrier G` THEN
      ASM_SIMP_TAC[GROUP_MUL_RID] THEN
      ASM_SMT_TAC[COMPACT_IN_SUBSET_TOPSPACE; SUBSET];
      ASM_SIMP_TAC[GROUP_ID]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. borel_in top e /\ e IN measure_finite m' /\ e IN measure_finite m
        ==> measure_value m' e =
            measure_value m' k / measure_value m k *
            measure_value m (e:A->bool)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MAP_EVERY (fun n -> MP_TAC(ISPECL
     [`G:A group`; `top:A topology`; `m:A measure_space`; n; `k:A->bool`;
      `\x:A. measure_value m {y | y IN group_carrier G /\
                                  group_mul G y x IN k}`; `e:A->bool`]
      LEFT_INVARIANT_MEASURE_SECTION_FORMULA))
     [`m':A measure_space`; `m:A measure_space`] THEN
    REWRITE_TAC[] THEN
    ASM_SIMP_TAC[COMPACT_IN_IMP_CLOSED_IN; MEASURE_VALUE_POS] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC(REAL_FIELD `&0 < b ==> a * r = a / b * (b * r)`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`top:A topology`; `topspace top:A->bool`]
    OPEN_IN_COMPACT_EXHAUSTION) THEN
  REWRITE_TAC[OPEN_IN_TOPSPACE] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num->A->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `measure_value m' k / measure_value m (k:A->bool)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[MEASURE_VALUE_POS];
    ALL_TAC] THEN
  X_GEN_TAC `s:A->bool` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BOREL_IN_SUBSET_TOPSPACE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`m':A measure_space`; `m:A measure_space`;
    `\j:num. (s:A->bool) INTER q j`;
    `measure_value m' k / measure_value m (k:A->bool)`]
    MEASURE_SCALE_INCREASING_UNIONS) THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `UNIONS {(s:A->bool) INTER q j | j IN (:num)} = s`
  SUBST1_TAC THENL
   [UNDISCH_TAC `UNIONS {(q:num->A->bool) n | n IN (:num)} =
                 group_carrier G` THEN
    UNDISCH_TAC `(s:A->bool) SUBSET group_carrier G` THEN SET_TAC[];
    ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[MEASURE_VALUE_POS];
    X_GEN_TAC `j:num` THEN
    SUBGOAL_THEN `borel_in top ((s:A->bool) INTER (q:num->A->bool) j)`
      ASSUME_TAC THENL
     [MATCH_MP_TAC BOREL_IN_INTER THEN
      ASM_SIMP_TAC[CLOSED_IMP_BOREL_IN; COMPACT_IN_IMP_CLOSED_IN];
      ALL_TAC] THEN
    SUBGOAL_THEN `(s:A->bool) INTER (q:num->A->bool) j IN measure_finite m' /\
                  s INTER q j IN measure_finite m` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
      EXISTS_TAC `(q:num->A->bool) j` THEN ASM_SIMP_TAC[INTER_SUBSET];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    GEN_TAC THEN
    MATCH_MP_TAC(SET_RULE
     `t SUBSET u ==> (s:A->bool) INTER t SUBSET s INTER u`) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The modulus of a topological group automorphism: haar_modulus scales      *)
(* Haar measure.                                                             *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Measure helpers: pushforwards equal to the measure, left invariance by    *)
(* preimages, Borel hulls of null sets; Haar measure of open sets.           *)
(* ------------------------------------------------------------------------- *)

let RADON_MEASURE_NULL_BOREL_HULL = prove
 (`!top (m:A measure_space) n.
     radon_measure top m /\ measure_null m n
     ==> ?b. borel_in top b /\ n SUBSET b /\ measure_null m b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [measure_null]) THEN
  SUBGOAL_THEN
   `!k. ?u. open_in top u /\ (n:A->bool) SUBSET u /\
            u IN measure_finite m /\ measure_value m u < inv(&k + &1)`
  MP_TAC THENL
   [ASM_SMT_TAC[radon_measure; REAL_LT_INV_EQ];
    REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `u:num->A->bool` THEN STRIP_TAC] THEN
  EXISTS_TAC `INTERS (IMAGE (u:num->A->bool) (:num))` THEN
  SUBGOAL_THEN `borel_in top (INTERS (IMAGE (u:num->A->bool) (:num)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[BOREL_IN_INTERS; COUNTABLE_IMAGE; NUM_COUNTABLE;
      IMAGE_EQ_EMPTY; UNIV_NOT_EMPTY; FORALL_IN_IMAGE; OPEN_IMP_BOREL_IN];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[SUBSET_INTERS; FORALL_IN_IMAGE] THEN
  SUBGOAL_THEN `INTERS (IMAGE (u:num->A->bool) (:num)) IN measure_finite m`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
    EXISTS_TAC `(u:num->A->bool) 0` THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o el 1 o CONJUNCTS o
        GEN_REWRITE_RULE I [radon_measure]) THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[SUBSET; INTERS_IMAGE; IN_ELIM_THM; IN_UNIV]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[measure_null] THEN
  SUBGOAL_THEN
   `!x:real. &0 <= x /\ (!k. x <= inv(&k + &1)) ==> x = &0`
  MATCH_MP_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[GSYM REAL_LE_ANTISYM;
      GSYM REAL_NOT_LT] THEN
    DISCH_THEN(X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [REAL_ARCH_INV]) THEN
    ASM_SMT_TAC[REAL_LE_INV2; REAL_OF_NUM_LT; LE_1];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MEASURE_VALUE_POS] THEN X_GEN_TAC `k:num` THEN
  TRANS_TAC REAL_LE_TRANS `measure_value m ((u:num->A->bool) k)` THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; MEASURE_VALUE_MONO; MEASURE_FINITE_IMP_SETS;
    SUBSET; INTERS_IMAGE; IN_ELIM_THM; IN_UNIV]);;

let PUSHFORWARD_MEASURE_EQ_SELF = prove
 (`!(m:A measure_space) (f:A->A) (u:A->bool).
     measure_carrier m = u /\
     (!x. x IN u ==> f x IN u)
     ==> (pushforward_measure f u m = m <=>
          !t. t SUBSET u
              ==> ({x | x IN u /\ f x IN t}
                   IN measure_sets m <=> t IN measure_sets m) /\
                  ({x | x IN u /\ f x IN t}
                   IN measure_finite m <=> t IN measure_finite m) /\
                  measure_value m {x | x IN u /\ f x IN t} =
                  measure_value m t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A->A`; `u:A->bool`;
                 `m:A measure_space`] PUSHFORWARD_MEASURE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN EQ_TAC THENL
   [DISCH_THEN(fun th ->
      X_GEN_TAC `t:A->bool` THEN DISCH_TAC THEN
      let inn = `(IN) (t:A->bool)` in
      MP_TAC(CONJ
       (AP_TERM inn
         (AP_TERM `measure_sets:A measure_space->(A->bool)->bool` th))
       (CONJ
        (AP_TERM inn
          (AP_TERM `measure_finite:A measure_space->(A->bool)->bool` th))
        (AP_THM
          (AP_TERM `measure_value:A measure_space->(A->bool)->real` th)
          `t:A->bool`)))) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    DISCH_TAC THEN MATCH_MP_TAC MEASURE_SPACE_EQ THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN
     ASM_SMT_TAC[MEASURE_SETS_SUBSET_CARRIER];
      GEN_REWRITE_TAC I [EXTENSION] THEN
      ASM_SMT_TAC[MEASURE_FINITE_SUBSET_CARRIER];
      ASM_SMT_TAC[MEASURE_VALUE_NOT_FINITE;
        MEASURE_FINITE_SUBSET_CARRIER]]]);;

let LEFT_INVARIANT_MEASURE_PREIMAGE = prove
 (`!G (m:A measure_space).
     left_invariant_measure G m <=>
     measure_carrier m = group_carrier G /\
     (!a t. a IN group_carrier G /\ t SUBSET group_carrier G
            ==> ({x | x IN group_carrier G /\ group_mul G a x IN t}
                 IN measure_sets m <=> t IN measure_sets m) /\
                ({x | x IN group_carrier G /\ group_mul G a x IN t}
                 IN measure_finite m <=> t IN measure_finite m) /\
                measure_value m
                  {x | x IN group_carrier G /\ group_mul G a x IN t} =
                measure_value m t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[left_invariant_measure] THEN
  ASM_CASES_TAC `measure_carrier (m:A measure_space) = group_carrier G` THEN
  ASM_SIMP_TAC[RIGHT_IMP_FORALL_THM; IMP_IMP; PUSHFORWARD_MEASURE_EQ_SELF;
    GROUP_MUL]);;

let HAAR_MEASURE_OPEN_FINITE_POS = prove
 (`!G top (m:A measure_space).
     haar_measure G top m
     ==> ?u. open_in top u /\ u IN measure_finite m /\
             &0 < measure_value m u`,
  ASM_SMT_TAC[haar_measure; topological_group; locally_compact_space; GROUP_ID;
    MEASURE_FINITE_SUBSET; radon_measure; OPEN_IMP_BOREL_IN;
    HAAR_MEASURE_OPEN_POS; measure_null; MEASURE_VALUE_POS]);;

let HAAR_MODULUS_TWISTED_HAAR_MEASURE_TWISTED_IMAGE_BOREL = prove
 (`!G top (m:A measure_space) (f:A->A) (psi:A->A).
     haar_measure G top m /\ second_countable top /\
     homeomorphic_map (top,top) f /\
     (!a. a IN group_carrier G ==> psi a IN group_carrier G) /\
     (!a x. a IN group_carrier G /\ x IN group_carrier G
            ==> f(group_mul G a x) = group_mul G (psi a) (f x))
     ==> ?c. &0 < c /\
             !s. borel_in top s
                 ==> (IMAGE f s IN measure_finite m <=>
                      s IN measure_finite m) /\
                     measure_value m (IMAGE f s) = c * measure_value m s`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `g:A->A` MP_TAC o
    GEN_REWRITE_RULE I [HOMEOMORPHIC_MAP_MAPS]) THEN
  REWRITE_TAC[homeomorphic_maps] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_group]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
  FIRST_X_ASSUM(let tm = `topspace top = group_carrier (G:A group)` in fun th ->
    if concl th = tm
    then RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th
    else NO_TAC) THEN
  SUBGOAL_THEN
   `!x:A. x IN group_carrier G
          ==> f x IN group_carrier G /\ g x IN group_carrier G /\
              g(f x) = x /\ f(g x) = x`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`top:A topology`; `top:A topology`; `f:A->A`]
      CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE) THEN
    MP_TAC(ISPECL [`top:A topology`; `top:A topology`; `g:A->A`]
      CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE) THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t SUBSET group_carrier G
        ==> {x | x IN group_carrier G /\ (g:A->A) x IN t} = IMAGE f t`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
    ASM_SMT_TAC[IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a t. a IN group_carrier G /\ t SUBSET group_carrier G
          ==> IMAGE (f:A->A)
                {x | x IN group_carrier G /\ group_mul G a x IN t} =
              {y | y IN group_carrier G /\
                   group_mul G (psi a) y IN IMAGE f t}`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
    X_GEN_TAC `y:A` THEN REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
    ASM_SMT_TAC[GROUP_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`g:A->A`; `group_carrier G:A->bool`; `m:A measure_space`]
    PUSHFORWARD_MEASURE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `m1 = pushforward_measure (g:A->A) (group_carrier G) m` THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1 th) THEN
    SUBGOAL_THEN
     `!t. t SUBSET group_carrier G
          ==> (t IN measure_sets m1 <=> IMAGE (f:A->A) t IN measure_sets m) /\
              (t IN measure_finite m1 <=> IMAGE f t IN measure_finite m) /\
              measure_value m1 t = measure_value m (IMAGE f t)`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[th; IN_ELIM_THM];
      ALL_TAC]) THEN
  SUBGOAL_THEN
   `!s. borel_in top s
        ==> s SUBSET group_carrier G /\
            borel_in top (IMAGE (f:A->A) s)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BOREL_IN_SUBSET_TOPSPACE; BOREL_IN_HOMEOMORPHIC_MAP_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                 `m1:A measure_space`]
    LEFT_INVARIANT_MEASURE_HAAR_MULTIPLE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[LEFT_INVARIANT_MEASURE_PREIMAGE] THEN REPEAT CONJ_TAC
     THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `{x | x IN group_carrier G /\ group_mul G a x IN t} SUBSET
        group_carrier (G:A group)`
      ASSUME_TAC THENL [SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN
      MP_TAC(SPEC_ALL LEFT_INVARIANT_MEASURE_PREIMAGE) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`(psi:A->A) a`; `IMAGE (f:A->A) t`]) THEN
      ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
      ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[];
      X_GEN_TAC `s:A->bool` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
      ASM_SMT_TAC[COMPACT_IN_SUBSET_TOPSPACE; IMAGE_COMPACT_IN]];
    ALL_TAC] THEN
  ASM_SMT_TAC[HOMEOMORPHIC_IMP_SURJECTIVE_MAP; BOREL_IN_TOPSPACE;
    measure_null]);;

let HAAR_MODULUS_TWISTED_HAAR_MEASURE_TWISTED_IMAGE = prove
 (`!G top (m:A measure_space) (f:A->A) (psi:A->A).
     haar_measure G top m /\ second_countable top /\
     homeomorphic_map (top,top) f /\
     (!a. a IN group_carrier G ==> psi a IN group_carrier G) /\
     (!a x. a IN group_carrier G /\ x IN group_carrier G
            ==> f(group_mul G a x) = group_mul G (psi a) (f x))
     ==> ?c. &0 < c /\
             !s. s IN measure_sets m
                 ==> IMAGE f s IN measure_sets m /\
                     (IMAGE f s IN measure_finite m <=>
                      s IN measure_finite m) /\
                     measure_value m (IMAGE f s) = c * measure_value m s`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    STRIP_ASSUME_TAC th THEN MP_TAC(MATCH_MP
      HAAR_MODULUS_TWISTED_HAAR_MEASURE_TWISTED_IMAGE_BOREL
      th)) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tw"))) THEN
  EXISTS_TAC `c:real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `s:A->bool` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_group]) THEN
  FIRST_ASSUM(LABEL_TAC "rb" o el 1 o CONJUNCTS o
    GEN_REWRITE_RULE I [radon_measure]) THEN
  FIRST_ASSUM(ASSUME_TAC o el 0 o CONJUNCTS o
    GEN_REWRITE_RULE I [radon_measure]) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `t:A->bool` STRIP_ASSUME_TAC o
    C MATCH_MP (ASSUME `(s:A->bool) IN measure_sets m`) o el 2 o
    CONJUNCTS o GEN_REWRITE_RULE I [radon_measure]) THEN
  MP_TAC(ISPECL [`top:A topology`; `m:A measure_space`;
                 `(s DIFF t) UNION (t DIFF s):A->bool`]
                   RADON_MEASURE_NULL_BOREL_HULL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(s:A->bool) SUBSET group_carrier G /\ t SUBSET group_carrier G /\
    b SUBSET group_carrier G`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BOREL_IN_SUBSET_TOPSPACE];
    ALL_TAC] THEN
  SUBGOAL_THEN `t DIFF b = (s:A->bool) DIFF b` ASSUME_TAC THENL
   [UNDISCH_TAC `(s DIFF t) UNION (t DIFF s) SUBSET (b:A->bool)` THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u:A->bool. u SUBSET group_carrier G
                ==> IMAGE (f:A->A) u DIFF IMAGE f b = IMAGE f (u DIFF b)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[IMAGE_DIFF_INJ; HOMEOMORPHIC_IMP_INJECTIVE_MAP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `borel_in top (IMAGE (f:A->A) t) /\ IMAGE f s SUBSET group_carrier G`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[BOREL_IN_HOMEOMORPHIC_MAP_IMAGE];
      MP_TAC(ISPECL [`top:A topology`; `top:A topology`; `f:A->A`]
        HOMEOMORPHIC_IMP_SURJECTIVE_MAP) THEN
      ASM_SIMP_TAC[] THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  ASM_SMT_TAC[MEASURE_NULL_DIFF_EQ; measure_null]);;

(* ------------------------------------------------------------------------- *)
(* The modulus: twisted images, uniqueness, the identity and composition.    *)
(* ------------------------------------------------------------------------- *)

let HAAR_MODULUS_TWISTED = prove
 (`!G top (m:A measure_space) (f:A->A) (psi:A->A).
     haar_measure G top m /\ second_countable top /\
     homeomorphic_map (top,top) f /\
     (!a. a IN group_carrier G ==> psi a IN group_carrier G) /\
     (!a x. a IN group_carrier G /\ x IN group_carrier G
            ==> f(group_mul G a x) = group_mul G (psi a) (f x))
     ==> &0 < haar_modulus G top f /\
         !s. s IN measure_sets m
             ==> IMAGE f s IN measure_sets m /\
                 (IMAGE f s IN measure_finite m <=>
                  s IN measure_finite m) /\
                 measure_value m (IMAGE f s) =
                 haar_modulus G top f * measure_value m s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!s. borel_in top s ==> (s:A->bool) IN measure_sets m`
  (LABEL_TAC "bm") THENL
  [UNDISCH_TAC `haar_measure G top (m:A measure_space)` THEN
   SIMP_TAC[haar_measure; radon_measure]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL HAAR_MODULUS_TWISTED_HAAR_MEASURE_TWISTED_IMAGE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pc"))) THEN
  SUBGOAL_THEN `haar_modulus G top (f:A->A) = c` SUBST1_TAC THENL
  [ALL_TAC; CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC] THEN
  REWRITE_TAC[haar_modulus] THEN MATCH_MP_TAC SELECT_UNIQUE THEN
  X_GEN_TAC `y:real` THEN BETA_TAC THEN EQ_TAC THENL
  [X_CHOOSE_THEN `u:A->bool` STRIP_ASSUME_TAC
     (MATCH_MP HAAR_MEASURE_OPEN_FINITE_POS (ASSUME `haar_measure G top (m:A
       measure_space)`)) THEN
   USE_THEN "pc" (fun th -> STRIP_ASSUME_TAC(MATCH_MP (SPEC `u:A->bool` th)
     (MATCH_MP MEASURE_FINITE_IMP_SETS
       (ASSUME `(u:A->bool) IN measure_finite m`)))) THEN
   DISCH_THEN(MP_TAC o SPECL [`m:A measure_space`; `u:A->bool`] o CONJUNCT2)
     THEN
   ASM_REWRITE_TAC[] THEN
   MP_TAC(SPEC `measure_value m (u:A->bool)` REAL_LT_IMP_NZ) THEN
   ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RING;
   ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]
    THEN
  MAP_EVERY X_GEN_TAC [`m2:A measure_space`; `s:A->bool`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m2:A measure_space`;
                 `f:A->A`; `psi:A->A`]
                   HAAR_MODULUS_TWISTED_HAAR_MEASURE_TWISTED_IMAGE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c2:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pc2"))) THEN
  SUBGOAL_THEN `c2:real = c` SUBST_ALL_TAC THENL
  [MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                  `m2:A measure_space`] LEFT_INVARIANT_MEASURE_HAAR_MULTIPLE)
                    THEN
   ANTS_TAC THENL
   [ASM_SMT_TAC[haar_measure; radon_measure]; ALL_TAC] THEN
   DISCH_THEN(X_CHOOSE_THEN `k:real`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "km"))) THEN
   X_CHOOSE_THEN `v:A->bool` STRIP_ASSUME_TAC
     (MATCH_MP HAAR_MEASURE_OPEN_FINITE_POS (ASSUME `haar_measure G top (m2:A
       measure_space)`)) THEN
   ASSUME_TAC(MATCH_MP OPEN_IMP_BOREL_IN
     (ASSUME `open_in top (v:A->bool)`)) THEN
   ASSUME_TAC(MATCH_MP BOREL_IN_HOMEOMORPHIC_MAP_IMAGE
     (CONJ (ASSUME `homeomorphic_map (top,top) (f:A->A)`)
           (ASSUME `borel_in top (v:A->bool)`))) THEN
   MATCH_MP_TAC(REAL_RING
    `!a b d e k:real. a = c2 * e /\ a = k * b /\ b = c * d /\ e = k * d /\
                 ~(e = &0) ==> c2 = c`) THEN
   ASM_SMT_TAC[MEASURE_FINITE_IMP_SETS];
   ALL_TAC] THEN
  ASM_SMT_TAC[MEASURE_FINITE_IMP_SETS]);;

let HAAR_MODULUS = prove
 (`!(G:A group) (top:A topology) (m:A measure_space) (f:A->A).
        haar_measure G top m /\ second_countable top /\
        group_automorphism G f /\ homeomorphic_map (top,top) f
        ==> &0 < haar_modulus G top f /\
            !s. s IN measure_sets m
                ==> IMAGE f s IN measure_sets m /\
                    (IMAGE f s IN measure_finite m <=>
                     s IN measure_finite m) /\
                    measure_value m (IMAGE f s) =
                    haar_modulus G top f * measure_value m s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HAAR_MODULUS_TWISTED THEN
  EXISTS_TAC `f:A->A` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `group_automorphism G (f:A->A)` THEN
  ASM_SIMP_TAC[group_automorphism; GROUP_ISOMORPHISM; group_homomorphism;
    SUBSET; FORALL_IN_IMAGE]);;

let HAAR_MODULUS_UNIQUE = prove
 (`!(G:A group) (top:A topology) (m:A measure_space) (f:A->A)
    (s:A->bool) (r:real).
        haar_measure G top m /\ second_countable top /\
        group_automorphism G f /\ homeomorphic_map (top,top) f /\
        s IN measure_finite m /\ ~(measure_value m s = &0) /\
        measure_value m (IMAGE f s) = r * measure_value m s
        ==> haar_modulus G top f = r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL HAAR_MODULUS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2 o
    C MATCH_MP (MATCH_MP MEASURE_FINITE_IMP_SETS
      (ASSUME `(s:A->bool) IN measure_finite m`)) o
    SPEC `s:A->bool` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~(measure_value m (s:A->bool) = &0)` THEN
  CONV_TAC REAL_RING);;

let HAAR_MODULUS_COMPOSE = prove
 (`!(G:A group) (top:A topology) (m:A measure_space) (f:A->A) (h:A->A).
        haar_measure G top m /\ second_countable top /\
        group_automorphism G f /\ homeomorphic_map (top,top) f /\
        group_automorphism G h /\ homeomorphic_map (top,top) h
        ==> haar_modulus G top (f o h) =
            haar_modulus G top f * haar_modulus G top h`,
  REPEAT STRIP_TAC THEN
  X_CHOOSE_THEN `u:A->bool` STRIP_ASSUME_TAC
    (MATCH_MP HAAR_MEASURE_OPEN_FINITE_POS (ASSUME `haar_measure G top (m:A
      measure_space)`)) THEN
  ASSUME_TAC(MATCH_MP MEASURE_FINITE_IMP_SETS
    (ASSUME `(u:A->bool) IN measure_finite m`)) THEN
  MATCH_MP_TAC HAAR_MODULUS_UNIQUE THEN
  ASM_SMT_TAC[group_automorphism; GROUP_ISOMORPHISM_COMPOSE;
    HOMEOMORPHIC_MAP_COMPOSE; IMAGE_o; HAAR_MODULUS]);;

(* ------------------------------------------------------------------------- *)
(* A left translation changes neither the integrability nor the integral of  *)
(* a vector-valued function against a left invariant measure.                *)
(* ------------------------------------------------------------------------- *)

let LEFT_INVARIANT_MEASURE_INTEGRAL_LEFT_TRANSLATE = prove
 (`!G (m:A measure_space) a (h:A->real^N).
        left_invariant_measure G m /\ a IN group_carrier G
        ==> (measure_integrable m (\x. h(group_mul G a x)) <=>
             measure_integrable m h) /\
            measure_integral m (\x. h(group_mul G a x)) =
            measure_integral m h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. (measure_real_integrable m (\x. (h:A->real^N)(group_mul G a x)$i) <=>
         measure_real_integrable m (\x. h x$i)) /\
        measure_real_integral m (\x. h(group_mul G a x)$i) =
        measure_real_integral m (\x. h x$i)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[LEFT_INVARIANT_MEASURE_REAL_INTEGRAL];
    ASM_REWRITE_TAC[measure_integrable; measure_integral]]);;

(* ------------------------------------------------------------------------- *)
(* General: for a Haar measure m and mutually inverse automorphisms f, g     *)
(* that are homeomorphisms (second countable space), g scales the            *)
(* measure of every subset by inv(haar_modulus f).                           *)
(* ------------------------------------------------------------------------- *)

let HAAR_MEASURE_AUTOMORPHISM_INVERSE_IMAGE_SCALE = prove
 (`!(G:A group) (top:A topology) (m:A measure_space) (f:A->A) (g:A->A).
      haar_measure G top m /\ second_countable top /\
      group_automorphism G f /\ homeomorphic_map (top,top) f /\
      group_automorphism G g /\ homeomorphic_map (top,top) g /\
      (!x. x IN group_carrier G ==> f(g x) = x /\ g(f x) = x)
      ==> &0 < haar_modulus G top f /\
          topspace top = group_carrier G /\
          measure_carrier m = group_carrier G /\
          (!x. x IN group_carrier G
               ==> f x IN group_carrier G /\ g x IN group_carrier G) /\
          !t. t SUBSET group_carrier G
              ==> (IMAGE g t IN measure_sets m <=> t IN measure_sets m) /\
                  (IMAGE g t IN measure_finite m <=>
                   t IN measure_finite m) /\
                  measure_value m (IMAGE g t) =
                  inv(haar_modulus G top f) * measure_value m t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `topspace top = group_carrier (G:A group)` ASSUME_TAC THENL
   [ASM_MESON_TAC[haar_measure; topological_group]; ALL_TAC] THEN
  SUBGOAL_THEN `measure_carrier (m:A measure_space) = group_carrier G`
  ASSUME_TAC THENL [ASM_SMT_TAC[haar_measure; radon_measure]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN group_carrier G ==> f x IN group_carrier G /\
                                   g x IN group_carrier G`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `IMAGE (f:A->A) (topspace top) SUBSET topspace top /\
      IMAGE (g:A->A) (topspace top) SUBSET topspace top`
    MP_TAC THENL
     [ASM_MESON_TAC[HOMEOMORPHIC_IMP_CONTINUOUS_MAP;
                    CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE];
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL HAAR_MODULUS) THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                 `g:A->A`] HAAR_MODULUS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `c = haar_modulus (G:A group) top f` THEN
  STRIP_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `t:A->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `IMAGE (f:A->A) (IMAGE g t) = t` ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_IMAGE];
    ALL_TAC] THEN
  ASM_CASES_TAC `(t:A->bool) IN measure_sets m` THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `IMAGE (g:A->A) t`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:A->bool`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    MAP_EVERY (fun tm -> UNDISCH_TAC tm)
     [`measure_value m (t:A->bool) =
       c * haar_modulus (G:A group) top g * measure_value m t`;
      `&0 < (c:real)`] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_SMT_TAC[MEASURE_FINITE_IMP_SETS; MEASURE_VALUE_NOT_FINITE]);;

(* ------------------------------------------------------------------------- *)
(* General: under the same hypotheses the pushforward of m by f is the       *)
(* scaled measure inv(haar_modulus f) m.                                     *)
(* ------------------------------------------------------------------------- *)

let HAAR_MEASURE_PUSHFORWARD_AUTOMORPHISM_SCALE = prove
 (`!(G:A group) (top:A topology) (m:A measure_space) (f:A->A) (g:A->A).
      haar_measure G top m /\ second_countable top /\
      group_automorphism G f /\ homeomorphic_map (top,top) f /\
      group_automorphism G g /\ homeomorphic_map (top,top) g /\
      (!x. x IN group_carrier G ==> f(g x) = x /\ g(f x) = x)
      ==> pushforward_measure f (group_carrier G) m =
          measure_scale (inv(haar_modulus G top f)) m`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
      HAAR_MEASURE_AUTOMORPHISM_INVERSE_IMAGE_SCALE) THEN
  MP_TAC(ISPECL [`inv(haar_modulus (G:A group) top f)`; `m:A measure_space`]
    MEASURE_SCALE_COMPONENTS) THEN
  ASM_SIMP_TAC[REAL_LT_INV] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!t:A->bool. t SUBSET group_carrier G
                ==> {x | x IN group_carrier G /\ f x IN t} = IMAGE g t`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MEASURE_SPACE_EQ THEN ASM_SIMP_TAC[PUSHFORWARD_MEASURE] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    ASM_SMT_TAC[MEASURE_SETS_SUBSET_CARRIER];
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    ASM_SMT_TAC[MEASURE_SETS_SUBSET_CARRIER; MEASURE_FINITE_IMP_SETS];
    ASM_SMT_TAC[MEASURE_VALUE_NOT_FINITE; MEASURE_SETS_SUBSET_CARRIER;
      MEASURE_FINITE_IMP_SETS]]);;
