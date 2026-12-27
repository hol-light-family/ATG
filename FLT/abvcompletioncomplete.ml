(* ========================================================================= *)
(* abvcompletioncomplete.ml: the completion abv_completion (k,f) of a field  *)
(* k with respect to an absolute value f (FLT/abvcompletion.ml) is complete  *)
(* for the metric of its absolute value: every class is approximated by the  *)
(* constant sequences of its representative, and a Cauchy sequence of        *)
(* classes converges to the class of a diagonal sequence.                    *)
(* ========================================================================= *)
type_invention_error := false;;
needs "Multivariate/metric.ml";;
needs "Library/ringtheory.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "Library/frag.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ring_groups.ml";;
needs "FLT/localfield_topology.ml";;
needs "FLT/abvcompletion.ml";;
type_invention_error := true;;

let abvcompletioncomplete_saved_interface = !the_interface;;

prioritize_real();;

(* Every element of the completion is approximated by the constant           *)
(* sequences of its representative.                                          *)
let ABV_COMPLETION_COE_APPROX = prove
 (`!(k:A ring) (f:A->real) x e.
        field k /\ absolute_value k f /\ x IN abv_cauchy k f /\ &0 < e
        ==> ?N:num. !m:num. N <= m
                ==> abv_completion_norm (k,f)
                     (ring_sub (abv_completion(k,f))
                       (ring_coset
                         (subring_generated (product_ring (:num) (\i. k))
                                            (abv_cauchy k f))
                         (abv_null k f) x)
                       (abv_completion_coe (k,f) (x m))) < e`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`] ABV_COMPLETION_NORM_COSET) THEN
  REWRITE_TAC[abv_completion_coe; ring_sub] THEN ABV_CAUCHY_RING_TAC THEN
  DISCH_THEN(LABEL_TAC "NC") THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[abv_cauchy; IN_ELIM_THM] o check (fun th ->
    concl th = `(x:num->A) IN abv_cauchy k f`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `e / &2`)) THEN
  ASM_REWRITE_TAC[REAL_HALF] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `N:num` THEN DISCH_TAC THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!a:A. a IN ring_carrier k ==> (\n:num. a) IN abv_cauchy k f`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[abv_cauchy; IN_ELIM_THM; RING_SUB_REFL; ABSOLUTE_VALUE_0] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[QUOTIENT_RING_NEG; QUOTIENT_RING_ADD; RING_NEG] THEN
  ABBREV_TAC `y = \i:num. ring_add k ((x:num->A) i) (ring_neg k (x m))` THEN
  SUBGOAL_THEN `(y:num->A) IN abv_cauchy k f` ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN
    SUBGOAL_THEN `ring_add R (x:num->A) (ring_neg R (\n. x m)) IN
                  ring_carrier R` MP_TAC THENL
     [ASM_SIMP_TAC[RING_ADD; RING_NEG];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  TRANS_TAC REAL_LET_TRANS `e / &2` THEN
  ASM_SMT_TAC[REALLIM_UBOUND; TRIVIAL_LIMIT_SEQUENTIALLY; EVENTUALLY_SEQUENTIALLY;
    ring_sub]);;

(* The completion is complete for the metric of its absolute value.          *)
let ABV_COMPLETION_MCOMPLETE = prove
 (`!(k:A ring) (f:A->real).
        field k /\ absolute_value k f
        ==> mcomplete(absolute_value_metric (abv_completion(k,f))
                                            (abv_completion_norm(k,f)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`] ABV_COMPLETION_COE_APPROX) THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`] ABV_COMPLETION_NORM_COE) THEN
  MP_TAC(SPEC_ALL ABV_COMPLETION_COE_HOMOMORPHISM) THEN
  MP_TAC(ISPECL
   [`abv_completion(k:A ring,f)`; `abv_completion_norm(k:A ring,f)`]
   ABSOLUTE_VALUE_METRIC_FIELD) THEN
  ASM_SIMP_TAC[ABV_COMPLETION_FIELD; ABV_COMPLETION_ABSOLUTE_VALUE] THEN
  SUBGOAL_THEN
   `ring_carrier(abv_completion(k,f)) =
    {ring_coset (subring_generated (product_ring (:num) (\i. k))
                                   (abv_cauchy k f))
                (abv_null k f) a | a | a IN abv_cauchy k (f:A->real)}`
  MP_TAC THENL
   [ASM_SIMP_TAC[abv_completion; ABV_CAUCHY_RING; QUOTIENT_RING]; ALL_TAC] THEN
  ABBREV_TAC
   `R = subring_generated (product_ring (:num) (\i. k:A ring))
                          (abv_cauchy k (f:A->real))` THEN
  ABBREV_TAC `Q = abv_completion(k:A ring,f:A->real)` THEN
  ABBREV_TAC `g = abv_completion_norm(k:A ring,f:A->real)` THEN
  ABBREV_TAC `h = abv_completion_coe(k:A ring,f:A->real)` THEN
  ABBREV_TAC `d = absolute_value_metric (Q:((num->A)->bool)ring) g` THEN
  DISCH_THEN(LABEL_TAC "CQ") THEN DISCH_THEN(LABEL_TAC "met") THEN
  DISCH_TAC THEN DISCH_TAC THEN DISCH_THEN(LABEL_TAC "APX") THEN
  SUBGOAL_THEN
   `(!a. a IN ring_carrier k
         ==> (h:A->(num->A)->bool) a IN ring_carrier Q) /\
    (!a b. a IN ring_carrier k /\ b IN ring_carrier k
           ==> g(ring_sub Q (h a) (h b)) = (f:A->real)(ring_sub k a b))`
  (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "HD")) THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_HOMOMORPHISM_SUB;
                  RING_SUB];
    ALL_TAC] THEN
  REMOVE_THEN "met" (fun th -> RULE_ASSUM_TAC(REWRITE_RULE
   [SYM(CONJUNCT1 th);
    GSYM(REWRITE_RULE[FUN_EQ_THM; FORALL_PAIR_THM] (CONJUNCT2 th))])) THEN
  REWRITE_TAC[mcomplete; cauchy_in; LIMIT_METRIC] THEN
  X_GEN_TAC `s:num->(num->A)->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "SC")) THEN
  SUBGOAL_THEN `?x. !j. (x:num->num->A) j IN abv_cauchy k f /\
                        s j = ring_coset R (abv_null k f) (x j)`
  (X_CHOOSE_THEN `x:num->num->A` (LABEL_TAC "XR")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?M. !j n. M j <= n
              ==> mdist d (s j,(h:A->(num->A)->bool)((x:num->num->A) j n)) <
                  inv(&j + &1)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN ASM_SMT_TAC[REAL_LT_INV_EQ];
    ALL_TAC] THEN
  ABBREV_TAC `a = \j. (x:num->num->A) j (M j)` THEN
  SUBGOAL_THEN
   `(!j. (a:num->A) j IN ring_carrier k) /\
    (!j. mdist d (s j,(h:A->(num->A)->bool)(a j)) < inv(&j + &1))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN REMOVE_THEN "XR" (fun th ->
      ASM_SIMP_TAC[LE_REFL] THEN GEN_TAC THEN
      MP_TAC(CONJUNCT1(SPEC `j:num` th))) THEN
    SIMP_TAC[abv_cauchy; IN_ELIM_THM];
    REMOVE_THEN "XR" (K ALL_TAC)] THEN
  SUBGOAL_THEN
   `!e. &0 < e
        ==> ?N. !j:num. N <= j
                        ==> mdist d (s j,(h:A->(num->A)->bool)(a j)) < e`
  (LABEL_TAC "SA") THENL
   [X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [REAL_ARCH_INV]) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN STRIP_TAC THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    TRANS_TAC REAL_LT_TRANS `inv(&j + &1)` THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LET_TRANS `inv(&N)` THEN ASM_SMT_TAC[REAL_LE_INV2];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:num->A) IN abv_cauchy k f` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[abv_cauchy; IN_ELIM_THM] THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    USE_THEN "SC" (MP_TAC o SPEC `e / &3`) THEN
    USE_THEN "SA" (MP_TAC o SPEC `e / &3`) THEN
    REWRITE_TAC[ASSUME `&0 < e`; REAL_ARITH `&0 < e / &3 <=> &0 < e`;
                LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `N1:num` THEN DISCH_TAC THEN X_GEN_TAC `N2:num` THEN
    DISCH_TAC THEN EXISTS_TAC `MAX (N1:num) N2` THEN
    REWRITE_TAC[ARITH_RULE `MAX a b <= m <=> a <= m /\ b <= m`] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    REMOVE_THEN "HD" (fun th -> ASM_SIMP_TAC[GSYM th]) THEN
    MATCH_MP_TAC(METRIC_ARITH
     `!m:B metric x y u v e.
        x IN mspace m /\ y IN mspace m /\ u IN mspace m /\ v IN mspace m /\
        mdist m (u,x) < e / &3 /\ mdist m (v,y) < e / &3 /\
        mdist m (u,v) < e / &3
        ==> mdist m (x,y) < e`) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `ring_coset R (abv_null k f) (a:num->A)` THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN
  CONJ_TAC THENL [ASM SET_TAC[]; DISCH_TAC] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  USE_THEN "APX" (MP_TAC o SPECL [`a:num->A`; `e / &2`]) THEN
  USE_THEN "SA" (MP_TAC o SPEC `e / &2`) THEN
  REWRITE_TAC[ASSUME `&0 < e`; ASSUME `(a:num->A) IN abv_cauchy k f`;
              REAL_HALF; LEFT_IMP_EXISTS_THM; EVENTUALLY_SEQUENTIALLY] THEN
  X_GEN_TAC `N1:num` THEN DISCH_TAC THEN X_GEN_TAC `N2:num` THEN DISCH_TAC THEN
  EXISTS_TAC `MAX (N1:num) N2` THEN
  REWRITE_TAC[ARITH_RULE `MAX a b <= m <=> a <= m /\ b <= m`] THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(METRIC_ARITH
   `!m:B metric x y z e.
      x IN mspace m /\ y IN mspace m /\ z IN mspace m /\
      mdist m (x,y) < e / &2 /\ mdist m (z,y) < e / &2
      ==> mdist m (x,z) < e`) THEN
  EXISTS_TAC `(h:A->(num->A)->bool) (a(j:num))` THEN ASM_SIMP_TAC[]);;

the_interface := abvcompletioncomplete_saved_interface;;
