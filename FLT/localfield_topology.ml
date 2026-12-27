(* ========================================================================= *)
(* Local fields, the topology of the completed fields. Section 1 is about    *)
(* the metric absolute_value_metric k f that ANT/absolute_values.ml attaches *)
(* to an absolute value f on a field k (absolute_value of                    *)
(* ANT/dedekind_absolute.ml), with distance f(x - y) on ring_carrier k       *)
(* (ABSOLUTE_VALUE_METRIC_FIELD). When f is nonarchimedean its closed balls  *)
(* of positive radius are open (OPEN_IN_NONARCHIMEDEAN_MCBALL_FIELD).        *)
(* Addition, negation and multiplication are continuous                      *)
(* (CONTINUOUS_MAP_ABSOLUTE_VALUE_ADD_FIELD, _NEG_FIELD and _MUL_FIELD),     *)
(* stated as continuous_map facts for the topological rings and groups of    *)
(* the adeles; that inversion is continuous on the nonzero elements is       *)
(* CONTINUOUS_MAP_ABSOLUTE_VALUE_INV of ANT/absolute_values.ml. The metric   *)
(* is general.                                                               *)
(* Section 2 treats a field of fractions of a discrete valuation ring: the   *)
(* ring is the closed unit ball and its units are the unit sphere, both open *)
(* and closed; the field is complete if the ring is adically complete, and   *)
(* then locally compact, with compact unit ball and units, if the residue    *)
(* field is finite. Section 3 applies this to the completed fields K_P of    *)
(* FLT/localfield.ml (DEDEKIND_ADIC_COMPLETION_FIELD_TOPOLOGY and            *)
(* DEDEKIND_ADIC_COMPLETION_UNITS_TOPOLOGY), in which the field of fractions *)
(* of r is dense (DEDEKIND_ADIC_COMPLETION_FIELD_DENSE_TOPOLOGY).            *)
(* ========================================================================= *)
(* Pruned for this repository: 14 of the 17 theorems of this file are kept.  *)

needs "Multivariate/metric.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "FLT/localfield.ml";;
needs "ANT/absolute_values.ml";;

(* ------------------------------------------------------------------------- *)
(* The metric of an absolute value. For an absolute value f on a field k,    *)
(* (x,y) |-> f(x - y) is a metric on ring_carrier k. When f is               *)
(* nonarchimedean every closed ball of positive radius is open. The ring     *)
(* operations are continuous for the product topology, and inversion is      *)
(* continuous on the nonzero elements. The metric absolute_value_metric and  *)
(* the continuity of inversion, CONTINUOUS_MAP_ABSOLUTE_VALUE_INV, are those *)
(* of the last part of ANT/absolute_values.ml. Other theorems of that part   *)
(* (ABSOLUTE_VALUE_METRIC, OPEN_IN_NONARCHIMEDEAN_MCBALL,                    *)
(* CONTINUOUS_MAP_ABSOLUTE_VALUE_ADD, _NEG and _MUL), which hold for an      *)
(* absolute value on any ring, are stated here with the hypothesis field k.  *)
(* ------------------------------------------------------------------------- *)

let ABSOLUTE_VALUE_METRIC_FIELD = prove
 (`!k (f:A->real).
        field k /\ absolute_value k f
        ==> mspace(absolute_value_metric k f) = ring_carrier k /\
            mdist(absolute_value_metric k f) =
              \(x,y). f(ring_sub k x y)`,
  SIMP_TAC[ABSOLUTE_VALUE_METRIC]);;

let OPEN_IN_NONARCHIMEDEAN_MCBALL_FIELD = prove
 (`!k (f:A->real) a r.
        field k /\ nonarchimedean_absolute_value k f /\ &0 < r
        ==> open_in (mtopology(absolute_value_metric k f))
                    (mcball (absolute_value_metric k f) (a,r))`,
  SIMP_TAC[OPEN_IN_NONARCHIMEDEAN_MCBALL]);;

let CONTINUOUS_MAP_ABSOLUTE_VALUE_ADD_FIELD = prove
 (`!k (f:A->real).
        field k /\ absolute_value k f
        ==> continuous_map
             (prod_topology (mtopology(absolute_value_metric k f))
                            (mtopology(absolute_value_metric k f)),
              mtopology(absolute_value_metric k f))
             (\(x,y). ring_add k x y)`,
  SIMP_TAC[CONTINUOUS_MAP_ABSOLUTE_VALUE_ADD]);;

let CONTINUOUS_MAP_ABSOLUTE_VALUE_NEG_FIELD = prove
 (`!k (f:A->real).
        field k /\ absolute_value k f
        ==> continuous_map (mtopology(absolute_value_metric k f),
                            mtopology(absolute_value_metric k f))
                           (ring_neg k)`,
  SIMP_TAC[CONTINUOUS_MAP_ABSOLUTE_VALUE_NEG]);;

let CONTINUOUS_MAP_ABSOLUTE_VALUE_MUL_FIELD = prove
 (`!k (f:A->real).
        field k /\ absolute_value k f
        ==> continuous_map
             (prod_topology (mtopology(absolute_value_metric k f))
                            (mtopology(absolute_value_metric k f)),
              mtopology(absolute_value_metric k f))
             (\(x,y). ring_mul k x y)`,
  SIMP_TAC[CONTINUOUS_MAP_ABSOLUTE_VALUE_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Discrete valuation rings. For a DVR r with maximal ideal m and a field of *)
(* fractions k, and c > 1, the function f x = c zpow --v_m(x) (with f 0 = 0) *)
(* is a nonarchimedean absolute value (DEDEKIND_VALUATION_ABSOLUTE_VALUE of  *)
(* ANT/dedekind_absolute.ml), and the image of r is its closed unit ball     *)
(* (DVR_DEDEKIND_VALUATION of ANT/dedekind_valuation.ml), so it is open and  *)
(* closed (DVR_ABSOLUTE_VALUE_UNIT_BALL). The powers m^n are the balls of    *)
(* radius c^-n (DVR_ABSOLUTE_VALUE_IDEAL_POW). If r is adically complete     *)
(* then k is complete (DVR_ABSOLUTE_VALUE_MCOMPLETE): a Cauchy sequence has  *)
(* a subsequence whose differences lie in the m^n, which converges in r. If  *)
(* moreover r/m is finite then the r/m^n are finite, so the unit ball is     *)
(* totally bounded and hence compact (DVR_ABSOLUTE_VALUE_COMPACT_UNIT_BALL), *)
(* and k is locally compact (DVR_ABSOLUTE_VALUE_LOCALLY_COMPACT). The units  *)
(* of r are the elements of valuation 0, so their image is the unit sphere,  *)
(* open and closed, and compact under the same hypotheses                    *)
(* (DVR_ABSOLUTE_VALUE_UNITS). Applied to the completion O_P of a Dedekind   *)
(* domain at a nonzero prime this gives the valuation topology on K_P.       *)
(* ------------------------------------------------------------------------- *)

let DVR_ABSOLUTE_VALUE_UNIT_BALL = prove
 (`!r k (h:A->B) m c f.
        DVR r /\ maximal_ideal r m /\ field_of_fractions (r,k) h /\
        &1 < c /\
        (!x. f x = if x = ring_0 k then &0
                   else c zpow --(dedekind_valuation (r,k) h m x))
        ==> nonarchimedean_absolute_value k f /\
            IMAGE h (ring_carrier r) =
            mcball (absolute_value_metric k f) (ring_0 k,&1) /\
            open_in (mtopology(absolute_value_metric k f))
                    (IMAGE h (ring_carrier r)) /\
            closed_in (mtopology(absolute_value_metric k f))
                      (IMAGE h (ring_carrier r))`,
  REPEAT GEN_TAC THEN INTRO_TAC "dvr max fof c1 fdef" THEN
  SUBGOAL_THEN `~(m = {ring_0(r:A ring)})` ASSUME_TAC THENL
   [ASM_SMT_TAC[MAXIMAL_IDEAL_0; DVR_IFF_LOCAL_DEDEKIND];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `m:A->bool`; `c:real`;
                 `f:B->real`] DEDEKIND_VALUATION_ABSOLUTE_VALUE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[DVR_IMP_DEDEKIND; MAXIMAL_IMP_PRIME_IDEAL]; STRIP_TAC] THEN
  REMOVE_THEN "fdef" (K ALL_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q /\ r) ==> p /\ q /\ r`) THEN CONJ_TAC THENL
   [MP_TAC(SPEC_ALL DVR_DEDEKIND_VALUATION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    ASM_SIMP_TAC[GSYM MCBALL_ABSOLUTE_VALUE_METRIC_0; EXTENSION;
                 IN_ELIM_THM] THEN
    ASM_MESON_TAC[];
    ASM_SMT_TAC[CLOSED_IN_MCBALL; OPEN_IN_NONARCHIMEDEAN_MCBALL]]);;

let DVR_ABSOLUTE_VALUE_IDEAL_POW = prove
 (`!r k (h:A->B) m c f a n.
        DVR r /\ maximal_ideal r m /\ field_of_fractions (r,k) h /\
        &1 < c /\
        (!x. f x = if x = ring_0 k then &0
                   else c zpow --(dedekind_valuation (r,k) h m x)) /\
        a IN ring_carrier r
        ==> (a IN ideal_pow r m n <=> f(h a) <= c zpow --(&n))`,
  ASM_SMT_TAC[REAL_ZPOW_LE; IN_RING_IDEAL_0; RING_IDEAL_IDEAL_POW;
    RING_MONOMORPHISM_EQ_0; DEDEKIND_IN_IDEAL_POW_VALUATION;
    DEDEKIND_VALUATION_IMAGE; REAL_LT_IMP_LE; REAL_NOT_LE; REAL_ZPOW_MONO_LT;
    MAXIMAL_IMP_PRIME_IDEAL; MAXIMAL_IDEAL_0; DVR_IFF_LOCAL_DEDEKIND;
    field_of_fractions]);;

let DVR_ABSOLUTE_VALUE_MCOMPLETE = prove
 (`!r k (h:A->B) m c f.
        DVR r /\ maximal_ideal r m /\ adically_complete r m /\
        field_of_fractions (r,k) h /\ &1 < c /\
        (!x. f x = if x = ring_0 k then &0
                   else c zpow --(dedekind_valuation (r,k) h m x))
        ==> mcomplete (absolute_value_metric k f)`,
  REPEAT GEN_TAC THEN INTRO_TAC "dvr max ac fof c1 fdef" THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_SUB) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  MP_TAC(SPEC_ALL DVR_ABSOLUTE_VALUE_UNIT_BALL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ball") (K ALL_TAC))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  SUBGOAL_THEN
   `!a:A n. a IN ring_carrier r
            ==> (a IN ideal_pow r m n <=> f((h:A->B) a) <= c zpow --(&n))`
  (LABEL_TAC "pow") THENL
   [ASM_SMT_TAC[DVR_ABSOLUTE_VALUE_IDEAL_POW];
    ALL_TAC] THEN
  REMOVE_THEN "fdef" (K ALL_TAC) THEN
  SUBGOAL_THEN `&0 < c /\ !j. &0 < c zpow --(&j)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_ZPOW_LT; REAL_ARITH `&1 < c ==> &0 < c:real`];
    ALL_TAC] THEN
  REWRITE_TAC[mcomplete] THEN X_GEN_TAC `x:num->B` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[cauchy_in]) THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_METRIC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o GEN `j:num` o SPEC `(c:real) zpow --(&j)`)) THEN
  ASM_REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num->num`) THEN
  MP_TAC(ISPECL [`(N:num->num) 0`;
                 `\a j. MAX (a + 1) ((N:num->num)(SUC j))`] num_RECURSION) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:num->num` (LABEL_TAC "srec")) THEN
  SUBGOAL_THEN `(!j. (N:num->num) j <= s j) /\ (!j. s j < s(SUC j))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN INDUCT_TAC THEN ASM_SMT_TAC[];
    REMOVE_THEN "srec" (K ALL_TAC)] THEN
  SUBGOAL_THEN `!i j. i < j ==> (s:num->num) i < s j` ASSUME_TAC THENL
   [MATCH_MP_TAC TRANSITIVE_STEPWISE_LT THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j i. j <= i
          ==> f(ring_sub k ((x:num->B)(s i)) (x(s j))) < c zpow --(&j)`
  (LABEL_TAC "sub") THENL
   [ASM_SMT_TAC[LE_TRANS; LT_IMP_LE];
    USE_THEN "sub" (ASSUME_TAC o
      REWRITE_RULE[LE_0; INT_NEG_0; REAL_ZPOW_0] o SPEC `0`)] THEN
  SUBGOAL_THEN
   `!j. ?b. ring_sub k ((x:num->B)(s j)) (x(s 0)) = (h:A->B) b /\
            b IN ring_carrier r`
  MP_TAC THENL
   [X_GEN_TAC `j:num` THEN REWRITE_TAC[GSYM IN_IMAGE] THEN
    USE_THEN "ball" SUBST1_TAC THEN
    ASM_SIMP_TAC[IN_MCBALL; ABSOLUTE_VALUE_METRIC; RING_0; RING_SUB;
                 RING_SUB_LZERO; ABSOLUTE_VALUE_NEG; REAL_LT_IMP_LE];
    REWRITE_TAC[SKOLEM_THM; FORALL_AND_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:num->A`
     (CONJUNCTS_THEN2 (LABEL_TAC "beq") ASSUME_TAC))] THEN
  SUBGOAL_THEN
   `!j. ring_sub r ((b:num->A)(SUC j)) (b j) IN ideal_pow r m j`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN USE_THEN "pow" (fun th ->
      W(MP_TAC o PART_MATCH (lhand o rand) th o snd)) THEN
    ASM_SIMP_TAC[RING_SUB] THEN
    USE_THEN "beq" (fun th -> REWRITE_TAC[GSYM th]) THEN
    MATCH_MP_TAC REAL_LT_IMP_LE THEN
    ASM_SIMP_TAC[ARITH_RULE `j <= SUC j`; RING_RULE
     `ring_sub k (ring_sub k (a:B) c) (ring_sub k b c) = ring_sub k a b`];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`] ADICALLY_COMPLETE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `b:num->A` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ring_add k ((x:num->B)(s 0)) ((h:A->B) a)` THEN
  MATCH_MP_TAC CAUCHY_IN_CONVERGENT_SUBSEQUENCE THEN
  EXISTS_TAC `s:num->num` THEN ASM_SIMP_TAC[LIMIT_METRIC; ABSOLUTE_VALUE_METRIC;
    o_THM; RING_ADD; RING_HOMOMORPHISM_IN_CARRIER] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`c:real`; `inv(e:real)`] REAL_ARCH_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `J:num`) THEN
  REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `J:num` THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_NEG; RING_SUB; RING_HOMOMORPHISM_IN_CARRIER;
    RING_RULE `ring_sub k (a:B) (ring_add k c d) =
               ring_neg k (ring_sub k d (ring_sub k a c))`] THEN
  TRANS_TAC REAL_LET_TRANS `(c:real) zpow --(&j)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUB];
    ALL_TAC] THEN
  TRANS_TAC REAL_LET_TRANS `(c:real) zpow --(&J)` THEN
  ASM_SMT_TAC[REAL_ZPOW_MONO; REAL_ZPOW_NEG; REAL_ZPOW_NUM; REAL_INV_INV;
    REAL_LT_INV2; REAL_LT_INV_EQ]);;

let DVR_ABSOLUTE_VALUE_COMPACT_UNIT_BALL = prove
 (`!r k (h:A->B) m c f.
        DVR r /\ maximal_ideal r m /\ adically_complete r m /\
        FINITE(ring_carrier(quotient_ring r m)) /\
        field_of_fractions (r,k) h /\ &1 < c /\
        (!x. f x = if x = ring_0 k then &0
                   else c zpow --(dedekind_valuation (r,k) h m x))
        ==> compact_in (mtopology(absolute_value_metric k f))
                       (IMAGE h (ring_carrier r))`,
  REPEAT GEN_TAC THEN INTRO_TAC "dvr max ac fin fof c1 fdef" THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_SUB) THEN
  SUBGOAL_THEN `!z. z IN ring_carrier r ==> (h:A->B) z IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  MP_TAC(SPEC_ALL DVR_ABSOLUTE_VALUE_MCOMPLETE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(SPEC_ALL DVR_ABSOLUTE_VALUE_UNIT_BALL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ball") STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  SUBGOAL_THEN
   `!a:A n. a IN ring_carrier r
            ==> (a IN ideal_pow r m n <=> f((h:A->B) a) <= c zpow --(&n))`
  (LABEL_TAC "pow") THENL
   [ASM_SMT_TAC[DVR_ABSOLUTE_VALUE_IDEAL_POW];
    ALL_TAC] THEN
  REMOVE_THEN "fdef" (K ALL_TAC) THEN
  USE_THEN "ball" SUBST1_TAC THEN
  MP_TAC(ISPECL [`absolute_value_metric k (f:B->real)`;
                 `mcball (absolute_value_metric k (f:B->real)) (ring_0 k,&1)`]
    TOTALLY_BOUNDED_IN_EQ_COMPACT_CLOSURE_OF) THEN
  ASM_REWRITE_TAC[MCBALL_SUBSET_MSPACE; REWRITE_RULE[GSYM CLOSURE_OF_EQ] (SPEC_ALL
    CLOSED_IN_MCBALL)] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REMOVE_THEN "ball" (SUBST1_TAC o SYM) THEN
  REWRITE_TAC[totally_bounded_in] THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`c:real`; `inv(e:real)`] REAL_ARCH_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `J:num`) THEN
  SUBGOAL_THEN `ring_ideal r (ideal_pow r m J:A->bool)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(ring_carrier(quotient_ring r (ideal_pow r (m:A->bool) J)))`
  MP_TAC THENL
   [ASM_SMT_TAC[FINITE_QUOTIENT_RING_IDEAL_POW; DEDEKIND_IMP_NOETHERIAN;
      DVR_IMP_DEDEKIND];
    ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; SIMPLE_IMAGE; ETA_AX]] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (MESON[FINITE_SUBSET_IMAGE; SUBSET_REFL]
   `FINITE(IMAGE (g:A->A->bool) s)
    ==> ?t. FINITE t /\ t SUBSET s /\ IMAGE g s = IMAGE g t`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `t:A->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rep")))) THEN
  EXISTS_TAC `IMAGE (h:A->B) t` THEN ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_SUBSET;
    SUBSET; FORALL_IN_IMAGE; UNIONS_IMAGE; IN_ELIM_THM; EXISTS_IN_IMAGE] THEN
  X_GEN_TAC `b:A` THEN DISCH_TAC THEN
  REMOVE_THEN "rep" (MP_TAC o SPEC `ring_coset r (ideal_pow r m J) (b:A)` o
    GEN_REWRITE_RULE I [EXTENSION]) THEN
  ASM_SIMP_TAC[FUN_IN_IMAGE] THEN REWRITE_TAC[IN_IMAGE] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:A` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SYM) ASSUME_TAC) THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_COSET_EQ; IN_MBALL; ABSOLUTE_VALUE_METRIC] THEN
  ASM_SMT_TAC[RING_SUB; REAL_ZPOW_NEG; REAL_ZPOW_NUM; REAL_INV_INV;
    REAL_LT_INV2; REAL_LT_INV_EQ]);;

let DVR_ABSOLUTE_VALUE_LOCALLY_COMPACT = prove
 (`!r k (h:A->B) m c f.
        DVR r /\ maximal_ideal r m /\ adically_complete r m /\
        FINITE(ring_carrier(quotient_ring r m)) /\
        field_of_fractions (r,k) h /\ &1 < c /\
        (!x. f x = if x = ring_0 k then &0
                   else c zpow --(dedekind_valuation (r,k) h m x))
        ==> locally_compact_space (mtopology(absolute_value_metric k f))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(MATCH_MP DVR_ABSOLUTE_VALUE_COMPACT_UNIT_BALL th) THEN
    MP_TAC th) THEN
  INTRO_TAC "dvr max ac fin fof c1 fdef" THEN
  MP_TAC(SPEC_ALL DVR_ABSOLUTE_VALUE_UNIT_BALL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  REMOVE_THEN "fdef" (K ALL_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  ASM_SIMP_TAC[locally_compact_space; TOPSPACE_MTOPOLOGY;
    ABSOLUTE_VALUE_METRIC] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  EXISTS_TAC `mcball (absolute_value_metric k f) (y:B,&1)` THEN
  EXISTS_TAC `mcball (absolute_value_metric k f) (y:B,&1)` THEN
  ASM_SIMP_TAC[OPEN_IN_NONARCHIMEDEAN_MCBALL; REAL_LT_01; SUBSET_REFL;
               CENTRE_IN_MCBALL; ABSOLUTE_VALUE_METRIC; REAL_POS] THEN
  SUBGOAL_THEN
   `mcball (absolute_value_metric k f) (y:B,&1) =
    IMAGE (\z. ring_add k y z)
          (mcball (absolute_value_metric k (f:B->real)) (ring_0 k,&1))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM MCBALL_ABSOLUTE_VALUE_METRIC_0] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `z:B` THEN
    ASM_SIMP_TAC[IN_IMAGE; IN_MCBALL; IN_ELIM_THM; ABSOLUTE_VALUE_METRIC] THEN
    EQ_TAC THEN STRIP_TAC THENL
     [EXISTS_TAC `ring_sub k z (y:B)` THEN
      ASM_SIMP_TAC[RING_SUB; RING_RULE
       `ring_add k y (ring_sub k z y) = z:B`] THEN
      ASM_MESON_TAC[ABSOLUTE_VALUE_SUB];
      ASM_SIMP_TAC[RING_ADD; ABSOLUTE_VALUE_NEG; RING_RULE
       `ring_sub k y (ring_add k y w):B = ring_neg k w`]];
    ALL_TAC] THEN
  MATCH_MP_TAC IMAGE_COMPACT_IN THEN
  EXISTS_TAC `mtopology(absolute_value_metric k (f:B->real))` THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[METRIC_CONTINUOUS_MAP; ABSOLUTE_VALUE_METRIC; RING_ADD;
    RING_RULE `ring_sub k (ring_add k y a) (ring_add k y z):B = ring_sub k a z`]
    THEN
  MESON_TAC[]);;

let DVR_ABSOLUTE_VALUE_UNITS = prove
 (`!r k (h:A->B) m c f.
        DVR r /\ maximal_ideal r m /\ field_of_fractions (r,k) h /\
        &1 < c /\
        (!x. f x = if x = ring_0 k then &0
                   else c zpow --(dedekind_valuation (r,k) h m x))
        ==> IMAGE h {u | ring_unit r u} =
            {x | x IN ring_carrier k /\ f x = &1} /\
            open_in (mtopology(absolute_value_metric k f))
                    (IMAGE h {u | ring_unit r u}) /\
            closed_in (mtopology(absolute_value_metric k f))
                      (IMAGE h {u | ring_unit r u}) /\
            (adically_complete r m /\ FINITE(ring_carrier(quotient_ring r m))
             ==> compact_in (mtopology(absolute_value_metric k f))
                            (IMAGE h {u | ring_unit r u}))`,
  REPEAT GEN_TAC THEN INTRO_TAC "dvr max fof c1 fdef" THEN
  SUBGOAL_THEN `nonarchimedean_absolute_value k (f:B->real)` ASSUME_TAC THENL
   [MP_TAC(SPEC_ALL DVR_ABSOLUTE_VALUE_UNIT_BALL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (h:A->B) {u | ring_unit r u} =
    {x | x IN ring_carrier k /\ (f:B->real) x = &1}`
  ASSUME_TAC THENL
   [MP_TAC(SPEC_ALL DVR_DEDEKIND_VALUATION) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    ASM_SMT_TAC[REAL_ZPOW_0; REAL_ZPOW_MONO_LT];
    ALL_TAC] THEN
  SUBST1_TAC(ASSUME
   `IMAGE (h:A->B) {u | ring_unit r u} =
    {x | x IN ring_carrier k /\ (f:B->real) x = &1}`) THEN
  FIRST_ASSUM((fun th -> REWRITE_TAC[th] THEN ASSUME_TAC(CONJUNCT2 th)) o
    MATCH_MP CLOPEN_IN_NONARCHIMEDEAN_UNIT_SPHERE) THEN
  STRIP_TAC THEN MATCH_MP_TAC CLOSED_COMPACT_IN THEN
  EXISTS_TAC `IMAGE (h:A->B) (ring_carrier r)` THEN
  ASM_SMT_TAC[DVR_ABSOLUTE_VALUE_COMPACT_UNIT_BALL; IMAGE_SUBSET;
    RING_UNIT_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* The completed fields. For a Dedekind domain r and a nonzero prime P, O_P  *)
(* = adic_completion_ring r P is an adically complete DVR                    *)
(* (DEDEKIND_ADIC_COMPLETION of FLT/localfield.ml), so section 2 applies to  *)
(* K_P = fraction_ring O_P with any c > 1: f = c zpow --v is a               *)
(* nonarchimedean absolute value, K_P is Hausdorff and complete, the image   *)
(* of O_P is the closed unit ball, open and closed, and when r/P is finite   *)
(* it is compact and K_P is locally compact                                  *)
(* (DEDEKIND_ADIC_COMPLETION_FIELD_TOPOLOGY). The image of the units of O_P  *)
(* is the unit sphere, open and closed, and compact when r/P is finite       *)
(* (DEDEKIND_ADIC_COMPLETION_UNITS_TOPOLOGY). The image                      *)
(* of the field of fractions k of r is dense in K_P                          *)
(* (DEDEKIND_ADIC_COMPLETION_FIELD_DENSE_TOPOLOGY). This comes from the      *)
(* algebraic approximation of FLT/localfield.ml: each element of K_P is      *)
(* the image of some y IN k plus the image of an element of m^n              *)
(* (DEDEKIND_ADIC_COMPLETION_FIELD_DENSE).                                   *)
(* ------------------------------------------------------------------------- *)

let DEDEKIND_ADIC_COMPLETION_FIELD_TOPOLOGY = prove
 (`!(r:A ring) P kp jp mp c f.
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
        kp = fraction_ring(adic_completion_ring r P) /\
        jp = ring_fractionate (adic_completion_ring r P)
               {a | ring_regular (adic_completion_ring r P) a} /\
        mp = ideal_generated (adic_completion_ring r P)
               (IMAGE (adic_completion_ring_map r P) P) /\
        &1 < c /\
        (!x. f x = if x = ring_0 kp then &0
                   else c zpow --(dedekind_valuation
                                   (adic_completion_ring r P,kp) jp mp x))
        ==> nonarchimedean_absolute_value kp f /\
            hausdorff_space (mtopology(absolute_value_metric kp f)) /\
            mcomplete (absolute_value_metric kp f) /\
            IMAGE jp (ring_carrier(adic_completion_ring r P)) =
            mcball (absolute_value_metric kp f) (ring_0 kp,&1) /\
            open_in (mtopology(absolute_value_metric kp f))
                    (IMAGE jp (ring_carrier(adic_completion_ring r P))) /\
            closed_in (mtopology(absolute_value_metric kp f))
                      (IMAGE jp (ring_carrier(adic_completion_ring r P))) /\
            (FINITE(ring_carrier(quotient_ring r P))
             ==> compact_in (mtopology(absolute_value_metric kp f))
                   (IMAGE jp (ring_carrier(adic_completion_ring r P))) /\
                 locally_compact_space
                   (mtopology(absolute_value_metric kp f)))`,
  ASM_SMT_TAC[DEDEKIND_ADIC_COMPLETION; DEDEKIND_ADIC_COMPLETION_RESIDUE_FIELD;
    FIELD_OF_FRACTIONS_FRACTION_RING; DVR_IMP_DEDEKIND;
    DEDEKIND_IMP_INTEGRAL_DOMAIN; DVR_ABSOLUTE_VALUE_UNIT_BALL;
    DVR_ABSOLUTE_VALUE_MCOMPLETE; DVR_ABSOLUTE_VALUE_COMPACT_UNIT_BALL;
    DVR_ABSOLUTE_VALUE_LOCALLY_COMPACT; ISOMORPHIC_RING_FINITENESS;
    HAUSDORFF_SPACE_MTOPOLOGY]);;

let DEDEKIND_ADIC_COMPLETION_UNITS_TOPOLOGY = prove
 (`!(r:A ring) P kp jp mp c f.
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
        kp = fraction_ring(adic_completion_ring r P) /\
        jp = ring_fractionate (adic_completion_ring r P)
               {a | ring_regular (adic_completion_ring r P) a} /\
        mp = ideal_generated (adic_completion_ring r P)
               (IMAGE (adic_completion_ring_map r P) P) /\
        &1 < c /\
        (!x. f x = if x = ring_0 kp then &0
                   else c zpow --(dedekind_valuation
                                   (adic_completion_ring r P,kp) jp mp x))
        ==> IMAGE jp {u | ring_unit (adic_completion_ring r P) u} =
            {x | x IN ring_carrier kp /\ f x = &1} /\
            open_in (mtopology(absolute_value_metric kp f))
                    (IMAGE jp {u | ring_unit (adic_completion_ring r P) u}) /\
            closed_in (mtopology(absolute_value_metric kp f))
                      (IMAGE jp {u | ring_unit (adic_completion_ring r P) u}) /\
            (FINITE(ring_carrier(quotient_ring r P))
             ==> compact_in (mtopology(absolute_value_metric kp f))
                   (IMAGE jp {u | ring_unit (adic_completion_ring r P) u}))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPLICATE_TAC 3 DISCH_TAC THEN
  REPLICATE_TAC 3 (DISCH_THEN(ASSUME_TAC o SYM)) THEN REPEAT DISCH_TAC THEN
  MP_TAC(SPEC_ALL DEDEKIND_ADIC_COMPLETION) THEN
  MP_TAC(SPEC_ALL DEDEKIND_ADIC_COMPLETION_RESIDUE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `adic_completion_ring r (P:A->bool)`
    FIELD_OF_FRACTIONS_FRACTION_RING) THEN
  ASM_SIMP_TAC[DVR_IMP_DEDEKIND; DEDEKIND_IMP_INTEGRAL_DOMAIN] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`adic_completion_ring r (P:A->bool)`; `kp:adic_number ring`;
    `jp:(num->A->bool)->adic_number`; `mp:(num->A->bool)->bool`; `c:real`;
    `f:adic_number->real`] DVR_ABSOLUTE_VALUE_UNITS) THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP ISOMORPHIC_RING_FINITENESS) THEN
  ASM_REWRITE_TAC[]);;

let DEDEKIND_ADIC_COMPLETION_FIELD_DENSE_TOPOLOGY = prove
 (`!r k (h:A->B) P kp jp mp c f.
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
        field_of_fractions (r,k) h /\
        kp = fraction_ring(adic_completion_ring r P) /\
        jp = ring_fractionate (adic_completion_ring r P)
               {a | ring_regular (adic_completion_ring r P) a} /\
        mp = ideal_generated (adic_completion_ring r P)
               (IMAGE (adic_completion_ring_map r P) P) /\
        &1 < c /\
        (!x. f x = if x = ring_0 kp then &0
                   else c zpow --(dedekind_valuation
                                   (adic_completion_ring r P,kp) jp mp x))
        ==> mtopology(absolute_value_metric kp f) closure_of
            IMAGE (fraction_field_map (r,k) h kp
                    (jp o adic_completion_ring_map r P))
                  (ring_carrier k) =
            ring_carrier kp`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPLICATE_TAC 4 DISCH_TAC THEN
  REPLICATE_TAC 3 (DISCH_THEN(ASSUME_TAC o SYM)) THEN DISCH_TAC THEN
  DISCH_THEN(LABEL_TAC "fdef") THEN
  MP_TAC(SPEC_ALL DEDEKIND_ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
  MP_TAC(SPEC_ALL DEDEKIND_ADIC_COMPLETION_FIELD) THEN
  MP_TAC(SPEC_ALL DEDEKIND_ADIC_COMPLETION) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `adic_completion_ring r (P:A->bool)`
    FIELD_OF_FRACTIONS_FRACTION_RING) THEN
  ASM_SIMP_TAC[DVR_IMP_DEDEKIND; DEDEKIND_IMP_INTEGRAL_DOMAIN] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  ASM_SIMP_TAC[METRIC_CLOSURE_OF; EXTENSION; IN_ELIM_THM;
    ABSOLUTE_VALUE_METRIC] THEN
  X_GEN_TAC `z:adic_number` THEN
  EQ_TAC THENL [SIMP_TAC[]; DISCH_TAC THEN ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`c:real`; `inv(e:real)`] REAL_ARCH_POW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_TAC `n:num`)] THEN
  MP_TAC(SPEC_ALL DEDEKIND_ADIC_COMPLETION_FIELD_DENSE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B` (X_CHOOSE_THEN `t:num->A->bool`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(t:num->A->bool) IN ring_carrier(adic_completion_ring r P)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_POW; SUBSET;
                  MAXIMAL_IMP_RING_IDEAL];
    ALL_TAC] THEN
  ABBREV_TAC
   `u = fraction_field_map (r,k) (h:A->B)
         (kp:adic_number ring)
         (jp o adic_completion_ring_map r P) (y:B)` THEN
  EXISTS_TAC `u:adic_number` THEN
  CONJ_TAC THENL [ASM_SMT_TAC[IN_IMAGE]; ALL_TAC] THEN
  ABBREV_TAC `w = (jp:(num->A->bool)->adic_number) t` THEN
  SUBGOAL_THEN
   `u IN ring_carrier(kp:adic_number ring) /\
    w IN ring_carrier kp /\ f w <= (c:real) zpow --(&n)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; field_of_fractions;
      RING_HOMOMORPHISM_IN_CARRIER; DVR_ABSOLUTE_VALUE_IDEAL_POW];
    ALL_TAC] THEN
  REMOVE_THEN "fdef" (K ALL_TAC) THEN
  ASM_SIMP_TAC[IN_MBALL; ABSOLUTE_VALUE_METRIC; RING_ADD;
    RING_RULE `ring_sub k (ring_add k a b) a = b:C`] THEN
  ASM_SMT_TAC[REAL_ZPOW_NEG; REAL_ZPOW_NUM; REAL_INV_INV;
    REAL_LT_INV2; REAL_LT_INV_EQ]);;
