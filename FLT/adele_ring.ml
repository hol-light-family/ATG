(* ========================================================================= *)
(* The adele ring of a number field.                                         *)
(* The general facts are in FLT/adeles_topology.ml: products of topological  *)
(* rings are topological rings (TOPOLOGICAL_RING_PRODUCT_RING,               *)
(* TOPOLOGICAL_RING_PROD_RING); the product topology is the restricted       *)
(* product topology with respect to the whole spaces                         *)
(* (RESTRICTED_PRODUCT_TOPOLOGY_TOPSPACE), so a countable product of second  *)
(* countable spaces is second countable (SECOND_COUNTABLE_PRODUCT_TOPOLOGY), *)
(* and so is a binary product (SECOND_COUNTABLE_PROD_TOPOLOGY). Section 1    *)
(* shows that the complex numbers are a topological ring for the euclidean   *)
(* topology (TOPOLOGICAL_RING_COMPLEX_RING), which is second countable and   *)
(* locally compact; free bases of the factors of a finite product ring give  *)
(* one of the product, and its trace and norm are the sum and the product of *)
(* those of the factors (FREE_BASIS_PRODUCT_RING,                            *)
(* ALGEBRA_TRACE_NORM_PRODUCT_RING).                                         *)
(*                                                                           *)
(* Section 2 gives the infinite adeles of a number field k in Neukirch's     *)
(* form K_R = (prod_g C)^+ (Algebraic Number Theory, ch. I, section 5):      *)
(* infinite_adele_ring k is the ring of the families z of complex numbers    *)
(* indexed by the complex embeddings g of k with z(cnj o g) = cnj(z g), a    *)
(* subring of the product ring (INFINITE_ADELE_RING), and k embeds in it     *)
(* diagonally by infinite_adele_map k                                        *)
(* (RING_MONOMORPHISM_INFINITE_ADELE_MAP). With the subspace topology        *)
(* infinite_adele_topology k of the product topology it is a Hausdorff,      *)
(* locally compact and second countable topological ring, closed in the      *)
(* product, in which the boxes {z | |z g| <= R} are compact                  *)
(* (COMPACT_IN_INFINITE_ADELE_BOX).                                          *)
(*                                                                           *)
(* Section 3 defines the adele ring adele_ring k, the product of the         *)
(* infinite adeles with the finite adeles of the ring of integers, with the  *)
(* product topology adele_topology k and the diagonal map adele_map k. It is *)
(* a topological ring in which k embeds                                      *)
(* (TOPOLOGICAL_RING_ADELE_RING, RING_MONOMORPHISM_ADELE_MAP), and it is     *)
(* second countable (SECOND_COUNTABLE_ADELE_TOPOLOGY). Section 4 shows that  *)
(* k is discrete in the adeles in this form: a compact set of adeles         *)
(* contains only finitely many elements of k (ADELE_MAP_FINITE_IN_COMPACT),  *)
(* using common denominators for compact sets of finite adeles               *)
(* (FINITE_ADELE_COMPACT_DENOMINATOR).                                       *)
(* Section 5 shows that the ring of integers is a lattice in K_R             *)
(* (INFINITE_ADELE_LATTICE), so every adele differs from an element of k by  *)
(* an element of a fixed compact set (ADELE_RING_COMPACT_COVER). At the end  *)
(* stand the units of the infinite adeles, the families z with every z g     *)
(* nonzero (RING_UNIT_INFINITE_ADELE_RING).                                  *)
(* ========================================================================= *)
(* Pruned for this repository: 37 of the 48 theorems of this file are kept.  *)

needs "FLT/adeles_topology.ml";;
needs "ANT/infinite_places.ml";;
needs "ANT/nf_valuation.ml";;

(* ------------------------------------------------------------------------- *)
(* Products (in FLT/adeles_topology.ml). The product ring of topological     *)
(* rings is a topological ring for the product topology, componentwise as    *)
(* for TOPOLOGICAL_GROUP_PRODUCT_GROUP, and similarly for the product of two *)
(* (prod_ring with prod_topology, where the paired operations split by FST   *)
(* and SND). The restricted product topology with respect to the whole       *)
(* spaces is the product topology (section 1 of adeles_topology.ml: the two  *)
(* agree on boxes all of whose factors lie in the u i, here the whole        *)
(* product), so countable products of second countable spaces are second     *)
(* countable. A base of a binary product is the products of base elements.   *)
(* The euclidean topology on the complex numbers is the topology of the      *)
(* absolute value norm, so the complex numbers form a topological ring       *)
(* (TOPOLOGICAL_RING_ABSOLUTE_VALUE); it is second countable by the rational *)
(* balls (UNIV_SECOND_COUNTABLE) and locally compact.                        *)
(* ------------------------------------------------------------------------- *)

let TOPOLOGICAL_RING_COMPLEX_RING = prove
 (`topological_ring complex_ring euclidean`,
  MP_TAC(ISPECL [`complex_ring`; `norm:complex->real`]
    TOPOLOGICAL_RING_ABSOLUTE_VALUE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FIELD_COMPLEX_RING; absolute_value; COMPLEX_RING_CLAUSES;
                NORM_POS_LE; COMPLEX_NORM_ZERO; COMPLEX_NORM_MUL;
                NORM_TRIANGLE];
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[GSYM MTOPOLOGY_EUCLIDEAN_METRIC] THEN AP_TERM_TAC THEN
    REWRITE_TAC[absolute_value_metric; euclidean_metric] THEN
    AP_TERM_TAC THEN ASM_SIMP_TAC[COMPLEX_RING_CLAUSES; PAIR_EQ; FUN_EQ_THM;
      FORALL_PAIR_THM; dist; ring_sub; complex_sub]]);;

(* ------------------------------------------------------------------------- *)
(* Free bases, trace and norm of finite product rings. Free bases of the     *)
(* factors of a finite product ring give a free basis of the product, of     *)
(* size the sum of their sizes (FREE_BASIS_PRODUCT_RING), indexed through an *)
(* enumeration of the pairs (i,j) with j < n i. A product over i INSERT s is *)
(* isomorphic to the binary product of the factor at i with the product over *)
(* s (RING_ISOMORPHISM_PRODUCT_RING_INSERT of Library/ringtheory.ml), so by  *)
(* induction from ALGEBRA_TRACE_NORM_PROD_RING of Library/ring_det.ml the    *)
(* trace and norm of a finite product of free algebras are the sum and       *)
(* product of those of the factors (ALGEBRA_TRACE_NORM_PRODUCT_RING).        *)
(* ------------------------------------------------------------------------- *)

let FREE_BASIS_PRODUCT_RING = prove
 (`!k (l:K->B ring) (h:K->A->B) s n g.
        FINITE s /\
        (!i. i IN s ==> ring_homomorphism(k,l i) (h i) /\
                        free_basis (k,l i) (h i) (n i) (g i))
        ==> ?b. free_basis (k,product_ring s l)
                 (\a. RESTRICTION s (\i. h i a)) (nsum s n) b`,
  let has_var s th =
    can (find_term (fun t -> is_var t && fst(dest_var t) = s)) (concl th) in
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `N = nsum s (n:K->num)` THEN
  SUBGOAL_THEN `{(i:K,j:num) | i IN s /\ j < n i} HAS_SIZE N` MP_TAC THENL
   [EXPAND_TAC "N" THEN
    SUBGOAL_THEN
     `{(i:K,j:num) | i IN s /\ j < n i} =
      UNIONS(IMAGE (\i. IMAGE (\j. (i,j)) {j | j < n i}) s)`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_UNIONS;
                  EXISTS_IN_IMAGE; IN_IMAGE; IN_ELIM_THM; PAIR_EQ] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[HAS_SIZE] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[FINITE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE;
                   FINITE_NUMSEG_LT];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) CARD_UNIONS_IMAGE o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT] THEN
      ASM_SMT_TAC[IN_IMAGE];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC NSUM_EQ THEN ASM_SMT_TAC[CARD_IMAGE_INJ;
      FINITE_NUMSEG_LT; CARD_NUMSEG_LT];
    DISCH_THEN(X_CHOOSE_THEN `f:num->K#num` STRIP_ASSUME_TAC o
      MATCH_MP HAS_SIZE_INDEX)] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FORALL_PAIR_THM; IN_ELIM_PAIR_THM]) THEN
  SUBGOAL_THEN
   `?fi:K#num->num. !i j. i IN s /\ j < n i
                          ==> fi(i,j) < N /\ (f:num->K#num)(fi(i,j)) = (i,j)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!x:K#num. ?m. FST x IN s /\ SND x < n(FST x)
                    ==> m < N /\ (f:num->K#num) m = x`
    MP_TAC THENL
     [REWRITE_TAC[FORALL_PAIR_THM] THEN
      ASM_MESON_TAC[];
      REWRITE_TAC[SKOLEM_THM; FORALL_PAIR_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!m. m < N ==> (fi:K#num->num)((f:num->K#num) m) = m`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `b = \m. RESTRICTION s
             (\i. if i = FST((f:num->K#num) m)
                  then (g:K->num->B) i (SND(f m))
                  else ring_0((l:K->B ring) i))` THEN
  EXISTS_TAC `b:num->K->B` THEN
  SUBGOAL_THEN
   `!m. m < N ==> (b:num->K->B) m IN ring_carrier(product_ring s l)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[PRODUCT_RING; RESTRICTION_IN_CARTESIAN_PRODUCT; RING_0;
     free_basis];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!D. (!m. m < N ==> D m IN ring_carrier k)
        ==> ring_sum (product_ring s l) {m | m < N}
             (\m. ring_mul (product_ring s l)
                   (RESTRICTION s (\i. (h:K->A->B) i (D m))) (b m)) =
            RESTRICTION s
             (\i. ring_sum (l i) {j | j < n i}
                   (\j. ring_mul (l i) (h i (D((fi:K#num->num)(i,j))))
                                  ((g:K->num->B) i j)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `D:num->A` THEN DISCH_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_PRODUCT_RING o
      lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      ASM_SMT_TAC[RING_MUL; PRODUCT_RING; RESTRICTION_IN_CARTESIAN_PRODUCT;
        RING_HOMOMORPHISM_IN_CARRIER];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum ((l:K->B ring) i) {m | m < N}
       (\m. if i = FST((f:num->K#num) m)
            then ring_mul (l i) ((h:K->A->B) i (D m))
                          ((g:K->num->B) i (SND(f m)))
            else ring_0 (l i))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `m:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      EXPAND_TAC "b" THEN ASM_REWRITE_TAC[PRODUCT_RING; RESTRICTION] THEN
      ASM_SMT_TAC[RING_MUL_RZERO; RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM RING_SUM_RESTRICT_SET] THEN
    SUBGOAL_THEN
     `{j | j < n i} =
      IMAGE (\m. SND((f:num->K#num) m))
            {m | m IN {m | m < N} /\ (i:K) = FST(f m)}`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[IN_IMAGE];
      ALL_TAC] THEN
    ASM_SMT_TAC[RING_SUM_IMAGE; RING_SUM_EQ; o_THM];
    ALL_TAC] THEN
  REWRITE_TAC[free_basis] THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    X_GEN_TAC `x:K->B` THEN
    DISCH_THEN(STRIP_ASSUME_TAC o
      REWRITE_RULE[PRODUCT_RING; IN_CARTESIAN_PRODUCT]) THEN
    SUBGOAL_THEN
     `!i. i IN s
          ==> ?c. (!j. j < n i ==> c j IN ring_carrier k) /\
                  (x:K->B) i =
                  ring_sum (l i) {j | j < n i}
                   (\j. ring_mul (l i) ((h:K->A->B) i (c j))
                                       ((g:K->num->B) i j))`
    MP_TAC THENL
     [ASM_SMT_TAC[free_basis];
      DISCH_THEN(X_CHOOSE_TAC `c:K->num->A` o
        REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])] THEN
    EXISTS_TAC `\m. (c:K->num->A) (FST((f:num->K#num) m)) (SND(f m))` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `\m. (c:K->num->A) (FST((f:num->K#num) m)) (SND(f m))` o
     check (fun th -> is_forall(concl th) &&
       has_var "D" th)) THEN
    ASM_SMT_TAC[RESTRICTION_UNIQUE_ALT; RING_SUM_EQ];
    X_GEN_TAC `D:num->A` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `D:num->A` o
     check (fun th -> is_forall(concl th) &&
       has_var "D" th)) THEN
    ASM_REWRITE_TAC[PRODUCT_RING; RESTRICTION_EXTENSION] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!i j. i IN s /\ j < n i ==> (D:num->A)((fi:K#num->num)(i,j)) = ring_0
       (k:A ring)`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:K` o check (fun th ->
        is_forall(concl th) &&
        has_var "D" th &&
        has_var "fi" th)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`(h:K->A->B) i`; `k:A ring`; `(l:K->B ring) i`;
                     `(n:K->num) i`; `(g:K->num->B) i`;
                     `\j. (D:num->A)((fi:K#num->num)(i,j))`]
        FREE_BASIS_INDEPENDENT) THEN
      ASM_SMT_TAC[];
      ASM_SMT_TAC[]]]);;

let ALGEBRA_TRACE_NORM_PRODUCT_RING = prove
 (`!k (l:K->B ring) (h:K->A->B) s x.
        FINITE s /\
        (!i. i IN s ==> ring_homomorphism(k,l i) (h i) /\
                        ?n g. free_basis (k,l i) (h i) n g) /\
        x IN ring_carrier(product_ring s l)
        ==> algebra_trace (k,product_ring s l)
             (\a. RESTRICTION s (\i. h i a)) x =
            ring_sum k s (\i. algebra_trace (k,l i) (h i) (x i)) /\
            algebra_norm (k,product_ring s l)
             (\a. RESTRICTION s (\i. h i a)) x =
            ring_product k s (\i. algebra_norm (k,l i) (h i) (x i))`,
  let has_const s th =
    can (find_term (fun t -> is_const t && fst(dest_const t) = s))
        (concl th) in
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY; RING_SUM_CLAUSES; RING_PRODUCT_CLAUSES] THEN
  X_GEN_TAC `x:K->B` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:K->B ring`; `h:K->A->B`; `{}:K->bool`;
                 `\i:K. 0`; `\i:K. (ARB:num->B)`] FREE_BASIS_PRODUCT_RING) THEN
  REWRITE_TAC[FINITE_EMPTY; NOT_IN_EMPTY; NSUM_CLAUSES] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:num->K->B`) THEN
  SUBGOAL_THEN
   `ring_homomorphism(k,product_ring {} (l:K->B ring))
     (\a. RESTRICTION {} (\i. (h:K->A->B) i a))`
  ASSUME_TAC THENL
   [REWRITE_TAC[RING_HOMOMORPHISM_COMPONENTWISE; NOT_IN_EMPTY; SUBSET;
                FORALL_IN_IMAGE; RESTRICTION_IN_EXTENSIONAL];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP FREE_BASIS_PROJECTIVE o
    CONJ th)) THEN
  ASM_SIMP_TAC[ALGEBRA_TRACE_PROJECTIVE_BASIS; ALGEBRA_NORM_PROJECTIVE_BASIS;
    LT; EMPTY_GSPEC; RING_SUM_CLAUSES; RING_DET_EMPTY];
    MAP_EVERY X_GEN_TAC [`i:K`; `s:K->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  DISCH_TAC THEN X_GEN_TAC `x:K->B` THEN DISCH_TAC THEN
  REMOVE_THEN "ih" MP_TAC THEN
  ANTS_TAC THENL [ASM_MESON_TAC[IN_INSERT]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `RESTRICTION s (x:K->B)`) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `(x:K->B) IN ring_carrier(product_ring (i INSERT s) l)` THEN
    ASM_SIMP_TAC[PRODUCT_RING; IN_CARTESIAN_PRODUCT;
      RESTRICTION_IN_CARTESIAN_PRODUCT; IN_INSERT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum k s (\j. algebra_trace (k,(l:K->B ring) j) ((h:K->A->B) j)
                       (RESTRICTION s (x:K->B) j)) =
    ring_sum k s (\j. algebra_trace (k,l j) (h j) (x j)) /\
    ring_product k s (\j. algebra_norm (k,(l:K->B ring) j) ((h:K->A->B) j)
                       (RESTRICTION s (x:K->B) j)) =
    ring_product k s (\j. algebra_norm (k,l j) (h j) (x j))`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SIMP_TAC[RESTRICTION];
    STRIP_TAC] THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM;
      SKOLEM_THM;
    TAUT `p ==> q /\ r <=> (p ==> q) /\ (p ==> r)`; FORALL_AND_THM] o
    check (fun th -> is_forall(concl th) &&
      has_const "free_basis" th)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:K->B ring`; `h:K->A->B`; `(i:K) INSERT s`;
                 `n:K->num`; `g:K->num->B`] FREE_BASIS_PRODUCT_RING) THEN
  ASM_SIMP_TAC[FINITE_INSERT] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:num->K->B`) THEN
  MP_TAC(SPEC_ALL FREE_BASIS_PRODUCT_RING) THEN
  ASM_SIMP_TAC[IN_INSERT] THEN
  DISCH_THEN(X_CHOOSE_TAC `b':num->K->B`) THEN
    SUBGOAL_THEN
   `ring_isomorphism
     (product_ring (i INSERT s) l,prod_ring ((l:K->B ring) i)
       (product_ring s l))
     (\x:K->B. x i,RESTRICTION s x)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_ISOMORPHISM_PRODUCT_RING_INSERT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(k,product_ring s (l:K->B ring))
     (\a. RESTRICTION s (\i. (h:K->A->B) i a)) /\
    ring_homomorphism(k,product_ring (i INSERT s) l)
     (\a. RESTRICTION (i INSERT s) (\i. h i a))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE;
      RESTRICTION_IN_EXTENSIONAL; RESTRICTION; IN_INSERT; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x:K->B. x i,RESTRICTION s x) o
    (\a. RESTRICTION (i INSERT s) (\i. (h:K->A->B) i a)) =
    (\a. h i a,RESTRICTION s (\i. h i a))`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; PAIR_EQ] THEN ASM_SMT_TAC[RESTRICTION];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\a. RESTRICTION (i INSERT s) (\i. (h:K->A->B) i a)`;
    `\a. (h:K->A->B) i a,RESTRICTION s (\i. h i a)`;
    `I:A->A`; `\x:K->B. x i,RESTRICTION s x`;
    `k:A ring`; `product_ring (i INSERT s) (l:K->B ring)`;
    `k:A ring`; `prod_ring ((l:K->B ring) i) (product_ring s l)`;
    `nsum ((i:K) INSERT s) n`; `b:num->K->B`; `x:K->B`]
   ALGEBRA_TRACE_NORM_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_HOMOMORPHISM_I; I_THM] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_HOMOMORPHISM_PAIRWISE; o_DEF; ETA_AX; IN_INSERT];
      ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      ASM_SMT_TAC[o_THM];
      ASM_SMT_TAC[FREE_BASIS_ISOMORPHIC_IMAGE]];
    REWRITE_TAC[I_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o SYM))] THEN
    MP_TAC(ISPECL
   [`(h:K->A->B) i`; `\a. RESTRICTION s (\i. (h:K->A->B) i a)`;
    `k:A ring`; `(l:K->B ring) i`; `product_ring s (l:K->B ring)`;
    `(x:K->B) i`; `RESTRICTION s (x:K->B)`] ALGEBRA_TRACE_NORM_PROD_RING) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[IN_INSERT] THEN REPEAT CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC
       [`(n:K->num) i`; `(g:K->num->B) i`;
        `\j y. basis_coordinates (k,(l:K->B ring) i) ((h:K->A->B) i)
                 ((n:K->num) i) ((g:K->num->B) i) y j`] THEN
      MATCH_MP_TAC FREE_BASIS_PROJECTIVE THEN ASM_SIMP_TAC[IN_INSERT];
      ASM_SMT_TAC[FREE_BASIS_PROJECTIVE];
      UNDISCH_TAC `(x:K->B) IN ring_carrier(product_ring (i INSERT s) l)` THEN
      SIMP_TAC[PRODUCT_RING; IN_CARTESIAN_PRODUCT; IN_INSERT];
      UNDISCH_TAC `(x:K->B) IN ring_carrier(product_ring (i INSERT s) l)` THEN
      ASM_SIMP_TAC[PRODUCT_RING; IN_CARTESIAN_PRODUCT;
        RESTRICTION_IN_CARTESIAN_PRODUCT; IN_INSERT]];
    DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o BETA_RULE))] THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES; RING_PRODUCT_CLAUSES;
               ALGEBRA_TRACE_NORM_IN_CARRIER]]);;

(* ------------------------------------------------------------------------- *)
(* The infinite adeles (Neukirch, ch. I, section 5). For a number field k    *)
(* the complex embeddings g, the ring homomorphisms k -> C, come in          *)
(* conjugate pairs g and cnj o g (restricted to the carrier,                 *)
(* ANT/infinite_places.ml), with the real embeddings as fixed points. The    *)
(* infinite adeles are the families z of complex numbers indexed by the      *)
(* embeddings with z(cnj o g) = cnj(z g), Neukirch's K_R; they are closed    *)
(* under the pointwise operations because cnj is a ring homomorphism, so     *)
(* they are a subring of the product ring (SUBRING_INFINITE_ADELES). Every x *)
(* IN k gives the family of its conjugates g x, a ring homomorphism into the *)
(* infinite adeles, injective since some embedding exists and embeddings are *)
(* injective. The topology is the subspace topology of the product of copies *)
(* of C: the infinite adeles are the set where the continuous maps z |->     *)
(* z(cnj o g) and z |-> cnj(z g) agree, so they are closed                   *)
(* (CLOSED_IN_CONTINUOUS_MAPS_EQ), hence locally compact; the closed boxes   *)
(* of radius R are compact by Tychonoff.                                     *)
(* ------------------------------------------------------------------------- *)

let infinite_adele_ring = new_definition
 `infinite_adele_ring (k:A ring) =
        subring_generated
         (product_ring (complex_embeddings k) (\g. complex_ring))
         {z | z IN cartesian_product (complex_embeddings k) (\g. (:complex)) /\
              !g. g IN complex_embeddings k
                  ==> z (RESTRICTION (ring_carrier k) (cnj o g)) = cnj(z g)}`;;

let SUBRING_INFINITE_ADELES = prove
 (`!k:A ring.
        {z | z IN cartesian_product (complex_embeddings k) (\g. (:complex)) /\
             !g. g IN complex_embeddings k
                 ==> z (RESTRICTION (ring_carrier k) (cnj o g)) = cnj(z g)}
        subring_of product_ring (complex_embeddings k) (\g. complex_ring)`,
  GEN_TAC THEN
  SIMP_TAC[subring_of; PRODUCT_RING; COMPLEX_RING_CLAUSES; SUBSET; IN_ELIM_THM;
    RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV; RESTRICTION;
    COMPLEX_EMBEDDINGS_CNJ; CNJ_CX; CNJ_NEG; CNJ_ADD; CNJ_MUL]);;

let INFINITE_ADELE_RING = prove
 (`(!k:A ring.
        ring_carrier(infinite_adele_ring k) =
        {z | z IN cartesian_product (complex_embeddings k) (\g. (:complex)) /\
             !g. g IN complex_embeddings k
                 ==> z (RESTRICTION (ring_carrier k) (cnj o g)) = cnj(z g)}) /\
   (!k:A ring.
        ring_0(infinite_adele_ring k) =
        RESTRICTION (complex_embeddings k) (\g. Cx(&0))) /\
   (!k:A ring.
        ring_1(infinite_adele_ring k) =
        RESTRICTION (complex_embeddings k) (\g. Cx(&1))) /\
   (!k:A ring.
        ring_neg(infinite_adele_ring k) =
        \z. RESTRICTION (complex_embeddings k) (\g. --(z g))) /\
   (!k:A ring.
        ring_add(infinite_adele_ring k) =
        \z w. RESTRICTION (complex_embeddings k) (\g. z g + w g)) /\
   (!k:A ring.
        ring_mul(infinite_adele_ring k) =
        \z w. RESTRICTION (complex_embeddings k) (\g. z g * w g))`,
  SIMP_TAC[infinite_adele_ring; CARRIER_SUBRING_GENERATED_SUBRING;
    SUBRING_INFINITE_ADELES] THEN
  REWRITE_TAC[SUBRING_GENERATED; PRODUCT_RING; COMPLEX_RING_CLAUSES]);;

let INFINITE_ADELE_RING_SUB = prove
 (`!k:A ring.
        ring_sub (infinite_adele_ring k) =
        \z w. RESTRICTION (complex_embeddings k) (\g. z g - w g)`,
  SIMP_TAC[FUN_EQ_THM; ring_sub; INFINITE_ADELE_RING; RESTRICTION;
    complex_sub]);;

let infinite_adele_map = new_definition
 `infinite_adele_map (k:A ring) x =
        RESTRICTION (complex_embeddings k) (\g. g x)`;;

let RING_HOMOMORPHISM_INFINITE_ADELE_MAP = prove
 (`!k:A ring.
        ring_homomorphism(k,infinite_adele_ring k) (infinite_adele_map k)`,
  GEN_TAC THEN
  SIMP_TAC[ring_homomorphism; INFINITE_ADELE_RING; SUBSET; FORALL_IN_IMAGE;
    IN_ELIM_THM; infinite_adele_map; RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV;
    RESTRICTION; COMPLEX_EMBEDDINGS_CNJ; o_THM; RESTRICTION_EXTENSION] THEN
  REWRITE_TAC[complex_embeddings; IN_ELIM_THM] THEN
  REWRITE_TAC[ring_homomorphism; COMPLEX_RING_CLAUSES] THEN SIMP_TAC[]);;

let RING_MONOMORPHISM_INFINITE_ADELE_MAP = prove
 (`!k:A ring.
        number_field k
        ==> ring_monomorphism(k,infinite_adele_ring k) (infinite_adele_map k)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[RING_MONOMORPHISM_ALT; RING_HOMOMORPHISM_INFINITE_ADELE_MAP] THEN
  X_GEN_TAC `x:A` THEN
  REWRITE_TAC[INFINITE_ADELE_RING; infinite_adele_map;
              RESTRICTION_EXTENSION] THEN
  ASM_SMT_TAC[COMPLEX_EMBEDDINGS_NONEMPTY; COMPLEX_EMBEDDINGS_MONOMORPHISM;
    NUMBER_FIELD_IMP_FIELD;
    RING_MONOMORPHISM_EQ_0; COMPLEX_RING_CLAUSES]);;

let infinite_adele_topology = new_definition
 `infinite_adele_topology (k:A ring) =
        subtopology (product_topology (complex_embeddings k) (\g. euclidean))
                    (ring_carrier(infinite_adele_ring k))`;;

let TOPOLOGICAL_RING_INFINITE_ADELE_RING = prove
 (`!k:A ring.
        topological_ring (infinite_adele_ring k) (infinite_adele_topology k)`,
  ASM_SMT_TAC[infinite_adele_topology; INFINITE_ADELE_RING; infinite_adele_ring;
    TOPOLOGICAL_RING_SUBRING; SUBRING_INFINITE_ADELES;
    TOPOLOGICAL_RING_PRODUCT_RING; TOPOLOGICAL_RING_COMPLEX_RING]);;

let TOPSPACE_INFINITE_ADELE_TOPOLOGY = prove
 (`!(l:B ring). topspace(infinite_adele_topology l) =
                ring_carrier(infinite_adele_ring l)`,
  REWRITE_TAC[REWRITE_RULE[topological_ring]
    TOPOLOGICAL_RING_INFINITE_ADELE_RING]);;

let CLOSED_IN_INFINITE_ADELES = prove
 (`!k:A ring.
        closed_in (product_topology (complex_embeddings k) (\g. euclidean))
                  (ring_carrier(infinite_adele_ring k))`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `ring_carrier(infinite_adele_ring k) =
    INTERS
     (topspace(product_topology (complex_embeddings k) (\g. euclidean)) INSERT
      {{z | z IN topspace(product_topology (complex_embeddings k)
                           (\g. euclidean)) /\
            (\z. z (RESTRICTION (ring_carrier k) (cnj o g))) z =
            (\z. cnj(z g)) z} | g | (g:A->complex) IN complex_embeddings k})`
  SUBST1_TAC THENL
   [REWRITE_TAC[INFINITE_ADELE_RING; TOPSPACE_PRODUCT_TOPOLOGY; o_DEF;
                TOPSPACE_EUCLIDEAN; INTERS_INSERT; INTERS_GSPEC] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC CLOSED_IN_INTERS THEN
  REWRITE_TAC[NOT_INSERT_EMPTY; FORALL_IN_INSERT; CLOSED_IN_TOPSPACE;
    FORALL_IN_GSPEC] THEN
  X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
  MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAPS_EQ THEN
  EXISTS_TAC `euclidean:complex topology` THEN
  REWRITE_TAC[HAUSDORFF_SPACE_EUCLIDEAN] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[CONTINUOUS_MAP_PRODUCT_PROJECTION; COMPLEX_EMBEDDINGS_CNJ];
    ASM_SMT_TAC[o_DEF; CONTINUOUS_MAP_COMPOSE;
      CONTINUOUS_MAP_PRODUCT_PROJECTION; CONTINUOUS_MAP_EUCLIDEAN_EUCLIDEAN;
      CONTINUOUS_ON_CNJ]]);;

let HAUSDORFF_SPACE_INFINITE_ADELE_TOPOLOGY = prove
 (`!k:A ring. hausdorff_space (infinite_adele_topology k)`,
  ASM_SMT_TAC[infinite_adele_topology; HAUSDORFF_SPACE_SUBTOPOLOGY;
    HAUSDORFF_SPACE_PRODUCT_TOPOLOGY; HAUSDORFF_SPACE_EUCLIDEAN]);;

let LOCALLY_COMPACT_SPACE_INFINITE_ADELE_TOPOLOGY = prove
 (`!k:A ring.
        number_field k
        ==> locally_compact_space (infinite_adele_topology k)`,
  ASM_SIMP_TAC[infinite_adele_topology; LOCALLY_COMPACT_SPACE_CLOSED_SUBSET;
    CLOSED_IN_INFINITE_ADELES; LOCALLY_COMPACT_SPACE_PRODUCT_TOPOLOGY;
    LOCALLY_COMPACT_SPACE_EUCLIDEAN; FINITE_RESTRICT;
    FINITE_COMPLEX_EMBEDDINGS]);;

let SECOND_COUNTABLE_INFINITE_ADELE_TOPOLOGY = prove
 (`!k:A ring.
        number_field k
        ==> second_countable (infinite_adele_topology k)`,
  ASM_SMT_TAC[infinite_adele_topology; SECOND_COUNTABLE_SUBTOPOLOGY;
    SECOND_COUNTABLE_PRODUCT_TOPOLOGY; SECOND_COUNTABLE_EUCLIDEAN;
    FINITE_IMP_COUNTABLE; FINITE_COMPLEX_EMBEDDINGS]);;

let COMPACT_IN_INFINITE_ADELE_BOX = prove
 (`!k:A ring R.
        compact_in (infinite_adele_topology k)
         {z | z IN ring_carrier(infinite_adele_ring k) /\
              !g. g IN complex_embeddings k ==> norm(z g) <= R}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[infinite_adele_topology;
    COMPACT_IN_SUBTOPOLOGY] THEN
  CONJ_TAC THENL [ALL_TAC; SET_TAC[]] THEN
  SUBGOAL_THEN
   `{z | z IN ring_carrier(infinite_adele_ring k) /\
         !g. g IN complex_embeddings k ==> norm(z g) <= R} =
    ring_carrier(infinite_adele_ring k) INTER
    cartesian_product (complex_embeddings k)
                      (\g:A->complex. cball(vec 0:complex,R))`
  SUBST1_TAC THENL
   [REWRITE_TAC[INFINITE_ADELE_RING] THEN
    ASM_SMT_TAC[IN_CARTESIAN_PRODUCT; IN_CBALL_0];
    ASM_SMT_TAC[CLOSED_INTER_COMPACT_IN; CLOSED_IN_INFINITE_ADELES;
      COMPACT_IN_CARTESIAN_PRODUCT; COMPACT_IN_EUCLIDEAN; COMPACT_CBALL]]);;

(* An open set of the infinite adeles contains, around each of its points z, *)
(* all w with norm(w g - z g) < e for every embedding g, for some e > 0      *)
(* (INFINITE_ADELE_TOPOLOGY_NEIGHBOURHOOD).                                  *)
let INFINITE_ADELE_TOPOLOGY_NEIGHBOURHOOD = prove
 (`!k:A ring u z.
        number_field k /\ open_in (infinite_adele_topology k) u /\ z IN u
        ==> ?e. &0 < e /\
                !w. w IN ring_carrier(infinite_adele_ring k) /\
                    (!g. g IN complex_embeddings k ==> norm(w g - z g) < e)
                    ==> w IN u`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[infinite_adele_topology; OPEN_IN_SUBTOPOLOGY] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `t:((A->complex)->complex)->bool` STRIP_ASSUME_TAC)
   ASSUME_TAC)) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `z:(A->complex)->complex` o
    GEN_REWRITE_RULE I [OPEN_IN_PRODUCT_TOPOLOGY_ALT]) THEN
  ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:(A->complex)->complex->bool`
    STRIP_ASSUME_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[]) THEN
  SUBGOAL_THEN
   `!g. g IN complex_embeddings k
        ==> ?d. &0 < d /\
                ball((z:(A->complex)->complex) g,d) SUBSET v g`
  MP_TAC THENL
   [ASM_SMT_TAC[OPEN_IN; IN_CARTESIAN_PRODUCT; OPEN_CONTAINS_BALL];
    DISCH_THEN(X_CHOOSE_TAC `d:(A->complex)->real` o
      REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])] THEN
  EXISTS_TAC `inf(IMAGE (d:(A->complex)->real) (complex_embeddings k))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_INF_FINITE; FORALL_IN_IMAGE; FINITE_IMAGE;
      FINITE_COMPLEX_EMBEDDINGS; IMAGE_EQ_EMPTY; COMPLEX_EMBEDDINGS_NONEMPTY];
      ALL_TAC] THEN
  X_GEN_TAC `w:(A->complex)->complex` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[IN_INTER] THEN
  UNDISCH_TAC
   `cartesian_product (complex_embeddings k) v SUBSET
    (t:((A->complex)->complex)->bool)` THEN
  REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN CONJ_TAC THENL
   [UNDISCH_TAC `(w:(A->complex)->complex) IN
                 ring_carrier(infinite_adele_ring k)` THEN
    ASM_SIMP_TAC[INFINITE_ADELE_RING; IN_ELIM_THM; cartesian_product];
    X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:A->complex` o
      check (fun th -> is_forall(concl th) &&
                       can (find_term (fun t -> is_const t &&
                                       fst(dest_const t) = "ball"))
                           (concl th))) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    REWRITE_TAC[SUBSET; IN_BALL; dist] THEN DISCH_THEN MATCH_MP_TAC THEN
    ONCE_REWRITE_TAC[NORM_SUB] THEN
    TRANS_TAC REAL_LTE_TRANS
     `inf(IMAGE (d:(A->complex)->real) (complex_embeddings k))` THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPEC `IMAGE (d:(A->complex)->real) (complex_embeddings k)`
      INF_FINITE) THEN
    ASM_SIMP_TAC[FORALL_IN_IMAGE; FINITE_IMAGE; FINITE_COMPLEX_EMBEDDINGS;
      IMAGE_EQ_EMPTY; COMPLEX_EMBEDDINGS_NONEMPTY]]);;

(* ------------------------------------------------------------------------- *)
(* The adele ring. The adeles of k are the pairs of an infinite adele and a  *)
(* finite adele of the ring of integers O_k (finite_adele_ring of            *)
(* FLT/adeles.ml, for the Dedekind domain O_k with field of fractions k      *)
(* along I, RING_OF_INTEGERS_FRACTION_FIELD), with the componentwise ring    *)
(* structure (prod_ring) and the product topology, and k embeds diagonally.  *)
(* It is second countable because the two factors are, O_k being             *)
(* countable as the image of the integer coefficient vectors on an integral  *)
(* basis (COUNTABLE_RING_OF_INTEGERS, with COUNTABLE_RESTRICTED_FUNSPACE).   *)
(* ------------------------------------------------------------------------- *)

let adele_ring = new_definition
 `adele_ring (k:A ring) =
        prod_ring (infinite_adele_ring k)
                  (finite_adele_ring (ring_of_integers k))`;;

let adele_topology = new_definition
 `adele_topology (k:A ring) =
        prod_topology (infinite_adele_topology k)
                      (finite_adele_topology (ring_of_integers k))`;;

let adele_map = new_definition
 `adele_map (k:A ring) x =
        infinite_adele_map k x,finite_adele_map (ring_of_integers k,k) I x`;;

(* The type of an adele of a number field k:A ring, and of an idele.         *)
new_type_abbrev("adele",`:((A->complex)->complex)#finite_adele`);;

let TOPOLOGICAL_RING_ADELE_RING = prove
 (`!k:A ring.
        number_field k ==> topological_ring (adele_ring k) (adele_topology k)`,
  SIMP_TAC[adele_ring; adele_topology; TOPOLOGICAL_RING_PROD_RING;
           TOPOLOGICAL_RING_INFINITE_ADELE_RING;
           TOPOLOGICAL_RING_FINITE_ADELE_RING; DEDEKIND_RING_OF_INTEGERS]);;

let TOPSPACE_ADELE_TOPOLOGY = prove
 (`!k:A ring.
        number_field k
        ==> topspace(adele_topology k) = ring_carrier(adele_ring k)`,
  SIMP_TAC[REWRITE_RULE[topological_ring] TOPOLOGICAL_RING_ADELE_RING]);;

let RING_MONOMORPHISM_ADELE_MAP = prove
 (`!k:A ring.
        number_field k ==> ring_monomorphism(k,adele_ring k) (adele_map k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `adele_map (k:A ring) =
    \x. infinite_adele_map k x,finite_adele_map (ring_of_integers k,k) I x`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; adele_map]; ALL_TAC] THEN
  REWRITE_TAC[RING_MONOMORPHISM_ALT; adele_ring; RING_HOMOMORPHISM_PAIRED;
              ETA_AX] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_FINITE_ADELE_MAP; PROD_RING;
    RING_MONOMORPHISM_INFINITE_ADELE_MAP; RING_MONOMORPHISM_ALT;
      RING_OF_INTEGERS_FRACTION_FIELD]);;

let SECOND_COUNTABLE_ADELE_TOPOLOGY = prove
 (`!k:A ring. number_field k ==> second_countable (adele_topology k)`,
  ASM_SMT_TAC[adele_topology; SECOND_COUNTABLE_PROD_TOPOLOGY;
    SECOND_COUNTABLE_INFINITE_ADELE_TOPOLOGY;
    SECOND_COUNTABLE_FINITE_ADELE_TOPOLOGY; DEDEKIND_RING_OF_INTEGERS;
    COUNTABLE_RING_OF_INTEGERS]);;

(* ------------------------------------------------------------------------- *)
(* The two parts of a unit of the adele ring are units.                      *)
(* ------------------------------------------------------------------------- *)

let IDELE_FINITE_PART = prove
 (`!k:A ring u.
        ring_unit (adele_ring k) u
        ==> ring_unit (infinite_adele_ring k) (FST u) /\
            ring_unit (finite_adele_ring (ring_of_integers k)) (SND u)`,
  ASM_SMT_TAC[adele_ring; RING_UNIT_PROD_RING]);;

let ADELE_RING_UNIT_SND = prove
 (`!(k:A ring)
    (x:adele).
        ring_unit (adele_ring k) x
        ==> ring_unit (finite_adele_ring(ring_of_integers k)) (SND x)`,
  ASM_SMT_TAC[adele_ring; RING_UNIT_PROD_RING]);;

(* ------------------------------------------------------------------------- *)
(* Discreteness. Finitely many finite adeles have a common denominator d IN  *)
(* r, the product of their denominators (FINITE_ADELE_COMMON_DENOMINATOR,    *)
(* from FINITE_ADELE_DENOMINATOR).                                           *)
(* A compact set of finite adeles is covered by finitely many of the open    *)
(* sets a + O-hat with a in it, so it has a common denominator too           *)
(* (FINITE_ADELE_COMPACT_DENOMINATOR); both theorems are in                  *)
(* FLT/adeles_topology.ml. Now let c be compact in the adeles.               *)
(* Its infinite parts are bounded, |z g| <= B, since each z |-> z g is       *)
(* continuous into C, and its finite parts have a common denominator d IN    *)
(* O_k. So for x IN k with adele_map k x IN c, d x lies in O_k               *)
(* (FINITE_ADELE_MAP_INTEGRAL) with all conjugates at most B times the       *)
(* largest |g d|; there are finitely many such d x (Northcott,               *)
(* RING_OF_INTEGERS_BOUNDED_CONJUGATES_FINITE), hence finitely many x.       *)
(* ------------------------------------------------------------------------- *)

let ADELE_MAP_FINITE_IN_COMPACT = prove
 (`!k:A ring c.
        number_field k /\ compact_in (adele_topology k) c
        ==> FINITE {x | x IN ring_carrier k /\ adele_map k x IN c}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?B. !x. x IN ring_carrier k /\ adele_map k x IN c
            ==> !g. g IN complex_embeddings k ==> norm((g:A->complex) x) <= B`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!g. g IN complex_embeddings k
          ==> ?b. !x. x IN ring_carrier k /\ adele_map k x IN c
                      ==> norm((g:A->complex) x) <= b`
    MP_TAC THENL
     [X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`adele_topology (k:A ring)`; `euclidean:complex topology`;
        `\a:adele. FST a (g:A->complex)`; `c:adele->bool`]
       IMAGE_COMPACT_IN) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `(\a:adele. FST a (g:A->complex)) = (\z. z g) o FST`
        SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
        EXISTS_TAC `infinite_adele_topology (k:A ring)` THEN
        ASM_SIMP_TAC[adele_topology; CONTINUOUS_MAP_FST;
          infinite_adele_topology; CONTINUOUS_MAP_FROM_SUBTOPOLOGY;
          CONTINUOUS_MAP_PRODUCT_PROJECTION];
        REWRITE_TAC[COMPACT_IN_EUCLIDEAN] THEN
        DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
        REWRITE_TAC[bounded; FORALL_IN_IMAGE] THEN
        MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:real` THEN
        DISCH_TAC THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `adele_map (k:A ring) x`) THEN
        ASM_REWRITE_TAC[adele_map; infinite_adele_map; RESTRICTION]];
      GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
      REWRITE_TAC[SKOLEM_THM] THEN
      DISCH_THEN(X_CHOOSE_TAC `b:(A->complex)->real`) THEN
      MP_TAC(ISPECL [`b:(A->complex)->real`; `complex_embeddings(k:A ring)`]
        UPPER_BOUND_FINITE_SET_REAL) THEN
      ASM_SMT_TAC[FINITE_COMPLEX_EMBEDDINGS]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`;
                 `IMAGE SND (c:adele->bool)`]
    FINITE_ADELE_COMPACT_DENOMINATOR) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[IMAGE_COMPACT_IN; adele_topology; CONTINUOUS_MAP_SND];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_IN_IMAGE; I_THM; RING_OF_INTEGERS] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`\g:A->complex. norm(g (d:A))`;
                 `complex_embeddings(k:A ring)`]
    UPPER_BOUND_FINITE_SET_REAL) THEN
  ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS] THEN
  DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `IMAGE (\y. ring_mul k (ring_inv k d) y)
          {y | y IN ring_carrier(ring_of_integers k) /\
               !g. g IN complex_embeddings k
                   ==> norm((g:A->complex) y) <= C * B}` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE; RING_OF_INTEGERS_BOUNDED_CONJUGATES_FINITE];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE] THEN
  X_GEN_TAC `x:A` THEN STRIP_TAC THEN
  EXISTS_TAC `ring_mul k d x:A` THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV;
                 NUMBER_FIELD_IMP_FIELD; RING_MUL_LID];
    ASM_SMT_TAC[adele_map; RING_HOMOMORPHISM_FINITE_ADELE_MAP;
      RING_HOMOMORPHISM_MUL; FINITE_ADELE_MAP_INTEGRAL; RING_MUL; IMAGE_I];
    ASM_SMT_TAC[COMPLEX_EMBEDDINGS_NORM_MUL; REAL_LE_MUL2; NORM_POS_LE]]);;

(* ------------------------------------------------------------------------- *)
(* Compact cover of A_K / k. Let w be an integral basis of O_k and e_0, ..., *)
(* e_(n-1) the embeddings. The matrix M = (e_i(w_j)) has det M^2 = d_K,      *)
(* which is nonzero (NUMBER_FIELD_DISCRIMINANT_EMBEDDINGS,                   *)
(* NUMBER_FIELD_DISCRIMINANT_NONZERO), so for z IN K_R the system M t =      *)
(* (z(e_i)) has a solution t, by the adjugate (COMPLEX_MATRIX_SOLVE, from    *)
(* RING_DET_ADJUGATE_ROWS). The solution is real: conjugation of the         *)
(* embeddings permutes the rows of M and the entries z(e_i) by conjugating   *)
(* them, so cnj o t is a solution too, and M is injective                    *)
(* (COMPLEX_MATRIX_SOLVE_UNIQUE, from RING_DET_DEPENDENT_COLUMNS): z has     *)
(* unique real coordinates t in the basis w                                  *)
(* (INFINITE_ADELE_REAL_COORDINATES). Then y = sum floor(t_j) w_j IN O_k has *)
(* |z(e) - e(y)| <= sum_j |e(w_j)| at every embedding e                      *)
(* (COMPLEX_EMBEDDINGS_INTEGER_COMBINATION; INFINITE_ADELE_LATTICE, the      *)
(* covering half of Neukirch, ch. I, (5.2): the image of O_k is a complete   *)
(* lattice in K_R). Given an adele (a_inf, a_f), first a_f - x0 is integral  *)
(* for some x0 IN k (FINITE_ADELE_APPROXIMATION), then a_inf - x0 lies       *)
(* within that distance of some y IN O_k, and y is integral at every finite  *)
(* place, so (a_inf, a_f) - (x0 + y) lies in the compact set of the pairs    *)
(* of a z with |z g| <= R for all g and an integral adele                    *)
(* (ADELE_RING_COMPACT_COVER).                                               *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_MATRIX_SOLVE_UNIQUE = prove
 (`!(s:K->bool) m c.
        FINITE s /\ ~(ring_det complex_ring s m = Cx(&0)) /\
        (!i. i IN s ==> vsum s (\j. m i j * c j) = Cx(&0))
        ==> !j. j IN s ==> c j = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `s:K->bool`; `m:K->K->complex`;
                 `c:K->complex`] RING_DET_DEPENDENT_COLUMNS) THEN
  ASM_SIMP_TAC[FIELD_COMPLEX_RING; FIELD_IMP_INTEGRAL_DOMAIN;
               COMPLEX_RING_CLAUSES; COMPLEX_RING_SUM; IN_UNIV] THEN
  MESON_TAC[]);;

let INFINITE_ADELE_REAL_COORDINATES = prove
 (`!(k:A ring) n w z.
        number_field k /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k) n w /\
        z IN ring_carrier(infinite_adele_ring k)
        ==> ?!t. (!i. ~(i < n) ==> t i = &0) /\
                 !e. e IN complex_embeddings k
                     ==> z e = vsum {i | i < n} (\i. Cx(t i) * e(w i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RING_OF_INTEGERS_FREE_BASIS_FIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM o CONJUNCT1) THEN
  MP_TAC(SPEC_ALL COMPLEX_EMBEDDINGS_HAS_SIZE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP HAS_SIZE_INDEX) THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num->A->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!j. j < n ==> (w:num->A) j IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[free_basis; RING_OF_INTEGERS_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. i < n /\ j < n /\ (e:num->A->complex) i = e j ==> i = j`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_det complex_ring {i | i < n}
       (\i j. (e:num->A->complex) i ((w:num->A) j)) = Cx(&0))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[NUMBER_FIELD_DISCRIMINANT_EMBEDDINGS;
     NUMBER_FIELD_DISCRIMINANT_NONZERO; COMPLEX_POW_ZERO; CX_INJ];
    ALL_TAC] THEN
  UNDISCH_THEN
   `!i j:num. i < n /\ j < n /\ (e:num->A->complex) i = e j ==> i = j`
   (K ALL_TAC) THEN
  FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP (MESON[]
   `(!x:B. (P:B->bool) x ==> Q x /\ R x) ==> !x. P x ==> Q x`)) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MAP_EVERY X_GEN_TAC [`t1:num->real`; `t2:num->real`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`{i:num | i < n}`;
                   `\i j. (e:num->A->complex) i ((w:num->A) j)`;
                   `\j. Cx((t1:num->real) j) - Cx((t2:num->real) j)`]
      COMPLEX_MATRIX_SOLVE_UNIQUE) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; COMPLEX_SUB_LDISTRIB;
      COMPLEX_SUB_0; CX_INJ; VSUM_SUB] THEN
    ANTS_TAC THENL
     [ONCE_REWRITE_TAC[COMPLEX_MUL_SYM] THEN ASM_MESON_TAC[];
      REWRITE_TAC[FUN_EQ_THM] THEN ASM_MESON_TAC[]]] THEN
  MP_TAC(ISPECL [`{i:num | i < n}`;
                 `\i j. (e:num->A->complex) i ((w:num->A) j)`;
                 `\i. (z:(A->complex)->complex) ((e:num->A->complex) i)`]
    COMPLEX_MATRIX_SOLVE) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `t:num->complex`) THEN
  SUBGOAL_THEN
   `!i. ?i'. i < n
             ==> i' < n /\
                 (e:num->A->complex) i' =
                 RESTRICTION (ring_carrier k) (cnj o e i)`
  MP_TAC THENL
   [ASM_SMT_TAC[COMPLEX_EMBEDDINGS_CNJ];
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `p:num->num`)] THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> (z:(A->complex)->complex) ((e:num->A->complex) (p i)) =
            cnj(z (e i))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `(z:(A->complex)->complex) IN
                 ring_carrier(infinite_adele_ring k)` THEN
    ASM_SIMP_TAC[INFINITE_ADELE_RING; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> vsum {j | j < n}
             (\j. (e:num->A->complex) i ((w:num->A) j) *
                  cnj((t:num->complex) j)) =
            (z:(A->complex)->complex) (e i)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(p:num->num) i` o check
     (free_in `t:num->complex` o concl)) THEN
    ASM_SIMP_TAC[RESTRICTION; o_THM] THEN
    DISCH_THEN(MP_TAC o AP_TERM `cnj`) THEN
    ASM_SIMP_TAC[CNJ_VSUM; FINITE_NUMSEG_LT; CNJ_MUL; CNJ_CNJ] THEN
    ASM_SMT_TAC[VSUM_EQ; CNJ_CNJ];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. j < n ==> real((t:num->complex) j)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_CNJ] THEN
    MP_TAC(ISPECL [`{i:num | i < n}`;
                   `\i j. (e:num->A->complex) i ((w:num->A) j)`;
                   `\j. cnj((t:num->complex) j) - t j`]
      COMPLEX_MATRIX_SOLVE_UNIQUE) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; COMPLEX_SUB_LDISTRIB;
      COMPLEX_SUB_0; VSUM_SUB];
    ALL_TAC] THEN
  EXISTS_TAC `\i. if i < (n:num) then Re((t:num->complex) i) else &0` THEN
  ASM_SMT_TAC[VSUM_EQ; REAL; COMPLEX_MUL_SYM]);;

let COMPLEX_EMBEDDINGS_INTEGER_COMBINATION = prove
 (`!(k:A ring) (e:A->complex) n (w:num->A) (c:num->int).
        e IN complex_embeddings k /\ (!i. i < n ==> w i IN ring_carrier k)
        ==> e(ring_sum k {i | i < n}
               (\i. ring_mul k (ring_of_int k (c i)) (w i))) =
            vsum {i | i < n} (\i. Cx(real_of_int(c i)) * e(w i))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(k,complex_ring) (e:A->complex)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(e:A->complex) IN complex_embeddings k` THEN
    SIMP_TAC[complex_embeddings; IN_ELIM_THM];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RING_OF_INT) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[ring_homomorphism; COMPLEX_RING_CLAUSES] o
    check (fun th -> concl th =
     `ring_homomorphism(k,complex_ring) (e:A->complex)`)) THEN
  MP_TAC(ISPECL
   [`\i. ring_mul k (ring_of_int k ((c:num->int) i)) ((w:num->A) i)`;
    `{i:num | i < n}`]
   (MATCH_MP RING_HOMOMORPHISM_SUM (ASSUME
     `ring_homomorphism(k,complex_ring) (e:A->complex)`))) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL; RING_OF_INT] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[COMPLEX_RING_SUM; FINITE_NUMSEG_LT; o_DEF] THEN
  ASM_SMT_TAC[VSUM_EQ; RING_OF_INT; COMPLEX_RING_OF_INT]);;

let RING_OF_INTEGERS_FREE_BASIS_SUM = prove
 (`!(k:A ring) n (w:num->A).
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k) n w
        ==> !c. ring_sum (ring_of_integers k) {i | i < n}
                  (\i. ring_mul k (ring_of_int k (c i)) (w i)) =
                ring_sum k {i | i < n}
                  (\i. ring_mul k (ring_of_int k (c i)) (w i))`,
  ASM_SMT_TAC[RING_SUM_RING_OF_INTEGERS; RING_OF_INTEGERS;
    RING_MUL; RING_OF_INT_IN_RING_OF_INTEGERS; FREE_BASIS_IN_CARRIER]);;

let INFINITE_ADELE_BOX_INTEGER_TRANSLATE_SUMOK_LEMMA = prove
 (`!(k:A ring) n (w:num->A) (c:num->int).
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k) n w
        ==> ring_sum k {i | i < n}
              (\i. ring_mul k (ring_of_int k (c i)) (w i)) IN
            ring_carrier(ring_of_integers k)`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(fun th ->
    REWRITE_TAC[GSYM(MATCH_MP RING_OF_INTEGERS_FREE_BASIS_SUM th); RING_SUM]));;

let INFINITE_ADELE_LATTICE = prove
 (`!k:A ring.
        number_field k
        ==> ?R. !z. z IN ring_carrier(infinite_adele_ring k)
                    ==> ?y. y IN ring_carrier(ring_of_integers k) /\
                            !g. g IN complex_embeddings k
                                ==> norm(z g - g y) <= R`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `w:num->A` o MATCH_MP RING_OF_INTEGERS_FREE) THEN
  ABBREV_TAC
   `n = extension_degree (subfield_generated k {},k:A ring) I` THEN
  SUBGOAL_THEN `!j. j < n ==> (w:num->A) j IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[free_basis; RING_OF_INTEGERS_SUBSET];
    ALL_TAC] THEN
  EXISTS_TAC
   `sum (complex_embeddings (k:A ring))
        (\g. sum {j | j < n} (\j. norm(g((w:num->A) j))))` THEN
  X_GEN_TAC `z:(A->complex)->complex` THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL INFINITE_ADELE_REAL_COORDINATES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:num->real` STRIP_ASSUME_TAC o EXISTENCE) THEN
  EXISTS_TAC
   `ring_sum k {j | j < n}
     (\j. ring_mul k (ring_of_int k (int_of_real(floor((t:num->real) j))))
                     ((w:num->A) j))` THEN
  ASM_SIMP_TAC[INFINITE_ADELE_BOX_INTEGER_TRANSLATE_SUMOK_LEMMA] THEN
  X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_INTEGER_COMBINATION; REAL_OF_INT_OF_REAL;
    FLOOR; GSYM VSUM_SUB; FINITE_NUMSEG_LT] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum {j | j < n} (\j. norm((g:A->complex) ((w:num->A) j)))` THEN
  CONJ_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) VSUM_NORM o lhand o snd) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] REAL_LE_TRANS) THEN
    MATCH_MP_TAC SUM_LE THEN REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM COMPLEX_SUB_RDISTRIB; GSYM CX_SUB; COMPLEX_NORM_MUL;
                COMPLEX_NORM_CX] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    ASM_SMT_TAC[REAL_LE_RMUL; NORM_POS_LE; FLOOR];
    MP_TAC(ISPECL
     [`{g:A->complex}`; `complex_embeddings (k:A ring)`;
      `\g:A->complex. sum {j | j < n} (\j. norm(g((w:num->A) j)))`]
     SUM_SUBSET_SIMPLE) THEN
    ASM_SIMP_TAC[SUM_SING; FINITE_COMPLEX_EMBEDDINGS; SING_SUBSET;
                 SUM_POS_LE; NORM_POS_LE]]);;

let ADELE_RING_COMPACT_COVER = prove
 (`!k:A ring.
        number_field k
        ==> ?c. compact_in (adele_topology k) c /\
                !a. a IN ring_carrier(adele_ring k)
                    ==> ?x. x IN ring_carrier k /\
                            ring_sub (adele_ring k) a (adele_map k x) IN c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL INFINITE_ADELE_LATTICE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `R:real`) THEN
  EXISTS_TAC
   `{z | z IN ring_carrier(infinite_adele_ring k) /\
         !g. g IN complex_embeddings k
             ==> norm((z:(A->complex)->complex) g) <= R} CROSS
    integral_finite_adeles(ring_of_integers k)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[adele_topology; COMPACT_IN_CROSS; COMPACT_IN_INFINITE_ADELE_BOX;
     COMPACT_IN_INTEGRAL_FINITE_ADELES; RING_OF_INTEGERS;
     RING_OF_INTEGERS_FINITE_QUOTIENT; PRIME_IMP_RING_IDEAL];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM; adele_ring; PROD_RING; IN_CROSS] THEN
  MAP_EVERY X_GEN_TAC
   [`a1:(A->complex)->complex`; `a2:finite_adele`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`;
                 `a2:finite_adele`] FINITE_ADELE_APPROXIMATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL RING_HOMOMORPHISM_INFINITE_ADELE_MAP) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`]
    RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `ring_sub (infinite_adele_ring k) a1 (infinite_adele_map k (x0:A))`) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_SUB; RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(y:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET]; ALL_TAC] THEN
  EXISTS_TAC `ring_add k x0 y:A` THEN ASM_SIMP_TAC[RING_ADD; ring_sub;
    adele_map; PROD_RING] THEN
  REWRITE_TAC[GSYM ring_sub] THEN
  REWRITE_TAC[IN_CROSS] THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RING_SUB; RING_HOMOMORPHISM_IN_CARRIER; RING_ADD];
      ALL_TAC] THEN
    X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:A->complex`) THEN
    ASM_REWRITE_TAC[INFINITE_ADELE_RING_SUB; infinite_adele_map;
      RESTRICTION] THEN
    UNDISCH_TAC `(g:A->complex) IN complex_embeddings k` THEN
    REWRITE_TAC[complex_embeddings; IN_ELIM_THM; ring_homomorphism;
                COMPLEX_RING_CLAUSES] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `x:real = y ==> x <= r ==> y <= r`) THEN
    AP_TERM_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MP_TAC(ISPEC `ring_of_integers(k:A ring)` INTEGRAL_FINITE_ADELES_SUBRING) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_sub (finite_adele_ring (ring_of_integers k)) a2
     (finite_adele_map (ring_of_integers k,k) I (ring_add k x0 y)) =
    ring_sub (finite_adele_ring (ring_of_integers k))
     (ring_sub (finite_adele_ring (ring_of_integers k)) a2
       (finite_adele_map (ring_of_integers k,k) I x0))
     (finite_adele_map (ring_of_integers k,k) I (y:A))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `finite_adele_map (ring_of_integers k,k) I (ring_add k x0 y) =
      ring_add (finite_adele_ring (ring_of_integers k))
       (finite_adele_map (ring_of_integers k,k) I x0)
       (finite_adele_map (ring_of_integers k,k) I (y:A))`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_ADD];
        ALL_TAC] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_sub (R:C ring) a (ring_add R x y) =
      ring_sub R (ring_sub R a x) y`) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ASM_SIMP_TAC[IN_SUBRING_SUB; FINITE_ADELE_MAP_INTEGRAL; IMAGE_I]]);;

(* ------------------------------------------------------------------------- *)
(* The units of the infinite adeles are the families z with every z g        *)
(* nonzero: the pointwise inverse of such a family is again an infinite      *)
(* adele (COMPLEX_EMBEDDINGS_CNJ, CNJ_INV).                                  *)
(* ------------------------------------------------------------------------- *)

let RING_UNIT_INFINITE_ADELE_RING = prove
 (`!(k:A ring) z.
        ring_unit (infinite_adele_ring k) z <=>
        z IN ring_carrier(infinite_adele_ring k) /\
        !g. g IN complex_embeddings k ==> ~(z g = Cx(&0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_unit] THEN
  ASM_CASES_TAC
   `(z:(A->complex)->complex) IN ring_carrier(infinite_adele_ring k)` THEN
  ASM_REWRITE_TAC[] THEN EQ_TAC THENL
   [REWRITE_TAC[INFINITE_ADELE_RING] THEN
    ASM_SMT_TAC[RESTRICTION; COMPLEX_MUL_LZERO; CX_INJ];
    DISCH_TAC THEN
    EXISTS_TAC `RESTRICTION (complex_embeddings k)
                  (\g. inv((z:(A->complex)->complex) g))` THEN
    UNDISCH_TAC
     `(z:(A->complex)->complex) IN ring_carrier(infinite_adele_ring k)` THEN
    ASM_SIMP_TAC[INFINITE_ADELE_RING; IN_ELIM_THM;
      RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV; RESTRICTION_EXTENSION;
      RESTRICTION; COMPLEX_EMBEDDINGS_CNJ; CNJ_INV; COMPLEX_MUL_RINV]]);;
