(* ========================================================================= *)
(* Local fields: units of local rings. For the class field theory, the       *)
(* principal units of local rings and DVRs.                                  *)
(*                                                                           *)
(* Section 1 has generic lemmas: a quotient group has k elements when it has *)
(* a transversal of size k (HAS_SIZE_QUOTIENT_GROUP_TRANSVERSAL), the index  *)
(* of n-th powers in an abelian group (ABELIAN_GROUP_POWERS_INDEX,           *)
(* ABELIAN_GROUP_POWERS_INDEX_VALUATION), and for p odd, p divides the Gauss *)
(* sum 1 + ... + (p - 1) (NSUM_NUMSEG_GAUSS_ODD).                            *)
(*                                                                           *)
(* Section 2 has the principal units U^(k) = principal_units r m k, the      *)
(* units u with u - 1 in m^k, and their indices: for a DVR with q = |r/m|    *)
(* finite, [U^(k):U^(k+n)] = q^n for k >= 1 and [U:U^(k)] = (q -             *)
(* 1) q^(k - 1). Section 3 has n-th powers in U^(k) for (n) = m^e and k > e: *)
(* n-th roots of unity are trivial, and in a complete DVR every element of   *)
(* U^(k+e) is an n-th power of one of U^(k). Iterated, with r/m of           *)
(* characteristic l prime, (l) = m^e and a = index l n, every u with u - 1   *)
(* in m^(1+(a+1)e) is an n-th power for any n > 0. It also has the indices   *)
(* of n-th powers in the units of a complete DVR and of its fraction field   *)
(* (DVR_UNITS_MOD_POWERS).                                                   *)
(* ========================================================================= *)
(* Pruned for this repository: 33 of the 46 theorems of this file are kept.  *)

needs "Library/ring_groups.ml";;
needs "FLT/localfield.ml";;
needs "ANT/ideal_arith.ml";;
needs "ANT/ideal_norm.ml";;

(* ------------------------------------------------------------------------- *)
(* Generic lemmas. A quotient group by a normal subgroup n has k elements    *)
(* when some f maps a k-element index set s into G with every x in G         *)
(* congruent mod n to exactly one f(i). The index of n-th powers: for an     *)
(* abelian group A with subgroups W <= V such that V^n = W, V has no         *)
(* n-torsion and A/W is finite, [A : A^n] = |A[n]| [V : W]                   *)
(* (ABELIAN_GROUP_POWERS_INDEX), since [A : A^n] is the order of the         *)
(* cokernel of the n-th power map on A/W                                     *)
(* (ABELIAN_GROUP_POWERS_INDEX_KERNEL), the cokernel and the kernel of an    *)
(* endomorphism of a finite abelian group have the same order                *)
(* (FINITE_ABELIAN_GROUP_ENDOMORPHISM_COKERNEL), and that kernel is the      *)
(* product of the images of A[n] and V (ABELIAN_GROUP_POWERS_KERNEL_CARD). A *)
(* quotient by a larger normal subgroup is finite if the quotient by the     *)
(* smaller one is (FINITE_QUOTIENT_GROUP_MONO). If v : A -> Z is additive    *)
(* with v(p) = 1 and its kernel is the image of G under an injective         *)
(* homomorphism, then [A : A^n] = n [G : G^n]                                *)
(* (ABELIAN_GROUP_POWERS_INDEX_VALUATION, with a transversal as above).      *)
(* For p odd, p divides the Gauss sum 1 + ... + (p - 1)                      *)
(* (NSUM_NUMSEG_GAUSS_ODD).                                                  *)
(* ------------------------------------------------------------------------- *)

let HAS_SIZE_QUOTIENT_GROUP_TRANSVERSAL = prove
 (`!G n (f:K->A) s k.
        n normal_subgroup_of G /\ s HAS_SIZE k /\
        (!i. i IN s ==> f i IN group_carrier G) /\
        (!x. x IN group_carrier G ==> ?i. i IN s /\ group_div G x (f i) IN n) /\
        (!i j. i IN s /\ j IN s /\ group_div G (f i) (f j) IN n ==> i = j)
        ==> group_carrier(quotient_group G n) HAS_SIZE k`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "rep") (LABEL_TAC "inj"))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP] THEN
  SUBGOAL_THEN
   `{right_coset G n x |x| x IN group_carrier G} =
    IMAGE (\i. right_coset G n ((f:K->A) i)) s`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[IN_IMAGE; RIGHT_COSET_EQ];
    MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN ASM_SMT_TAC[RIGHT_COSET_EQ]]);;

let FINITE_ABELIAN_GROUP_ENDOMORPHISM_COKERNEL =
  prove
   (`!Q (f:A->A).
        FINITE(group_carrier Q) /\ abelian_group Q /\
        group_homomorphism(Q,Q) f
        ==> CARD(group_carrier(quotient_group Q (group_image (Q,Q) f))) =
            CARD(group_kernel (Q,Q) f)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `FINITE(group_image (Q,Q) (f:A->A))` ASSUME_TAC THENL
     [ASM_MESON_TAC[FINITE_SUBSET; SUBGROUP_OF_IMP_SUBSET;
        SUBGROUP_GROUP_IMAGE]; ALL_TAC] THEN
    MP_TAC(ISPECL [`Q:A group`; `Q:A group`; `f:A->A`]
      FIRST_GROUP_ISOMORPHISM_THEOREM) THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP;
      ABELIAN_GROUP_NORMAL_SUBGROUP; SUBGROUP_GROUP_IMAGE] THEN
    DISCH_THEN(MP_TAC o MATCH_MP ISOMORPHIC_GROUP_CARD_EQ) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; QUOTIENT_GROUP;
      ABELIAN_GROUP_NORMAL_SUBGROUP; SUBGROUP_GROUP_IMAGE;
        SUBGROUP_GROUP_KERNEL] THEN DISCH_TAC THEN
    MATCH_MP_TAC(NUM_RING
     `!a b d e:num. a * b = e /\ b * d = e /\ ~(e = 0) ==> a = d`) THEN
    ASM_SMT_TAC[CARD_EQ_0; GROUP_CARRIER_NONEMPTY; CARD_EQ_CARD_IMP;
      LAGRANGE_THEOREM_RIGHT; SUBGROUP_GROUP_IMAGE; SUBGROUP_GROUP_KERNEL]);;

let ABELIAN_GROUP_POWERS_INDEX_KERNEL = prove
 (`!A V W n.
        abelian_group A /\ W subgroup_of A /\ V subgroup_of A /\
        {group_pow A v n | v | v IN V} = W /\
        FINITE(group_carrier(quotient_group A W))
        ==> CARD(group_carrier(quotient_group A
                  {group_pow A x n | x | x IN group_carrier A})) =
            CARD(group_kernel (quotient_group A W,quotient_group A W)
                   (\y:A->bool. group_pow (quotient_group A W) y n))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `P = {group_pow A x n | x | x IN group_carrier (A:A group)}` THEN
  ABBREV_TAC `Q = quotient_group (A:A group) W` THEN
  SUBGOAL_THEN `(P:A->bool) subgroup_of A` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[SIMPLE_IMAGE] THEN
    ASM_SMT_TAC[SUBGROUP_OF_HOMOMORPHIC_IMAGE;
      ABELIAN_GROUP_HOMOMORPHISM_POWERING; CARRIER_SUBGROUP_OF];
    ALL_TAC] THEN
  SUBGOAL_THEN `(W:A->bool) SUBSET P` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["P"; "W"] THEN
    SUBGOAL_THEN `(V:A->bool) SUBSET group_carrier A` MP_TAC THENL
     [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET]; SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(W:A->bool) normal_subgroup_of A` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (right_coset A W) (P:A->bool) =
    group_image (Q,Q) (\y:A->bool. group_pow Q y n)`
  ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN EXPAND_TAC "Q" THEN SIMP_TAC[group_image;
      CONJUNCT1 QUOTIENT_GROUP; ASSUME `(W:A->bool) normal_subgroup_of A`;
      SIMPLE_IMAGE; GSYM IMAGE_o; o_DEF] THEN
    MATCH_MP_TAC(SET_RULE
     `!s (f:A->B) g.
      (!x. x IN s ==> f x = g x) ==> IMAGE f s = IMAGE g s`) THEN
    SIMP_TAC[QUOTIENT_GROUP_POW;
             ASSUME `(W:A->bool) normal_subgroup_of A`];
    ALL_TAC] THEN
  ASM_SMT_TAC[THIRD_GROUP_ISOMORPHISM_THEOREM; ABELIAN_GROUP_NORMAL_SUBGROUP;
    ISOMORPHIC_GROUP_CARD_EQ; CARD_EQ_SYM;
    FINITE_ABELIAN_GROUP_ENDOMORPHISM_COKERNEL;
    ABELIAN_GROUP_HOMOMORPHISM_POWERING; CARD_EQ_CARD_IMP;
    FINITE_QUOTIENT_GROUP; SUBGROUP_GROUP_IMAGE; ABELIAN_QUOTIENT_GROUP]);;

let ABELIAN_GROUP_POWERS_KERNEL_CARD = prove
 (`!A V W n.
        abelian_group A /\ W subgroup_of A /\ V subgroup_of A /\
        (W:A->bool) SUBSET V /\
        {group_pow A v n | v | v IN V} = W /\
        (!x. x IN V /\ group_pow A x n = group_id A ==> x = group_id A) /\
        FINITE(group_carrier(quotient_group A W))
        ==> CARD(group_kernel (quotient_group A W,quotient_group A W)
                   (\y:A->bool. group_pow (quotient_group A W) y n)) =
            CARD {x | x IN group_carrier A /\ group_pow A x n = group_id A} *
            CARD(group_carrier(quotient_group (subgroup_generated A V) W))`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC
   `!x:A. x IN V /\ group_pow A x n = group_id A ==> x = group_id A` THEN
  SUBGOAL_THEN `(W:A->bool) normal_subgroup_of A` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `{x | x IN group_carrier A /\ group_pow A x n = group_id A}
                subgroup_of (A:A group)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`A:A group`; `A:A group`; `\x:A. group_pow A x n`]
      SUBGROUP_GROUP_KERNEL) THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_HOMOMORPHISM_POWERING; group_kernel];
    ALL_TAC] THEN
  ABBREV_TAC `tors = {x | x IN group_carrier A /\
                        group_pow A x n = group_id (A:A group)}` THEN
  SUBGOAL_THEN
   `group_kernel (quotient_group A W,quotient_group A W)
      (\y:A->bool. group_pow (quotient_group A W) y n) =
    group_setmul (quotient_group A W) (IMAGE (right_coset A W) tors)
                 (IMAGE (right_coset A W) (V:A->bool))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `!x y:A. x IN group_carrier A /\ y IN group_carrier A
              ==> group_mul (quotient_group A W) (right_coset A W x)
                    (right_coset A W y) = right_coset A W (group_mul A x y)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[GROUP_HOMOMORPHISM_RIGHT_COSET; group_homomorphism];
       ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:A. x IN group_carrier A
            ==> (group_pow (quotient_group A W) (right_coset A W x) n = W <=>
                 group_pow A x n IN W)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[QUOTIENT_GROUP_POW; RIGHT_COSET_EQ_SUBGROUP; GROUP_POW];
      ALL_TAC] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[group_kernel; group_setmul; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[CONJUNCT1 QUOTIENT_GROUP;
                 CONJUNCT1(CONJUNCT2 QUOTIENT_GROUP)] THEN
    X_GEN_TAC `y:A->bool` THEN REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
    EQ_TAC THENL
     [DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC)
        MP_TAC) THEN
      ASM_SIMP_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN `?v:A. v IN V /\ group_pow A v n = group_pow A x n`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `group_pow A (x:A) n IN W` THEN
        FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
          [SYM th]) THEN
        REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `(v:A) IN group_carrier A` ASSUME_TAC THENL
       [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
      SUBGOAL_THEN `group_mul A (group_div A x v) v = (x:A)` ASSUME_TAC THENL
       [ASM_SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC; GROUP_INV;
                     GROUP_MUL_LINV; GROUP_MUL_RID]; ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC
       [`right_coset A W (group_div A x v:A)`; `right_coset A W (v:A)`] THEN
      ASM_SIMP_TAC[GROUP_DIV] THEN CONJ_TAC THENL
       [EXISTS_TAC `group_div A x v:A` THEN EXPAND_TAC "tors" THEN
        ASM_SIMP_TAC[IN_ELIM_THM; GROUP_DIV; group_div;
                     ABELIAN_GROUP_MUL_POW; GROUP_INV; GSYM GROUP_INV_POW;
                     GROUP_MUL_RINV; GROUP_POW];
        EXISTS_TAC `v:A` THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`a:A->bool`; `b:A->bool`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
        (CONJUNCTS_THEN2 (X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC)
                         (X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC))
        SUBST1_TAC) THEN
      SUBGOAL_THEN `(z:A) IN group_carrier A /\ (v:A) IN group_carrier A /\
                    group_pow A z n = group_id A`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `(z:A) IN tors` THEN EXPAND_TAC "tors" THEN
        ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_MUL] THEN CONJ_TAC THENL
       [EXISTS_TAC `group_mul A z v:A` THEN ASM_SIMP_TAC[GROUP_MUL];
        ALL_TAC] THEN
      ASM_SIMP_TAC[ABELIAN_GROUP_MUL_POW; GROUP_MUL_LID; GROUP_POW] THEN
      EXPAND_TAC "W" THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:A. z IN tors <=> z IN group_carrier A /\ group_pow A z n = group_id A`
  ASSUME_TAC THENL
   [EXPAND_TAC "tors" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `(tors:A->bool) SUBSET group_carrier A /\
                (V:A->bool) SUBSET group_carrier A /\
                (W:A->bool) SUBSET group_carrier A`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  DISCH_THEN(fun tf -> SUBGOAL_THEN
   `!z v:A. z IN tors /\ v IN V /\ right_coset A W z = right_coset A W v
            ==> z = group_id A`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `group_div A z v IN (W:A->bool)` ASSUME_TAC THENL
     [ASM_SMT_TAC[RIGHT_COSET_EQ]; ALL_TAC] THEN
    SUBGOAL_THEN `(z:A) IN V` ASSUME_TAC THENL
     [ASM_SMT_TAC[group_div; GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
       GROUP_MUL_RID; IN_SUBGROUP_MUL];
      ASM_SMT_TAC[tf]];
    ALL_TAC]) THEN
  SUBGOAL_THEN
   `group_homomorphism(A,quotient_group A W) (right_coset A (W:A->bool))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RIGHT_COSET]; ALL_TAC] THEN
  SUBGOAL_THEN `group_carrier(quotient_group A W) =
                IMAGE (right_coset A W) (group_carrier (A:A group))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CONJUNCT1 QUOTIENT_GROUP; SIMPLE_IMAGE; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x y:A. x IN tors /\ y IN tors /\
                        right_coset A W x = right_coset A W y ==> x = y`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(x:A) IN group_carrier A /\ (y:A) IN group_carrier A /\
                  group_div A x y IN tors`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_SUBGROUP_DIV]; ALL_TAC] THEN
    ASM_SMT_TAC[RIGHT_COSET_EQ; GROUP_DIV_EQ_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(IMAGE (right_coset A W) (tors:A->bool)) /\
                FINITE(IMAGE (right_coset A W) (V:A->bool))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET; IMAGE_SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[CARD_GROUP_SETMUL; SUBGROUP_OF_HOMOMORPHIC_IMAGE] THEN
  SUBGOAL_THEN `IMAGE (right_coset A W) tors INTER IMAGE (right_coset A W) V =
                {W:A->bool}` SUBST1_TAC THENL
   [ASM_SMT_TAC[IN_IMAGE; RIGHT_COSET_ID;
      IN_SUBGROUP_ID];
    ALL_TAC] THEN
  REWRITE_TAC[CARD_SING; DIV_1] THEN BINOP_TAC THENL
   [ASM_SMT_TAC[CARD_IMAGE_INJ; FINITE_IMAGE_INJ_EQ];
    AP_TERM_TAC] THEN
  ASM_SIMP_TAC[CONJUNCT1 QUOTIENT_GROUP; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
    SIMPLE_IMAGE; ETA_AX; ABELIAN_GROUP_NORMAL_SUBGROUP;
      ABELIAN_SUBGROUP_GENERATED; SUBGROUP_OF_SUBGROUP_GENERATED] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; RIGHT_COSET_SUBGROUP_GENERATED]);;

let ABELIAN_GROUP_POWERS_INDEX = prove
 (`!A V W n.
        abelian_group A /\ W subgroup_of A /\ V subgroup_of A /\
        (W:A->bool) SUBSET V /\
        {group_pow A v n | v | v IN V} = W /\
        (!x. x IN V /\ group_pow A x n = group_id A ==> x = group_id A) /\
        FINITE(group_carrier(quotient_group A W))
        ==> CARD(group_carrier(quotient_group A
                  {group_pow A x n | x | x IN group_carrier A})) =
            CARD {x | x IN group_carrier A /\ group_pow A x n = group_id A} *
            CARD(group_carrier(quotient_group (subgroup_generated A V) W))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABELIAN_GROUP_POWERS_INDEX_KERNEL) THEN
  MP_TAC(SPEC_ALL ABELIAN_GROUP_POWERS_KERNEL_CARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_THEN ACCEPT_TAC);;

let FINITE_QUOTIENT_GROUP_MONO = prove
 (`!G h k:A->bool.
        h normal_subgroup_of G /\ k normal_subgroup_of G /\ h SUBSET k /\
        FINITE(group_carrier(quotient_group G h))
        ==> FINITE(group_carrier(quotient_group G k))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(h:A->bool) subgroup_of G /\ (k:A->bool) subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(quotient_group G k) =
    IMAGE (group_setmul G k) (group_carrier(quotient_group G (h:A->bool)))`
  SUBST1_TAC THENL [ALL_TAC; ASM_SIMP_TAC[FINITE_IMAGE]] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP; SIMPLE_IMAGE; GSYM IMAGE_o] THEN
  MATCH_MP_TAC(SET_RULE
   `!s (f:A->B) g. (!x. x IN s ==> f x = g x) ==> IMAGE f s = IMAGE g s`) THEN
  ASM_SMT_TAC[o_THM; right_coset; GROUP_SETMUL_ASSOC; SUBGROUP_OF_IMP_SUBSET;
    SING_SUBSET; GROUP_SETMUL_RSUBSET; SUBGROUP_OF_IMP_NONEMPTY]);;

let ABELIAN_GROUP_POWERS_INDEX_VALUATION_ACLEMMA = prove
 (`!A w a y b:A.
      abelian_group A /\ w IN group_carrier A /\ a IN group_carrier A /\
      y IN group_carrier A /\ b IN group_carrier A
      ==> group_div A (group_mul A w (group_mul A a y))
                      (group_mul A a (group_mul A b w)) =
          group_div A y b`,
  ASM_SMT_TAC[ABELIAN_GROUP_DIV_EQ_DIV; GROUP_MUL; ABELIAN_GROUP_MUL_AC]);;

let ABELIAN_GROUP_POWERS_INDEX_VALUATION =
  prove
   (`!G A (h:B->A) (v:A->int) p n.
        abelian_group G /\ abelian_group A /\ group_homomorphism(G,A) h /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G /\ h x = h y
               ==> x = y) /\
        (!x y. x IN group_carrier A /\ y IN group_carrier A
               ==> v(group_mul A x y) = v x + v y) /\
        IMAGE h (group_carrier G) = {x | x IN group_carrier A /\ v x = &0} /\
        p IN group_carrier A /\ v p = &1 /\ ~(n = 0) /\
        FINITE(group_carrier(quotient_group G
                 {group_pow G x n | x | x IN group_carrier G}))
        ==> group_carrier(quotient_group A
                 {group_pow A x n | x | x IN group_carrier A}) HAS_SIZE
            n * CARD(group_carrier(quotient_group G
                       {group_pow G x n | x | x IN group_carrier G}))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "inj")
     (CONJUNCTS_THEN2 (LABEL_TAC "vmul") (CONJUNCTS_THEN2 (LABEL_TAC "ker")
      STRIP_ASSUME_TAC)))))) THEN
    SUBGOAL_THEN
     `{group_pow G x n | x | x IN group_carrier G}
      normal_subgroup_of (G:B group) /\
      {group_pow A x n | x | x IN group_carrier A}
      normal_subgroup_of (A:A group)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; SIMPLE_IMAGE] THEN
      ASM_SMT_TAC[SUBGROUP_OF_HOMOMORPHIC_IMAGE;
        ABELIAN_GROUP_HOMOMORPHISM_POWERING; CARRIER_SUBGROUP_OF];
      ALL_TAC] THEN
    ABBREV_TAC `H = {group_pow G x n | x | x IN group_carrier (G:B group)}` THEN
    ABBREV_TAC `N = {group_pow A x n | x | x IN group_carrier (A:A group)}` THEN
    SUBGOAL_THEN `(H:B->bool) subgroup_of G /\ (N:A->bool) subgroup_of A`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP]; ALL_TAC] THEN
    (* the valuation on identities, inverses, quotients and powers *)
    SUBGOAL_THEN `(v:A->int) (group_id A) = &0` ASSUME_TAC THENL
     [ASM_SMT_TAC[GROUP_ID; GROUP_MUL_LID];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:A. x IN group_carrier A ==> (v:A->int)(group_inv A x) = --(v x)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[GROUP_MUL_RINV; GROUP_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x y:A. x IN group_carrier A /\ y IN group_carrier A
              ==> (v:A->int)(group_div A x y) = v x - v y`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[group_div; GROUP_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:A k. x IN group_carrier A ==> (v:A->int)(group_pow A x k) = &k * v x`
    ASSUME_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
      INDUCT_TAC THEN
      ASM_SIMP_TAC[group_pow; GROUP_POW; GSYM INT_OF_NUM_SUC] THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:A d. x IN group_carrier A ==> (v:A->int)(group_zpow A x d) = d * v x`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[INT_IMAGE; GROUP_ZPOW_POW; GROUP_POW];
      ALL_TAC] THEN
    (* the kernel of v is the image of G *)
    SUBGOAL_THEN
     `!g. g IN group_carrier G
          ==> (h:B->A) g IN group_carrier A /\ (v:A->int)(h g) = &0`
    ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN `(h:B->A) g IN IMAGE h (group_carrier G)` MP_TAC THENL
       [MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[IN_ELIM_THM]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!y. y IN group_carrier A /\ (v:A->int) y = &0
          ==> ?g. g IN group_carrier G /\ (h:B->A) g = y`
    (LABEL_TAC "pre") THENL
     [GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `(y:A) IN IMAGE (h:B->A) (group_carrier G)` MP_TAC THENL
       [ASM_REWRITE_TAC[IN_ELIM_THM]; REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]];
      ALL_TAC] THEN
    (* a representative of each coset of H *)
    SUBGOAL_THEN
     `!C. C IN group_carrier(quotient_group G H)
          ==> (@x:B. x IN C) IN group_carrier G /\
              right_coset G H (@x:B. x IN C) = C`
    (LABEL_TAC "rep") THENL
     [ASM_SIMP_TAC[QUOTIENT_GROUP] THEN
      ASM_SMT_TAC[IN_RIGHT_COSET_SELF; RIGHT_COSET; SUBGROUP_OF_IMP_SUBSET;
        RIGHT_COSET_EQ; IN_RIGHT_COSET; group_div];
      ALL_TAC] THEN
    MATCH_MP_TAC(INST_TYPE [`:num#(B->bool)`,`:K`]
      HAS_SIZE_QUOTIENT_GROUP_TRANSVERSAL) THEN
    MAP_EVERY EXISTS_TAC
     [`\z:num#(B->bool). group_mul A (group_pow A p (FST z))
                           ((h:B->A) (@x. x IN SND z))`;
      `{i:num | i < n} CROSS group_carrier(quotient_group G (H:B->bool))`] THEN
    ASM_REWRITE_TAC[FORALL_PAIR_THM; EXISTS_PAIR_THM; IN_CROSS; IN_ELIM_THM;
                    PAIR_EQ] THEN
    REPEAT CONJ_TAC THENL
     [(* the index set has n * |G/H| elements *)
      ASM_SIMP_TAC[HAS_SIZE_CROSS; HAS_SIZE_NUMSEG_LT; HAS_SIZE];
      (* the representatives are in A *)
      ASM_SMT_TAC[GROUP_MUL; GROUP_POW];
      (* every element is a representative times an n-th power *)
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`(v:A->int) x`; `&n:int`] INT_DIVISION) THEN
      ASM_REWRITE_TAC[INT_OF_NUM_EQ; INT_ABS_NUM] THEN
      ABBREV_TAC `q = (v:A->int) x div &n` THEN
      ABBREV_TAC `t = (v:A->int) x rem &n` THEN STRIP_TAC THEN
      SUBGOAL_THEN `?i. t:int = &i` (X_CHOOSE_THEN `i:num` SUBST_ALL_TAC) THENL
       [ASM_REWRITE_TAC[INT_OF_NUM_EXISTS]; ALL_TAC] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[INT_OF_NUM_LT]) THEN
      SUBGOAL_THEN
       `group_zpow A p q IN group_carrier (A:A group) /\
        (v:A->int) (group_zpow A p q) = q`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[GROUP_ZPOW; INT_MUL_RID]; ALL_TAC] THEN
      ABBREV_TAC `y0 = group_zpow A p q:A` THEN
      SUBGOAL_THEN
       `group_pow A p i IN group_carrier (A:A group) /\
        group_pow A y0 n IN group_carrier A /\
        group_mul A (group_pow A p i) (group_pow A y0 n) IN group_carrier A`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_POW]; ALL_TAC] THEN
      SUBGOAL_THEN
       `group_div A x (group_mul A (group_pow A p i) (group_pow A y0 n))
        IN group_carrier (A:A group) /\
        (v:A->int)
         (group_div A x (group_mul A (group_pow A p i) (group_pow A y0 n))) =
        &0`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[GROUP_DIV] THEN INT_ARITH_TAC;
        ALL_TAC] THEN
      USE_THEN "pre" (MP_TAC o SPEC
       `group_div A x
         (group_mul A (group_pow A p i) (group_pow A y0 n)):A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `g:B` STRIP_ASSUME_TAC) THEN
      MAP_EVERY EXISTS_TAC [`i:num`; `right_coset G H (g:B)`] THEN
      SUBGOAL_THEN `right_coset G H (g:B) IN group_carrier(quotient_group G H)`
      ASSUME_TAC THENL
       [ASM_SIMP_TAC[QUOTIENT_GROUP; IN_ELIM_THM] THEN ASM_SMT_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "rep" (MP_TAC o SPEC `right_coset G H (g:B)`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ABBREV_TAC `c = @x:B. x IN right_coset G H g` THEN STRIP_TAC THEN
      SUBGOAL_THEN `?b:B. b IN group_carrier G /\
                          group_div G c g = group_pow G b n`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `right_coset G H (c:B) = right_coset G H g` THEN
        ASM_SIMP_TAC[RIGHT_COSET_EQ] THEN EXPAND_TAC "H" THEN
        REWRITE_TAC[IN_ELIM_THM];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(h:B->A) c = group_mul A (group_pow A (h b) n) (h g)`
      ASSUME_TAC THENL
       [ASM_SMT_TAC[group_div; GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
         GROUP_MUL_RID; GROUP_HOMOMORPHISM_MUL; GROUP_HOMOMORPHISM_POW;
         GROUP_DIV];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `x = group_mul A
             (group_div A x
               (group_mul A (group_pow A p i) (group_pow A y0 n)))
             (group_mul A (group_pow A p i) (group_pow A y0 n)):A`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC; GROUP_INV;
                     GROUP_MUL_LINV; GROUP_MUL_RID];
        ALL_TAC] THEN
      ASM_SIMP_TAC[ABELIAN_GROUP_POWERS_INDEX_VALUATION_ACLEMMA; GROUP_POW] THEN
      MATCH_MP_TAC IN_SUBGROUP_DIV THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "N" THEN ASM_SMT_TAC[];
      (* the representatives are distinct modulo n-th powers *)
      MAP_EVERY X_GEN_TAC [`i:num`; `C:B->bool`; `j:num`; `D:B->bool`] THEN
      STRIP_TAC THEN
      USE_THEN "rep" (MP_TAC o SPEC `C:B->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "rep" (MP_TAC o SPEC `D:B->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ABBREV_TAC `c = @x:B. x IN C` THEN ABBREV_TAC `d = @x:B. x IN D` THEN
      DISCH_THEN(STRIP_ASSUME_TAC) THEN DISCH_THEN(STRIP_ASSUME_TAC) THEN
      UNDISCH_TAC
       `group_div A (group_mul A (group_pow A p i) ((h:B->A) c))
                    (group_mul A (group_pow A p j) (h d)) IN N` THEN
      EXPAND_TAC "N" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `i:num = j` SUBST_ALL_TAC THENL
       [REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN MATCH_MP_TAC INT_CONG_IMP_EQ THEN
        EXISTS_TAC `&n:int` THEN ASM_SMT_TAC[int_congruent; GROUP_MUL;
          GROUP_POW];
        ALL_TAC] THEN
      SUBGOAL_THEN `(v:A->int) y = &0` ASSUME_TAC THENL
       [ASM_SMT_TAC[INT_ENTIRE; GROUP_MUL; GROUP_POW];
        ALL_TAC] THEN
      USE_THEN "pre" (MP_TAC o SPEC `y:A`) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `b:B` STRIP_ASSUME_TAC) THEN
      UNDISCH_TAC
       `group_div A (group_mul A (group_pow A p j) ((h:B->A) c))
                    (group_mul A (group_pow A p j) (h d)) =
        group_pow A y n` THEN
      ASM_SIMP_TAC[ABELIAN_GROUP_DIV_LCANCEL; GROUP_POW] THEN
      UNDISCH_THEN `(h:B->A) b = y` (SUBST1_TAC o SYM) THEN
      FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[GSYM(MATCH_MP GROUP_HOMOMORPHISM_DIV th);
                     GSYM(MATCH_MP GROUP_HOMOMORPHISM_POW th)]) THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `right_coset G H (c:B) = right_coset G H d` MP_TAC THENL
       [ASM_SIMP_TAC[RIGHT_COSET_EQ] THEN
        EXPAND_TAC "H" THEN
        ASM_SMT_TAC[GROUP_DIV; GROUP_POW];
        ASM_SIMP_TAC[]]]);;

let NSUM_NUMSEG_GAUSS_ODD = prove
 (`!p. ODD p ==> p divides nsum(1..p-1) (\i. i)`,
  SUBGOAL_THEN `!n. 2 * nsum(1..n) (\i. i) = n * (n + 1)` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[NSUM_CLAUSES_NUMSEG; ARITH] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  GEN_TAC THEN REWRITE_TAC[ODD_EXISTS] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST1_TAC) THEN
  REWRITE_TAC[SUC_SUB1; divides] THEN EXISTS_TAC `k:num` THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Principal units. For a ring r and an ideal m, principal_units r m k is    *)
(* the set of units u with u - 1 in m^k, a subgroup of the unit group        *)
(* (PRINCIPAL_UNITS_SUBGROUP), all units for k = 0, decreasing in k. For r   *)
(* local with maximal ideal m, 1 + x is in U^(k) for x in m^k, k >= 1        *)
(* (PRINCIPAL_UNITS_ONE_ADD), and U^(1) is the kernel of the residue map on  *)
(* units (PRINCIPAL_UNITS_1).                                                *)
(*                                                                           *)
(* In a DVR with q = |r/m| finite, m^k/m^(k+n) has q^n elements              *)
(* (CARD_IMAGE_RING_COSET_IDEAL_POW, from IDEAL_NORM_IDEAL_POW of            *)
(* ANT/ideal_norm.ml). As u U^(k+n) = v U^(k+n) iff u - v is in m^(k+n)      *)
(* (PRINCIPAL_UNITS_DIV), the cosets of U^(k+n) in U^(k) correspond to those *)
(* of m^(k+n) in m^k for k >= 1, so [U^(k):U^(k+n)] = q^n                    *)
(* (CARD_QUOTIENT_PRINCIPAL_UNITS_ADD).                                      *)
(* Likewise the cosets of U^(k) in U correspond to the classes of units in   *)
(* r/m^k, those outside m/m^k, so [U:U^(k)] = (q - 1) q^(k - 1)              *)
(* (CARD_QUOTIENT_PRINCIPAL_UNITS, for an abstract DVR).                     *)
(* ------------------------------------------------------------------------- *)

let principal_units = new_definition
 `principal_units (r:A ring) (m:A->bool) k =
        {u | ring_unit r u /\ ring_sub r u (ring_1 r) IN ideal_pow r m k}`;;

let PRINCIPAL_UNITS_SUBSET = prove
 (`!r (m:A->bool) k. principal_units r m k SUBSET group_carrier(unit_group r)`,
  REWRITE_TAC[principal_units; UNIT_GROUP] THEN SET_TAC[]);;

let PRINCIPAL_UNITS_IN_CARRIER = prove
 (`!r (m:A->bool) j u. u IN principal_units r m j ==> u IN ring_carrier r`,
  ASM_SIMP_TAC[principal_units; IN_ELIM_THM; RING_UNIT_IN_CARRIER]);;

let IN_PRINCIPAL_UNITS = prove
 (`!r (m:A->bool) k u.
        u IN principal_units r m k <=>
        ring_unit r u /\ u IN ring_carrier r /\
        ring_sub r u (ring_1 r) IN ideal_pow r m k`,
  REWRITE_TAC[principal_units; IN_ELIM_THM] THEN
  MESON_TAC[RING_UNIT_IN_CARRIER]);;

let PRINCIPAL_UNITS_0 = prove
 (`!r (m:A->bool). principal_units r m 0 = group_carrier(unit_group r)`,
  REWRITE_TAC[principal_units; IDEAL_POW_0; UNIT_GROUP; EXTENSION;
              IN_ELIM_THM] THEN
  MESON_TAC[RING_SUB; RING_1; ring_unit]);;

let PRINCIPAL_UNITS_SUBGROUP = prove
 (`!r (m:A->bool) k. principal_units r m k subgroup_of unit_group r`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[subgroup_of; principal_units; UNIT_GROUP; SUBSET;
              IN_ELIM_THM] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `k:num`] RING_IDEAL_IDEAL_POW) THEN
  SPEC_TAC(`ideal_pow r (m:A->bool) k`,`j:A->bool`) THEN
  GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_1; RING_SUB_REFL; RING_1; IN_RING_IDEAL_0];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `u:A` THEN STRIP_TAC THEN ASM_SIMP_TAC[RING_UNIT_INV] THEN
    SUBGOAL_THEN `(u:A) IN ring_carrier r /\ ring_inv r u IN ring_carrier r`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[ring_unit; RING_UNIT_INV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub r (ring_inv r u) (ring_1 r):A =
      ring_neg r (ring_mul r (ring_inv r u) (ring_sub r u (ring_1 r)))`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS `ring_sub r (ring_inv r u) (ring_mul r (ring_inv r u)
        u):A` THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL_LINV]; RING_TAC];
      ASM_SMT_TAC[IN_RING_IDEAL_NEG; IN_RING_IDEAL_LMUL]];
    MAP_EVERY X_GEN_TAC [`u:A`; `v:A`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_UNIT_MUL] THEN
    SUBGOAL_THEN `(u:A) IN ring_carrier r /\ (v:A) IN ring_carrier r`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[ring_unit]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub r (ring_mul r u v) (ring_1 r):A =
      ring_add r (ring_mul r (ring_sub r u (ring_1 r)) v)
                 (ring_sub r v (ring_1 r))`
    SUBST1_TAC THENL
     [RING_TAC;
      ASM_SMT_TAC[IN_RING_IDEAL_ADD; IN_RING_IDEAL_RMUL]]]);;

let PRINCIPAL_UNITS_ANTIMONO = prove
 (`!r (m:A->bool) k l.
        m SUBSET ring_carrier r /\ k <= l
        ==> principal_units r m l SUBSET principal_units r m k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[principal_units] THEN
  ASM_SMT_TAC[IDEAL_POW_ANTIMONO]);;

let PRINCIPAL_UNITS_ONE_ADD = prove
 (`!r (m:A->bool) k x.
        local_ring r /\ maximal_ideal r m /\ 1 <= k /\
        x IN ideal_pow r m k
        ==> ring_add r (ring_1 r) x IN principal_units r m k`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `(x:A) IN m /\ x IN ring_carrier r` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IDEAL_POW_ANTIMONO; IDEAL_POW_1; RING_IDEAL_IMP_SUBSET];
    ALL_TAC] THEN
  ASM_SIMP_TAC[principal_units; IN_ELIM_THM;
    RING_RULE `ring_sub r (ring_add r (ring_1 r) (x:A)) (ring_1 r) = x`] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_add r (ring_1 r) x IN (m:A->bool)` ASSUME_TAC THENL
   [MP_TAC(SPEC_ALL LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[IN_ELIM_THM; RING_ADD; RING_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `ring_add r (ring_1 r) x:A`;
                 `x:A`] IN_RING_IDEAL_SUB) THEN
  ASM_SIMP_TAC[RING_RULE
   `ring_sub r (ring_add r (ring_1 r) (x:A)) x = ring_1 r`] THEN
  ASM_SMT_TAC[MAXIMAL_IMP_PROPER_IDEAL; PROPER_IDEAL_ALT;
    RING_IDEAL_EQ_CARRIER]);;

let PRINCIPAL_UNITS_1 = prove
 (`!r (m:A->bool).
        ring_ideal r m
        ==> principal_units r m 1 =
            group_kernel (unit_group r,unit_group(quotient_ring r m))
                         (ring_coset r m)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[principal_units; group_kernel; IDEAL_POW_1; UNIT_GROUP;
               QUOTIENT_RING_1] THEN
  ASM_SMT_TAC[RING_COSET_EQ; ring_unit; RING_1]);;

let PRINCIPAL_UNITS_DIV = prove
 (`!r (m:A->bool) j x y.
        ring_unit r x /\ ring_unit r y
        ==> (group_div (unit_group r) x y IN principal_units r m j <=>
             ring_sub r x y IN ideal_pow r m j)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[group_div; UNIT_GROUP; principal_units; IN_ELIM_THM;
    RING_UNIT_MUL; RING_UNIT_INV] THEN
  SUBGOAL_THEN
   `(x:A) IN ring_carrier r /\ y IN ring_carrier r /\
    ring_inv r y IN ring_carrier r /\ ring_mul r (ring_inv r y) y = ring_1 r`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_unit; RING_UNIT_INV; RING_MUL_LINV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `j:num`] RING_IDEAL_IDEAL_POW) THEN
  SPEC_TAC(`ideal_pow r (m:A->bool) j`,`J:A->bool`) THEN
  GEN_TAC THEN DISCH_TAC THEN
  EQ_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN
     `ring_sub r x y:A =
      ring_mul r (ring_sub r (ring_mul r x (ring_inv r y)) (ring_1 r)) y`
    SUBST1_TAC THENL
     [RING_TAC;
      MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[]];
    SUBGOAL_THEN
     `ring_sub r (ring_mul r x (ring_inv r y)) (ring_1 r):A =
      ring_mul r (ring_sub r x y) (ring_inv r y)`
    SUBST1_TAC THENL
     [RING_TAC;
      MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[]]]);;

let CARD_IMAGE_RING_COSET_IDEAL_POW = prove
 (`!r (m:A->bool) k n.
        DVR r /\ maximal_ideal r m /\ FINITE(ring_carrier(quotient_ring r m))
        ==> FINITE(IMAGE (ring_coset r (ideal_pow r m (k + n)))
                         (ideal_pow r m k)) /\
            CARD(IMAGE (ring_coset r (ideal_pow r m (k + n)))
                       (ideal_pow r m k)) =
            CARD(ring_carrier(quotient_ring r m)) EXP n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DVR_IMP_DEDEKIND) THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `k + n:num`]
    IDEAL_NORM_IDEAL_POW) THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `k:num`] IDEAL_NORM_IDEAL_POW) THEN
  ASM_SIMP_TAC[ideal_norm; DVR_MAXIMAL_IDEAL_NONZERO] THEN
  DISCH_THEN(STRIP_ASSUME_TAC) THEN DISCH_THEN(STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(CARD(ring_carrier(quotient_ring r (m:A->bool))) = 0)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[CARD_EQ_0; RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(IMAGE (ring_coset r (ideal_pow r m (k + n)))
                 (ideal_pow r (m:A->bool) k))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `ring_carrier(quotient_ring r (ideal_pow r (m:A->bool) (k + n)))` THEN
    ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; RING_IDEAL_IDEAL_POW; SUBSET;
      FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_POW];
    ASM_REWRITE_TAC[]] THEN
  ASM_SMT_TAC[CARD_QUOTIENT_RING_CHAIN; RING_IDEAL_IDEAL_POW;
    IDEAL_POW_ANTIMONO; RING_IDEAL_IMP_SUBSET; EXP_ADD; EQ_MULT_LCANCEL;
    EXP_EQ_0]);;

let BIJ_FINITE_CARD = prove
 (`!(f:A->B) s t. BIJ f s t /\ FINITE t ==> FINITE s /\ CARD s = CARD t`,
  REWRITE_TAC[BIJ; INJ; SURJ] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `t = IMAGE (f:A->B) s` SUBST_ALL_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[FINITE_IMAGE_INJ_EQ; CARD_IMAGE_INJ]);;

let CARD_QUOTIENT_PRINCIPAL_UNITS_ADD = prove
 (`!r (m:A->bool) k n.
        DVR r /\ maximal_ideal r m /\
        FINITE(ring_carrier(quotient_ring r m)) /\ 1 <= k
        ==> FINITE(group_carrier(quotient_group
                    (subgroup_generated (unit_group r) (principal_units r m k))
                    (principal_units r m (k + n)))) /\
            CARD(group_carrier(quotient_group
                  (subgroup_generated (unit_group r) (principal_units r m k))
                  (principal_units r m (k + n)))) =
            CARD(ring_carrier(quotient_ring r m)) EXP n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `local_ring(r:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DVR]; ALL_TAC] THEN
  SUBGOAL_THEN
   `principal_units r (m:A->bool) (k + n) SUBSET principal_units r m k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[PRINCIPAL_UNITS_ANTIMONO; RING_IDEAL_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\u. ring_coset r (ideal_pow r m (k + n)) (ring_sub r u (ring_1 r)))
          (principal_units r (m:A->bool) k) =
    IMAGE (ring_coset r (ideal_pow r m (k + n))) (ideal_pow r m k)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN CONJ_TAC THEN
    X_GEN_TAC `u:A` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THENL
     [EXISTS_TAC `ring_sub r u (ring_1 r):A` THEN REWRITE_TAC[] THEN
      UNDISCH_TAC `(u:A) IN principal_units r m k` THEN
      SIMP_TAC[principal_units; IN_ELIM_THM];
      EXISTS_TAC `ring_add r (ring_1 r) u:A` THEN
      ASM_SIMP_TAC[PRINCIPAL_UNITS_ONE_ADD] THEN
      SUBGOAL_THEN `(u:A) IN ring_carrier r` ASSUME_TAC THENL
       [ASM_MESON_TAC[RING_IDEAL_IDEAL_POW; RING_IDEAL_IMP_SUBSET; SUBSET];
        ASM_SIMP_TAC[RING_RULE
         `ring_sub r (ring_add r (ring_1 r) (u:A)) (ring_1 r) = u`]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN principal_units r (m:A->bool) k /\
          y IN principal_units r m k
          ==> (ring_coset r (ideal_pow r m (k + n))
                (ring_sub r x (ring_1 r)) =
               ring_coset r (ideal_pow r m (k + n))
                (ring_sub r y (ring_1 r)) <=>
               group_div (unit_group r) x y IN principal_units r m (k + n))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_unit r (x:A) /\ ring_unit r (y:A) /\
      x IN ring_carrier r /\ y IN ring_carrier r`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[IN_PRINCIPAL_UNITS]; ALL_TAC] THEN
    ASM_SIMP_TAC[PRINCIPAL_UNITS_DIV; RING_COSET_EQ; RING_SUB; RING_1;
      RING_IDEAL_IDEAL_POW; RING_RULE `ring_sub r (ring_sub r (x:A) (ring_1 r))
      (ring_sub r y (ring_1 r)) = ring_sub r x y`];
    ALL_TAC] THEN
  ASM_SMT_TAC[QUOTIENT_GROUP_BIJ; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
    PRINCIPAL_UNITS_SUBGROUP; ABELIAN_SUBGROUP_GENERATED; ABELIAN_UNIT_GROUP;
    ABELIAN_GROUP_NORMAL_SUBGROUP; SUBGROUP_OF_SUBGROUP_GENERATED_EQ;
    GROUP_DIV_SUBGROUP_GENERATED; BIJ_FINITE_CARD;
    CARD_IMAGE_RING_COSET_IDEAL_POW]);;

let CARD_QUOTIENT_PRINCIPAL_UNITS = prove
 (`!r (m:A->bool) k.
        DVR r /\ maximal_ideal r m /\
        FINITE(ring_carrier(quotient_ring r m)) /\ 1 <= k
        ==> FINITE(group_carrier(quotient_group (unit_group r)
                                  (principal_units r m k))) /\
            CARD(group_carrier(quotient_group (unit_group r)
                                (principal_units r m k))) =
            (CARD(ring_carrier(quotient_ring r m)) - 1) *
            CARD(ring_carrier(quotient_ring r m)) EXP (k - 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DVR_IMP_DEDEKIND) THEN
  SUBGOAL_THEN `local_ring(r:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DVR]; ALL_TAC] THEN
  SUBGOAL_THEN `~(m = {ring_0 r:A})` ASSUME_TAC THENL
   [MATCH_MP_TAC DVR_MAXIMAL_IDEAL_NONZERO THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `J = ideal_pow r (m:A->bool) k` THEN
  SUBGOAL_THEN `ring_ideal r (J:A->bool) /\ J SUBSET m` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_IDEAL_IDEAL_POW; IDEAL_POW_ANTIMONO; IDEAL_POW_1;
     RING_IDEAL_IMP_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`unit_group r:A group`; `principal_units r (m:A->bool) k`;
    `ring_coset r (J:A->bool)`;
    `IMAGE (ring_coset r (J:A->bool)) {u:A | ring_unit r u}`]
   QUOTIENT_GROUP_BIJ) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_UNIT_GROUP; ABELIAN_GROUP_NORMAL_SUBGROUP;
      PRINCIPAL_UNITS_SUBGROUP; UNIT_GROUP; IN_ELIM_THM; PRINCIPAL_UNITS_DIV;
        RING_COSET_EQ; ring_unit];
    DISCH_THEN(X_CHOOSE_TAC `g:(A->bool)->(A->bool)`)] THEN
  SUBGOAL_THEN
   `IMAGE (ring_coset r (J:A->bool)) {u:A | ring_unit r u} =
    ring_carrier(quotient_ring r J) DIFF IMAGE (ring_coset r J) (m:A->bool)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!u:A. u IN ring_carrier r ==> (ring_unit r u <=> ~(u IN m))`
    ASSUME_TAC THENL
     [MP_TAC(SPEC_ALL LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      SIMP_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!u v:A. u IN ring_carrier r /\ v IN m /\
              ring_coset r J u = ring_coset r J v
              ==> u IN m`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(v:A) IN ring_carrier r` ASSUME_TAC THENL
       [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
      SUBGOAL_THEN `ring_sub r u v IN (J:A->bool)` ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_COSET_EQ]; ALL_TAC] THEN
      SUBGOAL_THEN `u:A = ring_add r (ring_sub r u v) v` SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_RULE `ring_add r (ring_sub r u v) v = u:A`];
        MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM SET_TAC[]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[QUOTIENT_RING_CARRIER] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_DIFF; IN_ELIM_THM; IN_IMAGE] THEN
    ASM_SMT_TAC[ring_unit];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `k:num`] IDEAL_NORM_IDEAL_POW) THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `1`; `(k:num) - 1`]
    CARD_IMAGE_RING_COSET_IDEAL_POW) THEN
  ASM_SIMP_TAC[ARITH_RULE `1 <= (k:num) ==> 1 + k - 1 = k`; IDEAL_POW_1;
    ideal_norm] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `IMAGE (ring_coset r (J:A->bool)) (m:A->bool) SUBSET
    ring_carrier(quotient_ring r J)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; SUBSET; FORALL_IN_IMAGE;
      IN_ELIM_THM] THEN
    ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET];
    ALL_TAC] THEN
  ASM_SMT_TAC[BIJ_FINITE_CARD; CARD_DIFF; EXP; RIGHT_SUB_DISTRIB;
    FINITE_DIFF]);;

(* ------------------------------------------------------------------------- *)
(* n-th powers of principal units, where n generates m^e in a DVR. For x in  *)
(* r, (1 + x)^n = 1 + n x + x^2 y for some y (RING_POW_ONE_ADD_EXPANSION),   *)
(* and a - b in an ideal j gives a^n - b^n in j (RING_POW_SUB_IN_IDEAL). If  *)
(* z in U^(k) with k > e has z^n = 1, then z - 1 in m^j gives n (z - 1) in   *)
(* m^(2 j) and so z - 1 in m^(j+1); by the Krull intersection theorem z = 1  *)
(* (PRINCIPAL_UNITS_POW_EQ_1).                                               *)
(* If v is in U^(e+j) with j > e, then v = 1 + n y with y in m^j, and s = 1  *)
(* + y is in U^(j) with s^n - v in m^(e+j+1) (PRINCIPAL_UNITS_POW_STEP).     *)
(* Iterating by dependent choice and taking the limit, every w in U^(k+e)    *)
(* with k > e is u^n for some u in U^(k) when r is complete                  *)
(* (PRINCIPAL_UNITS_POW_SURJECTIVE).                                         *)
(* Iterating, every w in U^(j+ke) with j > e is the n^k-th power of an       *)
(* element of U^(j) (PRINCIPAL_UNITS_POW_EXP_SURJECTIVE). So if r/m has      *)
(* characteristic l, l prime with (l) = m^e, and n = l^a n' with a = index l *)
(* n and l not dividing n', then n' is a unit and every u with u - 1 in      *)
(* m^(1+(a+1)e) is the n-th power of an element of U^(1): the l^a-th root    *)
(* lies in U^(1+e), and its n'-th root comes from the case e = 0             *)
(* (DVR_UNIT_POWER_DEPTH; the admissible depth at a place above l). If (n) = *)
(* m^e and e <= k, the n-th power maps U^(k) into U^(k+e)                    *)
(* (PRINCIPAL_UNITS_POW); for a complete DVR r of characteristic 0 with      *)
(* finite residue field and n nonzero, [r^x : r^xn] = |mu_n(r)| |r/(n)| and  *)
(* [K^x : K^xn] = n |mu_n(r)| |r/(n)| for K = fraction_ring r                *)
(* (DVR_UNITS_MOD_POWERS), with V = U^(e+1), W = U^(2e+1) and the index of   *)
(* n-th powers; the fraction field comes from [k^x : k^xn] = n [r^x : r^xn]  *)
(* for any field of fractions (DVR_FIELD_OF_FRACTIONS_UNITS_MOD_POWERS); and *)
(* |r/(a)| = q^(v(a)) for a DVR with finite residue field                    *)
(* (DVR_CARD_QUOTIENT_IDEAL_GENERATED).                                      *)
(* ------------------------------------------------------------------------- *)

let RING_POW_ONE_ADD_EXPANSION = prove
 (`!r x:A n.
        x IN ring_carrier r
        ==> ?y. y IN ring_carrier r /\
                ring_pow r (ring_add r (ring_1 r) x) n =
                ring_add r (ring_add r (ring_1 r)
                                       (ring_mul r (ring_of_num r n) x))
                           (ring_mul r (ring_pow r x 2) y)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN INDUCT_TAC THENL
   [EXISTS_TAC `ring_0 r:A` THEN
    ASM_SIMP_TAC[ring_pow; RING_OF_NUM_0; RING_0] THEN RING_TAC;
    FIRST_X_ASSUM(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC
     `ring_add r (ring_add r y (ring_of_num r n)) (ring_mul r x y):A` THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_OF_NUM; ring_pow; ring_of_num] THEN
    MP_TAC(SPEC_ALL RING_OF_NUM) THEN
    SPEC_TAC(`ring_of_num r n:A`,`c:A`) THEN GEN_TAC THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_POW_2] THEN RING_TAC]);;

let PRINCIPAL_UNITS_POW_EQ_1 = prove
 (`!r (m:A->bool) n e k z.
        DVR r /\ maximal_ideal r m /\
        ideal_generated r {ring_of_num r n} = ideal_pow r m e /\ e < k /\
        z IN principal_units r m k /\ ring_pow r z n = ring_1 r
        ==> z = ring_1 r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DVR_IMP_DEDEKIND) THEN
  SUBGOAL_THEN `integral_domain(r:A ring) /\ noetherian_ring r`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[DVR; PID_IMP_INTEGRAL_DOMAIN; PID_IMP_NOETHERIAN_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(m = {ring_0 r:A})` ASSUME_TAC THENL
   [MATCH_MP_TAC DVR_MAXIMAL_IDEAL_NONZERO THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(m = ring_carrier r:A->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MAXIMAL_IMP_PROPER_IDEAL; PROPER_IDEAL_ALT]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num r n IN ideal_pow r (m:A->bool) (e + 1))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN
     `ideal_pow r (m:A->bool) e SUBSET ideal_pow r m (e + 1)`
    MP_TAC THENL
     [ASM_SMT_TAC[IDEAL_GENERATED_MINIMAL; RING_IDEAL_IDEAL_POW];
      DISCH_TAC] THEN
    ASM_SMT_TAC[IDEAL_POW_ANTIMONO; RING_IDEAL_IMP_SUBSET; SUBSET_ANTISYM;
      DEDEKIND_IDEAL_POW_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `!d. ring_sub r z (ring_1 r) IN ideal_pow r (m:A->bool) (k + d)`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [ASM_MESON_TAC[IN_PRINCIPAL_UNITS; ADD_CLAUSES]; ALL_TAC] THEN
    SUBGOAL_THEN `(z:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM_MESON_TAC[IN_PRINCIPAL_UNITS]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub r z (ring_1 r) IN ring_carrier r /\
      z = ring_add r (ring_1 r) (ring_sub r z (ring_1 r):A)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_SUB; RING_1] THEN RING_TAC; ALL_TAC] THEN
    ABBREV_TAC `x = ring_sub r z (ring_1 r):A` THEN
    MP_TAC(SPEC_ALL RING_POW_ONE_ADD_EXPANSION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `ring_mul r (ring_of_num r n) x IN
      ideal_pow r (m:A->bool) (e + (2 * (k + d) - e))`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `(e:num) + (2 * (k + d) - e) = (k + d) + (k + d)`
      SUBST1_TAC THENL
       [UNDISCH_TAC `e:num < k` THEN ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_mul r (ring_of_num r n) x:A =
        ring_neg r (ring_mul r (ring_mul r x x) y)`
      SUBST1_TAC THENL
       [UNDISCH_TAC
         `ring_pow r (ring_add r (ring_1 r) x) n:A =
          ring_add r (ring_add r (ring_1 r) (ring_mul r (ring_of_num r n) x))
                   (ring_mul r (ring_pow r x 2) y)` THEN
        UNDISCH_THEN `z:A = ring_add r (ring_1 r) x` (SUBST1_TAC o SYM) THEN
        ASM_SIMP_TAC[RING_POW_2] THEN
        MP_TAC(SPEC_ALL RING_OF_NUM) THEN
        SPEC_TAC(`ring_of_num r n:A`,`c:A`) THEN GEN_TAC THEN
        DISCH_TAC THEN RING_TAC;
        ALL_TAC] THEN
      ASM_SMT_TAC[IN_RING_IDEAL_NEG; RING_IDEAL_IDEAL_POW; IN_RING_IDEAL_RMUL;
        IDEAL_POW_ADD; RING_IDEAL_IMP_SUBSET; RING_MUL_IN_IDEAL_PROD];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `ring_of_num r n:A`; `x:A`;
                   `e:num`; `2 * (k + d) - (e:num)`]
                     DEDEKIND_IDEAL_POW_MUL_CANCEL) THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL; RING_OF_NUM] THEN
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `(k:num) + SUC d`;
                   `2 * (k + d) - (e:num)`]
      IDEAL_POW_ANTIMONO) THEN
    ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET] THEN
    ANTS_TAC THENL [UNDISCH_TAC `e:num < k` THEN ARITH_TAC; SET_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`] KRULL_INTERSECTION_DOMAIN) THEN
  ASM_SIMP_TAC[MAXIMAL_IMP_PROPER_IDEAL; EXTENSION; INTERS_GSPEC; IN_ELIM_THM;
    IN_UNIV; IN_SING] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_sub r z (ring_1 r):A`) THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `j:num`; `(k:num) + j`]
      IDEAL_POW_ANTIMONO) THEN
    ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET];
    ASM_SMT_TAC[IN_PRINCIPAL_UNITS; RING_SUB_EQ_0; RING_1]]);;

let PRINCIPAL_UNITS_POW_STEP = prove
 (`!r (m:A->bool) n e j v.
        DVR r /\ maximal_ideal r m /\
        ideal_generated r {ring_of_num r n} = ideal_pow r m e /\ e < j /\
        v IN principal_units r m (e + j)
        ==> ?s. s IN principal_units r m j /\
                ring_sub r (ring_pow r s n) v IN ideal_pow r m (e + j + 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_PRINCIPAL_UNITS]) THEN
  SUBGOAL_THEN
   `?y:A. y IN ideal_pow r m j /\
          ring_sub r v (ring_1 r) = ring_mul r (ring_of_num r n) y`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IDEAL_PROD_SCALE; RING_OF_NUM; RING_IDEAL_IDEAL_POW;
     IDEAL_POW_ADD; RING_IDEAL_IMP_SUBSET; IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(y:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IDEAL_POW; RING_IDEAL_IMP_SUBSET; SUBSET];
    ALL_TAC] THEN
  EXISTS_TAC `ring_add r (ring_1 r) y:A` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[PRINCIPAL_UNITS_ONE_ADD; DVR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `y:A`; `n:num`] RING_POW_ONE_ADD_EXPANSION) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `ring_sub r
     (ring_add r (ring_add r (ring_1 r) (ring_mul r (ring_of_num r n) y))
                 (ring_mul r (ring_pow r y 2) w)) v:A =
    ring_mul r (ring_mul r y y) w`
  SUBST1_TAC THENL
   [UNDISCH_TAC
     `ring_sub r v (ring_1 r):A = ring_mul r (ring_of_num r n) y` THEN
    ASM_SIMP_TAC[RING_POW_2] THEN
    MP_TAC(SPEC_ALL RING_OF_NUM) THEN
    SPEC_TAC(`ring_of_num r n:A`,`c:A`) THEN GEN_TAC THEN
    DISCH_TAC THEN RING_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
  ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `(e:num) + j + 1`; `(j:num) + j`]
    IDEAL_POW_ANTIMONO) THEN
  ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; IDEAL_POW_ADD; RING_MUL_IN_IDEAL_PROD]);;

let PRINCIPAL_UNITS_POW_SURJECTIVE = prove
 (`!r (m:A->bool) n e k w.
        DVR r /\ maximal_ideal r m /\ adically_complete r m /\
        ideal_generated r {ring_of_num r n} = ideal_pow r m e /\ e < k /\
        w IN principal_units r m (k + e)
        ==> ?u. u IN principal_units r m k /\ ring_pow r u n = w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `local_ring(r:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DVR]; ALL_TAC] THEN
  SUBGOAL_THEN `(m:A->bool) SUBSET ring_carrier r` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit r (w:A) /\ w IN ring_carrier r /\
    ring_sub r w (ring_1 r) IN ideal_pow r m (e + k)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_PRINCIPAL_UNITS; ADD_SYM]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\i (u:A). u IN principal_units r m k /\
               ring_sub r (ring_pow r u n) w IN ideal_pow r m (e + k + i)`;
    `\i (u:A) u'. ring_sub r u' u IN ideal_pow r m (k + i)`]
   DEPENDENT_CHOICE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [EXISTS_TAC `ring_1 r:A` THEN
      REWRITE_TAC[ADD_CLAUSES; RING_POW_ONE] THEN CONJ_TAC THENL
       [MP_TAC(SPEC_ALL PRINCIPAL_UNITS_SUBGROUP) THEN
        SIMP_TAC[subgroup_of; UNIT_GROUP];
        SUBGOAL_THEN
         `ring_sub r (ring_1 r) w:A = ring_neg r (ring_sub r w (ring_1 r))`
        SUBST1_TAC THENL
         [ASM_SIMP_TAC[RING_RULE
           `ring_sub r (ring_1 r) w = ring_neg r (ring_sub r w (ring_1 r)):A`];
          ASM_SIMP_TAC[IN_RING_IDEAL_NEG; RING_IDEAL_IDEAL_POW]]];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `u:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_unit r (u:A) /\ u IN ring_carrier r` STRIP_ASSUME_TAC
    THENL [ASM_MESON_TAC[IN_PRINCIPAL_UNITS]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_unit r (ring_pow r u n:A) /\ ring_pow r u n IN ring_carrier r /\
      ring_inv r (ring_pow r u n) IN ring_carrier r /\
      ring_mul r (ring_pow r u n) (ring_inv r (ring_pow r u n)) = ring_1 r`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_UNIT_POW; ring_unit; RING_UNIT_INV; RING_MUL_SYM;
       RING_MUL_LINV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul r w (ring_inv r (ring_pow r u n)) IN
      principal_units r (m:A->bool) (e + (k + i))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[principal_units; IN_ELIM_THM; RING_UNIT_MUL;
        RING_UNIT_INV] THEN
      SUBGOAL_THEN
       `ring_sub r (ring_mul r w (ring_inv r (ring_pow r u n))) (ring_1 r):A =
        ring_mul r (ring_neg r (ring_sub r (ring_pow r u n) w))
                   (ring_inv r (ring_pow r u n))`
      SUBST1_TAC THENL
       [TRANS_TAC EQ_TRANS
         `ring_sub r (ring_mul r w (ring_inv r (ring_pow r u n)))
                     (ring_mul r (ring_pow r u n)
                                 (ring_inv r (ring_pow r u n))):A` THEN
        CONJ_TAC THENL
         [ASM_REWRITE_TAC[];
          ASM_SIMP_TAC[RING_RULE
           `ring_sub r (ring_mul r w z) (ring_mul r x z) =
            ring_mul r (ring_neg r (ring_sub r x w)) (z:A)`]];
        ASM_SMT_TAC[IN_RING_IDEAL_RMUL; RING_IDEAL_IDEAL_POW;
          IN_RING_IDEAL_NEG]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `n:num`; `e:num`; `(k:num) + i`;
                   `ring_mul r w (ring_inv r (ring_pow r u n)):A`]
      PRINCIPAL_UNITS_POW_STEP) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [UNDISCH_TAC `e:num < k` THEN ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `ring_unit r (s:A) /\ s IN ring_carrier r /\
                  ring_sub r s (ring_1 r) IN ideal_pow r m (k + i)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[IN_PRINCIPAL_UNITS]; ALL_TAC] THEN
    EXISTS_TAC `ring_mul r u s:A` THEN REPEAT CONJ_TAC THENL
     [MP_TAC(SPEC_ALL PRINCIPAL_UNITS_SUBGROUP) THEN
      REWRITE_TAC[subgroup_of; UNIT_GROUP] THEN
      DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `k:num`; `(k:num) + i`]
        PRINCIPAL_UNITS_ANTIMONO) THEN
      ASM_REWRITE_TAC[LE_ADD] THEN ASM SET_TAC[];
      SUBGOAL_THEN
       `ring_sub r (ring_pow r (ring_mul r u s) n) w:A =
        ring_mul r (ring_pow r u n)
         (ring_sub r (ring_pow r s n)
                     (ring_mul r w (ring_inv r (ring_pow r u n))))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_MUL_POW] THEN
        TRANS_TAC EQ_TRANS
         `ring_sub r (ring_mul r (ring_pow r u n) (ring_pow r s n))
                     (ring_mul r w
                       (ring_mul r (ring_pow r u n)
                                   (ring_inv r (ring_pow r u n)))):A` THEN
        CONJ_TAC THENL
         [ASM_SIMP_TAC[RING_MUL_RID];
          ASM_SIMP_TAC[RING_RULE
           `ring_sub r (ring_mul r x y) (ring_mul r w (ring_mul r x z)) =
            ring_mul r x (ring_sub r y (ring_mul r w (z:A)))`; RING_POW]];
        ASM_SMT_TAC[IN_RING_IDEAL_LMUL; RING_IDEAL_IDEAL_POW]];
      SUBGOAL_THEN
       `ring_sub r (ring_mul r u s) u:A =
        ring_mul r u (ring_sub r s (ring_1 r))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_RULE
         `ring_sub r (ring_mul r u s) u =
          ring_mul r u (ring_sub r s (ring_1 r)):A`];
        ASM_SIMP_TAC[IN_RING_IDEAL_LMUL; RING_IDEAL_IDEAL_POW]]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:num->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!i. (f:num->A) i IN principal_units r m k /\ f i IN ring_carrier r /\
        ring_sub r (ring_pow r (f i) n) w IN ideal_pow r m (e + k + i) /\
        ring_sub r (f(SUC i)) (f i) IN ideal_pow r m (k + i)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_PRINCIPAL_UNITS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`] ADICALLY_COMPLETE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sep") (MP_TAC o SPEC `f:num->A`)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `i:num`; `(k:num) + i`]
      IDEAL_POW_ANTIMONO) THEN
    ASM_SMT_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `a:A` THEN CONJ_TAC THENL
   [SUBGOAL_THEN `ring_sub r a (ring_1 r) IN ideal_pow r (m:A->bool) k`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_sub r a (ring_1 r):A =
        ring_add r (ring_sub r a ((f:num->A) k)) (ring_sub r (f k) (ring_1 r))`
      SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN RING_TAC;
        ASM_SMT_TAC[IN_RING_IDEAL_ADD; RING_IDEAL_IDEAL_POW;
          IN_PRINCIPAL_UNITS]];
      MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `k:num`;
                     `ring_sub r a (ring_1 r):A`] PRINCIPAL_UNITS_ONE_ADD) THEN
      ASM_REWRITE_TAC[] THEN
      ANTS_TAC THENL [UNDISCH_TAC `e:num < k` THEN ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_RULE
       `ring_add r (ring_1 r) (ring_sub r a (ring_1 r)) = a:A`]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_pow r a n:A`; `w:A`] RING_SUB_EQ_0) THEN
  ASM_SIMP_TAC[RING_POW] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REMOVE_THEN "sep" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_SUB; RING_POW] THEN
  X_GEN_TAC `i:num` THEN
  SUBGOAL_THEN
   `ring_sub r (ring_pow r a n) w:A =
    ring_add r (ring_sub r (ring_pow r a n) (ring_pow r ((f:num->A) i) n))
               (ring_sub r (ring_pow r (f i) n) w)`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN RING_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC IN_RING_IDEAL_ADD THEN REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_POW_SUB_IN_IDEAL; RING_IDEAL_IDEAL_POW];
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `i:num`; `(e:num) + k + i`]
      IDEAL_POW_ANTIMONO) THEN
    ASM_REWRITE_TAC[ARITH_RULE `(i:num) <= e + k + i`] THEN ASM SET_TAC[]]);;

let PRINCIPAL_UNITS_POW_EXP_SURJECTIVE = prove
 (`!r (m:A->bool) n e j k w.
        DVR r /\ maximal_ideal r m /\ adically_complete r m /\
        ideal_generated r {ring_of_num r n} = ideal_pow r m e /\ e < j /\
        w IN principal_units r m (j + k * e)
        ==> ?u. u IN principal_units r m j /\ ring_pow r u (n EXP k) = w`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  REPLICATE_TAC 5 DISCH_TAC THEN
  SPEC_TAC(`w:A`,`w:A`) THEN SPEC_TAC(`k:num`,`k:num`) THEN
  INDUCT_TAC THENL
   [ASM_SMT_TAC[EXP; RING_POW_1; IN_PRINCIPAL_UNITS];
    ALL_TAC] THEN
  X_GEN_TAC `w:A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `n:num`; `e:num`; `j + k * e:num`;
                 `w:A`] PRINCIPAL_UNITS_POW_SURJECTIVE) THEN
  ASM_SMT_TAC[EXP; IN_PRINCIPAL_UNITS; RING_POW_POW]);;

let PRINCIPAL_UNITS_POW = prove
 (`!r (m:A->bool) n e k u.
        DVR r /\ maximal_ideal r m /\
        ideal_generated r {ring_of_num r n} = ideal_pow r m e /\ e <= k /\
        u IN principal_units r m k
        ==> ring_pow r u n IN principal_units r m (k + e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `(m:A->bool) SUBSET ring_carrier r` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_PRINCIPAL_UNITS]) THEN
  SUBGOAL_THEN
   `ring_sub r u (ring_1 r) IN ring_carrier r /\
    u = ring_add r (ring_1 r) (ring_sub r u (ring_1 r)):A`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_1] THEN RING_TAC; ALL_TAC] THEN
  ABBREV_TAC `y = ring_sub r u (ring_1 r):A` THEN
  REWRITE_TAC[principal_units; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[RING_UNIT_POW] THEN
  UNDISCH_THEN `u = ring_add r (ring_1 r) y:A` SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `y:A`; `n:num`] RING_POW_ONE_ADD_EXPANSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_sub r
     (ring_add r (ring_add r (ring_1 r) (ring_mul r (ring_of_num r n) y))
                 (ring_mul r (ring_pow r y 2) w)) (ring_1 r):A =
    ring_add r (ring_mul r (ring_of_num r n) y) (ring_mul r (ring_mul r y y) w)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_POW_2] THEN
    MP_TAC(SPEC_ALL RING_OF_NUM) THEN
    SPEC_TAC(`ring_of_num r n:A`,`c:A`) THEN GEN_TAC THEN
    DISCH_TAC THEN RING_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC IN_RING_IDEAL_ADD THEN REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[IDEAL_POW_ADD; RING_MUL_IN_IDEAL_PROD;
     IN_IDEAL_GENERATED_SELF; RING_OF_NUM];
    MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
    MATCH_MP_TAC(SET_RULE `!s t x:A. x IN s /\ s SUBSET t ==> x IN t`) THEN
    EXISTS_TAC `ideal_pow r (m:A->bool) (k + k)` THEN ASM_SMT_TAC[IDEAL_POW_ADD;
      RING_MUL_IN_IDEAL_PROD; IDEAL_POW_ANTIMONO]]);;

let DVR_FIELD_OF_FRACTIONS_UNITS_MOD_POWERS = prove
 (`!r k (h:A->B) m n.
        DVR r /\ maximal_ideal r m /\ field_of_fractions (r,k) h /\
        ~(n = 0) /\
        FINITE(group_carrier(quotient_group (unit_group r)
                 {ring_pow r x n | x | ring_unit r x}))
        ==> group_carrier(quotient_group (unit_group k)
                 {ring_pow k x n | x | ring_unit k x}) HAS_SIZE
            n * CARD(group_carrier(quotient_group (unit_group r)
                       {ring_pow r x n | x | ring_unit r x}))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_of_fractions]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `dedekind_domain (r:A ring) /\ prime_ideal r m /\ ~(m = {ring_0 r})`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[DVR_IMP_DEDEKIND; MAXIMAL_IMP_PRIME_IDEAL; MAXIMAL_IDEAL_0;
     DVR];
    ALL_TAC] THEN
  SUBGOAL_THEN `?t:A. t IN ring_carrier r /\ ideal_generated r {t} = m`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[PID; DVR; PRIME_IMP_RING_IDEAL; principal_ideal];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(t:A = ring_0 r)` ASSUME_TAC THENL
   [ASM_SMT_TAC[IDEAL_GENERATED_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit k ((h:A->B) t) /\
    dedekind_valuation (r,k) (h:A->B) m (h t) = &1`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; FIELD_UNIT;
     RING_MONOMORPHISM_EQ_0; DEDEKIND_VALUATION_IMAGE; IDEAL_VALUATION_PRIME];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`unit_group(r:A ring)`; `unit_group(k:B ring)`; `h:A->B`;
                 `dedekind_valuation (r,k) (h:A->B) m`; `(h:A->B) t`;
                 `n:num`]
    ABELIAN_GROUP_POWERS_INDEX_VALUATION) THEN
  ASM_SIMP_TAC[UNIT_GROUP_POW; UNIT_GROUP; IN_ELIM_THM; ABELIAN_UNIT_GROUP;
    GROUP_HOMOMORPHISM_UNIT_GROUP] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [(* h is injective on the units *)
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_monomorphism]) THEN
    MESON_TAC[RING_UNIT_IN_CARRIER];
    (* v is additive on k^x *)
    ASM_SIMP_TAC[FIELD_UNIT; DEDEKIND_VALUATION_MUL];
    (* the image of r^x is the kernel of v *)
    MP_TAC(SPEC_ALL DVR_DEDEKIND_VALUATION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    ASM_SIMP_TAC[FIELD_UNIT] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[CONJ_ASSOC]]);;

let DVR_UNITS_MOD_POWERS = prove
 (`!r (m:A->bool) n.
        DVR r /\ maximal_ideal r m /\ adically_complete r m /\
        FINITE(ring_carrier(quotient_ring r m)) /\ ring_char r = 0 /\
        ~(n = 0)
        ==> group_carrier(quotient_group (unit_group r)
                            {ring_pow r x n | x | ring_unit r x}) HAS_SIZE
            CARD {z | z IN ring_carrier r /\ ring_pow r z n = ring_1 r} *
            CARD(ring_carrier(quotient_ring r
                   (ideal_generated r {ring_of_num r n}))) /\
            group_carrier(quotient_group (unit_group(fraction_ring r))
                            {ring_pow (fraction_ring r) x n | x |
                             ring_unit (fraction_ring r) x}) HAS_SIZE
            n * CARD {z | z IN ring_carrier r /\ ring_pow r z n = ring_1 r} *
                CARD(ring_carrier(quotient_ring r
                       (ideal_generated r {ring_of_num r n})))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ALL_TAC;
    DISCH_TAC THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o CONJUNCT2 o
      GEN_REWRITE_RULE I [HAS_SIZE]) THEN
    MATCH_MP_TAC DVR_FIELD_OF_FRACTIONS_UNITS_MOD_POWERS THEN
    ASM_SMT_TAC[FIELD_OF_FRACTIONS_FRACTION_RING; DVR; PID; HAS_SIZE]] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `(m:A->bool) SUBSET ring_carrier r` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num r n:A = ring_0 r)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?e. ideal_generated r {ring_of_num r n:A} = ideal_pow r m e`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[DVR_IDEAL_MAXIMAL_POW; RING_IDEAL_IDEAL_GENERATED;
     IDEAL_GENERATED_EQ_0; RING_OF_NUM];
    ALL_TAC] THEN
  (* V = U^(e+1) is mapped onto W = U^(2e+1) by the n-th power *)
  SUBGOAL_THEN
   `{ring_pow r v n | v | v IN principal_units r m (e + 1)} =
    principal_units r (m:A->bool) ((e + 1) + e)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[PRINCIPAL_UNITS_POW;
     PRINCIPAL_UNITS_POW_SURJECTIVE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(quotient_group (unit_group r)
             (principal_units r (m:A->bool) ((e + 1) + e))))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[CARD_QUOTIENT_PRINCIPAL_UNITS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{z | z IN ring_carrier r /\ ring_pow r z n = ring_1 r} =
    {x:A | ring_unit r x /\ ring_pow r x n = ring_1 r}`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_POW_EQ; RING_UNIT_1; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD(ring_carrier(quotient_ring r
           (ideal_generated r {ring_of_num r n:A}))) =
    CARD(ring_carrier(quotient_ring r m)) EXP e`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `0`; `e:num`]
      CARD_IMAGE_RING_COSET_IDEAL_POW) THEN
    ASM_SIMP_TAC[ADD_CLAUSES; IDEAL_POW_0; QUOTIENT_RING_CARRIER;
      RING_IDEAL_IDEAL_POW; SIMPLE_IMAGE; ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `e + 1`; `e:num`]
    CARD_QUOTIENT_PRINCIPAL_UNITS_ADD) THEN
  ASM_REWRITE_TAC[ARITH_RULE `1 <= e + 1`] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  MP_TAC(ISPECL [`unit_group(r:A ring)`;
                 `principal_units r (m:A->bool) (e + 1)`;
                 `principal_units r (m:A->bool) ((e + 1) + e)`; `n:num`]
    ABELIAN_GROUP_POWERS_INDEX) THEN
  ASM_REWRITE_TAC[UNIT_GROUP_POW; UNIT_GROUP; IN_ELIM_THM; ABELIAN_UNIT_GROUP;
    PRINCIPAL_UNITS_SUBGROUP] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[PRINCIPAL_UNITS_ANTIMONO];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC PRINCIPAL_UNITS_POW_EQ_1 THEN
      MAP_EVERY EXISTS_TAC [`m:A->bool`; `n:num`; `e:num`; `e + 1`] THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC];
    DISCH_TAC] THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN
  MATCH_MP_TAC FINITE_QUOTIENT_GROUP_MONO THEN
  EXISTS_TAC `principal_units r (m:A->bool) ((e + 1) + e)` THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_UNIT_GROUP;
               PRINCIPAL_UNITS_SUBGROUP] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `{ring_pow r x n | x | ring_unit r x} =
      IMAGE (\x. group_pow (unit_group r) x n)
            (group_carrier(unit_group(r:A ring)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[UNIT_GROUP_POW; UNIT_GROUP] THEN SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    ASM_SMT_TAC[ABELIAN_GROUP_HOMOMORPHISM_POWERING; ABELIAN_UNIT_GROUP;
      CARRIER_SUBGROUP_OF];
    UNDISCH_TAC
     `{ring_pow r v n | v | v IN principal_units r m (e + 1)} =
      principal_units r (m:A->bool) ((e + 1) + e)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `e + 1`]
      PRINCIPAL_UNITS_SUBSET) THEN
    REWRITE_TAC[UNIT_GROUP] THEN SET_TAC[]]);;

let DVR_CARD_QUOTIENT_IDEAL_GENERATED = prove
 (`!r (m:A->bool) a.
        DVR r /\ maximal_ideal r m /\ FINITE(ring_carrier(quotient_ring r m)) /\
        a IN ring_carrier r /\ ~(a = ring_0 r)
        ==> CARD(ring_carrier(quotient_ring r (ideal_generated r {a}))) =
            CARD(ring_carrier(quotient_ring r m)) EXP
            ideal_valuation r m (ideal_generated r {a})`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `?e. ideal_generated r {a:A} = ideal_pow r m e`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC DVR_IDEAL_MAXIMAL_POW THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; IDEAL_GENERATED_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `dedekind_domain (r:A ring) /\ prime_ideal r m /\ ~(m = {ring_0 r})`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[DVR_IMP_DEDEKIND; MAXIMAL_IMP_PRIME_IDEAL; MAXIMAL_IDEAL_0;
     DVR];
    ALL_TAC] THEN
  ASM_SIMP_TAC[IDEAL_VALUATION_IDEAL_POW; IDEAL_VALUATION_PRIME;
               MULT_CLAUSES] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `0`; `e:num`]
    CARD_IMAGE_RING_COSET_IDEAL_POW) THEN
  ASM_SIMP_TAC[ADD_CLAUSES; IDEAL_POW_0; QUOTIENT_RING_CARRIER;
    RING_IDEAL_IDEAL_POW; SIMPLE_IMAGE; ETA_AX]);;

let DVR_UNIT_POWER_DEPTH = prove
 (`!r (m:A->bool) l e n u.
        DVR r /\ maximal_ideal r m /\ adically_complete r m /\ prime l /\
        ring_char(quotient_ring r m) = l /\
        ideal_generated r {ring_of_num r l} = ideal_pow r m e /\ ~(n = 0) /\
        u IN ring_carrier r /\
        ring_sub r u (ring_1 r) IN ideal_pow r m (1 + (index l n + 1) * e)
        ==> ?z. z IN principal_units r m 1 /\ ring_pow r z n = u`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `local_ring(r:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DVR]; ALL_TAC] THEN
  SUBGOAL_THEN `(m:A->bool) SUBSET ring_carrier r` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!k. ring_of_num r k IN (m:A->bool) <=> l divides k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_NUM_EQ_0; RING_HOMOMORPHISM_RING_OF_NUM;
     RING_HOMOMORPHISM_RING_COSET; QUOTIENT_RING_0; RING_COSET_EQ_IDEAL;
     RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(l = 1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `l:num`] INDEX_DECOMPOSITION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_unit r (ring_of_num r q:A)` ASSUME_TAC THENL
   [MP_TAC(SPEC_ALL LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_of_num r q:A` o
      GEN_REWRITE_RULE I [EXTENSION]) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; RING_OF_NUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `l:num`; `e:num`; `1 + e`;
                 `index l n`; `u:A`] PRINCIPAL_UNITS_POW_EXP_SURJECTIVE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ARITH_RULE `e < 1 + e`] THEN
    SUBGOAL_THEN `(1 + e) + index l n * e = 1 + (index l n + 1) * e`
    SUBST1_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `u = ring_add r (ring_1 r) (ring_sub r u (ring_1 r):A)`
    SUBST1_TAC THENL
     [UNDISCH_TAC `(u:A) IN ring_carrier r` THEN RING_TAC; ALL_TAC] THEN
    ASM_SMT_TAC[PRINCIPAL_UNITS_ONE_ADD];
    DISCH_THEN(X_CHOOSE_THEN `z1:A` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `q:num`; `0`; `1`; `z1:A`]
    PRINCIPAL_UNITS_POW_SURJECTIVE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[IDEAL_POW_0; IDEAL_GENERATED_SING_EQ_CARRIER; RING_OF_NUM;
                 ARITH] THEN
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `1`; `1 + e`]
      PRINCIPAL_UNITS_ANTIMONO) THEN
    ASM_REWRITE_TAC[ARITH_RULE `1 <= 1 + e`] THEN ASM SET_TAC[];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `z:A` THEN STRIP_TAC] THEN
  ASM_SMT_TAC[IN_PRINCIPAL_UNITS; RING_POW_POW]);;
