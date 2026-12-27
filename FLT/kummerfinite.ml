(* ========================================================================= *)
(* Kummer extensions of number fields are unramified away from p. Let k and  *)
(* l be number fields, h a homomorphism from k to l, and let l be generated  *)
(* over h(k) by nonzero elements whose p-th powers are h c with c in k and   *)
(* v_P(c) = 0, for a nonzero prime P of O_k that does not contain p. Then    *)
(* every prime of O_l above P has trivial inertia group                      *)
(* (NUMBER_FIELD_KUMMER_INERTIA_GROUP). The proof uses that an element with  *)
(* a nonzero power in the ring of integers is in it                          *)
(* (RING_OF_INTEGERS_POW_IMP).                                               *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 17 theorems of this file are kept.   *)

needs "ANT/sunits.ml";;
needs "ANT/nf_decomposition.ml";;
needs "ANT/splitting_types.ml";;
needs "ANT/unramified_outside.ml";;
needs "FLT/infgalois.ml";;
needs "FLT/contcohomology.ml";;
needs "ANT/cyclotomic_galois.ml";;
needs "ANT/cyclotomic_frobenius.ml";;
needs "ANT/valuation_residue.ml";;
needs "ANT/cyclotomic_character.ml";;

(* ------------------------------------------------------------------------- *)
(* Kummer extensions by roots of units are unramified away from p: if each   *)
(* radicand c has v_P(c) = 0 at a nonzero prime P with p NOTIN P, every      *)
(* prime above P has trivial inertia group                                   *)
(* (NUMBER_FIELD_KUMMER_INERTIA_GROUP), using that an element with a nonzero *)
(* power in the ring of integers is in it.                                   *)
(* ------------------------------------------------------------------------- *)

let RING_OF_INTEGERS_POW_IMP = prove
 (`!(k:A ring) x n.
        x IN ring_carrier k /\ ~(n = 0) /\
        ring_pow k x n IN ring_carrier(ring_of_integers k)
        ==> x IN ring_carrier(ring_of_integers k)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[RING_OF_INTEGERS_CARRIER; IN_ELIM_THM] THEN
  MATCH_MP_TAC INTEGRAL_CLOSURE_IDEMPOT THEN
  REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; GSYM ring_of_integers] THEN
  MATCH_MP_TAC INTEGRAL_ELEMENT_FROM_RELATION THEN
  MAP_EVERY EXISTS_TAC
   [`n:num`;
    `\i:num. if i = 0 then ring_neg k (ring_pow k (x:A) n) else ring_0 k`] THEN
  ASM_SIMP_TAC[I_THM] THEN CONJ_TAC THENL
   [MESON_TAC[RING_OF_INTEGERS_FRACTION_FIELD;
              RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[IN_SUBRING_NEG; IN_SUBRING_0; RING_OF_INTEGERS_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum k {i | i < n}
      (\i. ring_mul k (if i = 0 then ring_neg k (ring_pow k (x:A) n)
                       else ring_0 k)
                      (ring_pow k x i)) =
    ring_sum k {i | i < n}
      (\i. if i = 0 then ring_neg k (ring_pow k x n) else ring_0 k)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; ring_pow; RING_MUL_RID; RING_MUL_LZERO; RING_NEG; RING_POW];
    ASM_SIMP_TAC[RING_SUM_DELTA; IN_ELIM_THM; LT_NZ; RING_NEG; RING_POW; RING_ADD_RNEG]]);;

let NUMBER_FIELD_KUMMER_INERTIA_GROUP = prove
 (`!(h:A->B) k l s p P Q.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        s SUBSET ring_carrier l /\ ~(ring_0 l IN s) /\
        (!a. a IN s
             ==> ?c. c IN ring_carrier k /\ ring_pow l a p = h c /\
                     dedekind_valuation (ring_of_integers k,k) I P c = &0) /\
        subfield_generated l (IMAGE h (ring_carrier k) UNION s) = l /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(ring_of_num k p IN P) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q
        ==> group_carrier(inertia_group(k,l) h (ring_of_integers l) Q) = {I}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "rad" o check (fun th ->
    is_forall(concl th) && is_imp(snd(dest_forall(concl th))))) THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B)(ring_0 k) = ring_0 l /\ h(ring_1 k) = ring_1 l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(ring_of_integers k) subring_of (k:A ring) /\
    ring_carrier(ring_of_integers l) subring_of (l:B ring) /\
    ring_carrier(ring_of_integers k) SUBSET ring_carrier k /\
    ring_carrier(ring_of_integers l) SUBSET ring_carrier l /\
    ring_ideal (ring_of_integers k) (P:A->bool) /\
    ring_ideal (ring_of_integers l) (Q:B->bool)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_OF_INTEGERS_SUBRING; RING_OF_INTEGERS_SUBSET;
                 PRIME_IMP_RING_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_0 k IN (P:A->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_RING_IDEAL_0; RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_NUM_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_of_num l p IN (Q:B->bool))` ASSUME_TAC THENL
   [MP_TAC(SPEC `p:num` (MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
     (ASSUME `ring_homomorphism(k,l) (h:A->B)`))) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_TAC THEN
    UNDISCH_TAC `~(ring_of_num k p IN (P:A->bool))` THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `P:A->bool`)) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(ring_of_integers k)
        ==> (h:A->B) x IN ring_carrier(ring_of_integers l)`
  ASSUME_TAC THENL
   [MP_TAC(MATCH_MP RING_HOMOMORPHISM_RING_OF_INTEGERS
     (ASSUME `ring_homomorphism(k,l) (h:A->B)`)) THEN
    REWRITE_TAC[ring_homomorphism] THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `ring_of_integers l:B ring`;
                 `Q:B->bool`] (CONJUNCT1 INERTIA_GROUP)) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBRING; DECOMPOSITION_GROUP_RING_OF_INTEGERS];
    DISCH_THEN SUBST1_TAC] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `f:B->B` THEN
  REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN EQ_TAC THENL
   [ALL_TAC;
    DISCH_THEN SUBST1_TAC THEN
    ASM_SMT_TAC[GALOIS_GROUP_I; IMAGE_I; I_THM; RING_SUB_REFL; IN_RING_IDEAL_0;
      RING_OF_INTEGERS]] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "in"))) THEN
  SUBGOAL_THEN
   `ring_homomorphism(l,l) (f:B->B) /\
    !x. x IN ring_carrier k ==> f((h:A->B) x) = h x`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM; GALOIS_GROUP_FIXES];
    ALL_TAC] THEN
  MATCH_MP_TAC GALOIS_GROUP_EQ_ON_GENERATORS THEN
  MAP_EVERY EXISTS_TAC [`h:A->B`; `k:A ring`; `l:B ring`; `s:B->bool`] THEN
  ASM_REWRITE_TAC[GALOIS_GROUP_I; I_THM] THEN
  X_GEN_TAC `a:B` THEN DISCH_TAC THEN
  USE_THEN "rad" (MP_TAC o SPEC `a:B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(a:B) IN ring_carrier l /\ ~(a = ring_0 l)`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit l ((h:A->B) c) /\ ~(c = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_UNIT; RING_POW; INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  (* c = a1 / b1 with a1, b1 in O_k \ P *)
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `k:A ring`; `I:A->A`;
                 `P:A->bool`; `c:A`] DEDEKIND_VALUATION_POS) THEN
  ASM_SIMP_TAC[RING_OF_INTEGERS_FRACTION_FIELD; RING_OF_INTEGERS;
               INT_LE_REFL; I_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `a1:A` (X_CHOOSE_THEN `b1:A`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(a1:A) IN ring_carrier k /\ (b1:A) IN ring_carrier k /\
    ~(b1 = ring_0 k) /\ ~(a1 = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((a1:A) IN P)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`]
      NUMBER_FIELD_VALUATION_PRIME_IDEAL) THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `b1:A`]
      NUMBER_FIELD_VALUATION_PRIME_IDEAL) THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `b1:A`; `c:A`]
      NUMBER_FIELD_VALUATION_MUL) THEN
    ASM_REWRITE_TAC[INT_ADD_RID] THEN DISCH_THEN SUBST1_TAC THEN
    MESON_TAC[];
    ALL_TAC] THEN
  (* m = b1^p c is in O_k \ P *)
  SUBGOAL_THEN
   `ring_mul k (ring_pow k (b1:A) p) c IN ring_carrier(ring_of_integers k) /\
    ~(ring_mul k (ring_pow k b1 p) c IN P)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_mul k (ring_pow k (b1:A) p) c =
      ring_mul k (ring_pow k b1 (p - 1)) a1`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_POW_ADD; RING_POW_1; RING_MUL_ASSOC; RING_POW];
      ALL_TAC] THEN
    ASM_SMT_TAC[IN_SUBRING_MUL; IN_SUBRING_POW; RING_POW_IN_PRIME_IDEAL; RING_OF_INTEGERS;
      prime_ideal];
    ALL_TAC] THEN
  (* x = h(b1) a is in O_l \ Q *)
  SUBGOAL_THEN
   `(h:A->B) b1 IN ring_carrier l /\ (f:B->B) a IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow l (ring_mul l ((h:A->B) b1) a) p =
    h(ring_mul k (ring_pow k b1 p) c)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_POW; RING_POW;
                 MATCH_MP RING_HOMOMORPHISM_MUL
                  (ASSUME `ring_homomorphism(k,l) (h:A->B)`);
                 MATCH_MP RING_HOMOMORPHISM_POW
                  (ASSUME `ring_homomorphism(k,l) (h:A->B)`)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l ((h:A->B) b1) a IN ring_carrier(ring_of_integers l) /\
    ~(ring_mul l (h b1) a IN Q)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[RING_OF_INTEGERS_POW_IMP; RING_MUL];
      DISCH_TAC THEN
      MP_TAC(ISPECL [`ring_of_integers l:B ring`; `Q:B->bool`;
                     `ring_mul l ((h:A->B) b1) a`; `p:num`]
        RING_POW_IN_IDEAL) THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
      UNDISCH_TAC `~(ring_mul k (ring_pow k (b1:A) p) c IN P)` THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (let tm = `P:A->bool` in fun th ->
        is_eq(concl th) && rand(concl th) = tm)) THEN
      ASM_SIMP_TAC[IN_ELIM_THM; RING_MUL; RING_POW]];
    ALL_TAC] THEN
  (* z = f(a) / a is a p-th root of unity with f x = z x *)
  SUBGOAL_THEN
   `ring_mul l ((f:B->B) a) (ring_inv l a) IN ring_carrier l /\
    ring_pow l (ring_mul l (f a) (ring_inv l a)) p = ring_1 l /\
    f a = ring_mul l (ring_mul l (f a) (ring_inv l a)) a`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MUL; RING_INV; RING_MUL_POW; RING_INV_POW; RING_MUL_RINV; RING_MUL_ASSOC;
     RING_MUL_LINV; RING_MUL_RID; RING_HOMOMORPHISM_POW; FIELD_UNIT];
    ALL_TAC] THEN
  ABBREV_TAC `z = ring_mul l ((f:B->B) a) (ring_inv l a)` THEN
  SUBGOAL_THEN `ring_sub l z (ring_1 l) IN (Q:B->bool)` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_mul l (ring_sub l z (ring_1 l)) (ring_mul l ((h:A->B) b1) a) IN Q`
    MP_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; RING_SUB_RDISTRIB; RING_MUL_LID; RING_1; RING_MUL_ASSOC;
       RING_MUL_SYM];
      ALL_TAC] THEN
    ASM_SMT_TAC[prime_ideal; RING_OF_INTEGERS; IN_SUBRING_SUB; IN_SUBRING_1;
      ROOT_OF_UNITY_IN_RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN `z = ring_1(l:B ring)` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`ring_of_integers l:B ring`; `Q:B->bool`; `p:num`]
      ROOTS_OF_UNITY_EQ_MOD_IDEAL) THEN
    ASM_SIMP_TAC[RING_OF_INTEGERS; INTEGRAL_DOMAIN_RING_OF_INTEGERS;
                 IN_SUBRING_1; RING_POW_ONE; ROOT_OF_UNITY_IN_RING_OF_INTEGERS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_LID]);;
