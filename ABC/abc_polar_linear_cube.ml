(* ========================================================================= *)
(* Lowering and raising operators on functions on the Boolean cube (the      *)
(* finite subsets s of a finite index set II): abc_polar_cube_lower r i and  *)
(* abc_polar_cube_raise r i, and their column-weighted combinations          *)
(* abc_polar_cube_down r II A j and abc_polar_cube_up r II A j for an        *)
(* integer matrix A.                                                         *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The values lie in the additive group of a ring r:R ring: a cube         *)
(*   function is v:(A->bool)->R, the integer multiple z . x is               *)
(*   ring_mul r (ring_of_int r z) x. The uses take r = real_ring (the        *)
(*   Laplacian), polynomial rings (the recurrence), or work coefficientwise  *)
(*   (ABC/abc_polar_linear_potential.ml).                                    *)
(* - The index set is a finite set II:A->bool (I is a HOL constant); the     *)
(*   cube is the set of s SUBSET II. Cube functions are relevant on          *)
(*   s SUBSET II only: abc_polar_cube_pure r II d v quantifies over          *)
(*   s SUBSET II, and equalities of cube functions are stated pointwise for  *)
(*   s SUBSET II. The single-coordinate operators abc_polar_cube_lower and   *)
(*   abc_polar_cube_raise do not depend on II; abc_polar_cube_down and       *)
(*   abc_polar_cube_up take II as an argument (the range of the sum).        *)
(* - Lemmas that compute with ring operations on values of v carry the       *)
(*   hypothesis that v takes values in ring_carrier r on the subsets of II,  *)
(*   and FINITE II.                                                          *)
(* - ABC_POLAR_CUBE_MAP_DOWN is stated for additive maps f between rings,    *)
(*   given as group_homomorphism of the additive groups.                     *)
(* - ABC_POLAR_CUBE_DOWN_UP combines the integer multiples                   *)
(*   A i l . A i j . (+/-1) into one ring_of_int of their product.           *)
(* - Lemmas: ABC_POLAR_CUBE_HOM_RING_SUM, _HOM_ZMUL, _HOM_LOWER              *)
(*   (additive maps), _LOWER_IN, _RAISE_IN, _LOWER_LOWER_IN                  *)
(*   (carriers), _RING_MUL_LCOMM, _LOWER_SUM, _RAISE_SUM, _DOWN_SUM          *)
(*   (linearity over finite sums) and _DOWN_DOWN.                            *)
(* Priority: num.                                                            *)
(* ========================================================================= *)
(* Pruned for this repository: 31 of the 37 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Functions supported in one layer of the cube.                             *)
(* ------------------------------------------------------------------------- *)

let abc_polar_cube_pure = new_definition
 `abc_polar_cube_pure (r:R ring) (II:A->bool) (d:num) (v:(A->bool)->R) <=>
        !s. s SUBSET II /\ ~(CARD s = d) ==> v s = ring_0 r`;;

(* ------------------------------------------------------------------------- *)
(* Lowering and raising in one coordinate.                                   *)
(* ------------------------------------------------------------------------- *)

let abc_polar_cube_lower = new_definition
 `abc_polar_cube_lower (r:R ring) (i:A) (v:(A->bool)->R) =
        \s. if i IN s then ring_0 r else v (i INSERT s)`;;

let abc_polar_cube_raise = new_definition
 `abc_polar_cube_raise (r:R ring) (i:A) (v:(A->bool)->R) =
        \s. if i IN s then v (s DELETE i) else ring_0 r`;;

let ABC_POLAR_CUBE_LOWER_APPLY = prove
 (`!(r:R ring) (i:A) v s.
        abc_polar_cube_lower r i v s =
        if i IN s then ring_0 r else v (i INSERT s)`,
  REWRITE_TAC[abc_polar_cube_lower]);;

let ABC_POLAR_CUBE_LOWER_COMM = prove
 (`!(r:R ring) (i:A) k v.
        abc_polar_cube_lower r i (abc_polar_cube_lower r k v) =
        abc_polar_cube_lower r k (abc_polar_cube_lower r i v)`,
  ASM_SMT_TAC[FUN_EQ_THM; abc_polar_cube_lower; INSERT_COMM]);;

let ABC_POLAR_CUBE_LOWER_RAISE_COMM = prove
 (`!(r:R ring) (i:A) k v.
        ~(i = k)
        ==> abc_polar_cube_lower r i (abc_polar_cube_raise r k v) =
            abc_polar_cube_raise r k (abc_polar_cube_lower r i v)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; abc_polar_cube_lower; abc_polar_cube_raise] THEN
  X_GEN_TAC `s:A->bool` THEN REWRITE_TAC[IN_INSERT; IN_DELETE] THEN
  ASM_CASES_TAC `(i:A) IN s` THEN ASM_CASES_TAC `(k:A) IN s` THEN
  ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN ASM SET_TAC[]);;

let ABC_POLAR_CUBE_COMMUTATOR = prove
 (`!(r:R ring) (i:A) v s.
        v s IN ring_carrier r
        ==> ring_sub r
              (abc_polar_cube_lower r i (abc_polar_cube_raise r i v) s)
              (abc_polar_cube_raise r i (abc_polar_cube_lower r i v) s) =
            ring_mul r (ring_of_int r (if i IN s then --(&1) else &1)) (v s)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[abc_polar_cube_lower; abc_polar_cube_raise; IN_INSERT; IN_DELETE] THEN
  ASM_CASES_TAC `(i:A) IN s` THEN
  ASM_REWRITE_TAC[RING_OF_INT_NEG; RING_OF_INT_1] THEN
  ASM_SIMP_TAC[INSERT_DELETE; DELETE_INSERT; SET_RULE `~((i:A) IN s) ==> s DELETE i = s`;
               RING_SUB_LZERO; RING_SUB_RZERO; RING_MUL_LNEG; RING_MUL_LID; RING_1]);;

(* ------------------------------------------------------------------------- *)
(* Column-weighted lowering and raising.                                     *)
(* ------------------------------------------------------------------------- *)

let abc_polar_cube_down = new_definition
 `abc_polar_cube_down (r:R ring) (II:A->bool) (A:A->B->int) (j:B)
                      (v:(A->bool)->R) =
        \s. ring_sum r II
              (\i. ring_mul r (ring_of_int r (A i j))
                              (abc_polar_cube_lower r i v s))`;;

let abc_polar_cube_up = new_definition
 `abc_polar_cube_up (r:R ring) (II:A->bool) (A:A->B->int) (j:B)
                    (v:(A->bool)->R) =
        \s. ring_sum r II
              (\i. ring_mul r (ring_of_int r (A i j))
                              (abc_polar_cube_raise r i v s))`;;

let ABC_POLAR_CUBE_DOWN_APPLY = prove
 (`!(r:R ring) (II:A->bool) (A:A->B->int) j v.
        abc_polar_cube_down r II A j v =
        \s. ring_sum r II
              (\i. ring_mul r (ring_of_int r (A i j))
                              (abc_polar_cube_lower r i v s))`,
  REWRITE_TAC[abc_polar_cube_down]);;

let ABC_POLAR_CUBE_UP_APPLY = prove
 (`!(r:R ring) (II:A->bool) (A:A->B->int) j v.
        abc_polar_cube_up r II A j v =
        \s. ring_sum r II
              (\i. ring_mul r (ring_of_int r (A i j))
                              (abc_polar_cube_raise r i v s))`,
  REWRITE_TAC[abc_polar_cube_up]);;

let ABC_POLAR_CUBE_DOWN_IN_CARRIER = prove
 (`!(r:R ring) (II:A->bool) (A:A->B->int) j v s.
        abc_polar_cube_down r II A j v s IN ring_carrier r`,
  REWRITE_TAC[abc_polar_cube_down; RING_SUM]);;

let ABC_POLAR_CUBE_HOM_RING_SUM = prove
 (`!(r:R ring) (r':S ring) (f:R->S).
        group_homomorphism (ring_additive_group r,ring_additive_group r') f
        ==> !(s:K->bool) g.
              FINITE s /\ (!i. i IN s ==> g i IN ring_carrier r)
              ==> f(ring_sum r s g) = ring_sum r' s (\i. f(g i))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`s:K->bool`,`s:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[RING_SUM_CLAUSES; FORALL_IN_INSERT] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[group_homomorphism; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN STRIP_TAC THEN
  SUBGOAL_THEN `(f:R->S)((g:K->R) x) IN ring_carrier r'`
   (fun th -> REWRITE_TAC[th]) THENL
   [UNDISCH_TAC `group_homomorphism (ring_additive_group(r:R ring),
                                     ring_additive_group(r':S ring)) (f:R->S)` THEN
    ASM_SIMP_TAC[group_homomorphism; RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  ASM_SMT_TAC[GROUP_HOMOMORPHISM_MUL; RING_ADDITIVE_GROUP; RING_SUM]);;

let ABC_POLAR_CUBE_HOM_ZMUL = prove
 (`!(r:R ring) (r':S ring) (f:R->S) z x.
        group_homomorphism (ring_additive_group r,ring_additive_group r') f /\
        x IN ring_carrier r
        ==> f(ring_mul r (ring_of_int r z) x) =
            ring_mul r' (ring_of_int r' z) (f x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(f:R->S) x IN ring_carrier r'` ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism (ring_additive_group(r:R ring),
                                     ring_additive_group(r':S ring)) (f:R->S)` THEN
    ASM_SIMP_TAC[group_homomorphism; RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  ASM_SMT_TAC[GROUP_ZPOW_RING_ADDITIVE_GROUP; GROUP_HOMOMORPHISM_ZPOW;
    RING_ADDITIVE_GROUP]);;

let ABC_POLAR_CUBE_HOM_LOWER = prove
 (`!(r:R ring) (r':S ring) (f:R->S) (i:A) (v:(A->bool)->R) s.
        group_homomorphism (ring_additive_group r,ring_additive_group r') f
        ==> f(abc_polar_cube_lower r i v s) =
            abc_polar_cube_lower r' i (\t. f(v t)) s`,
  ASM_SMT_TAC[abc_polar_cube_lower; group_homomorphism; RING_ADDITIVE_GROUP]);;

let ABC_POLAR_CUBE_LOWER_IN = prove
 (`!(r:R ring) (II:A->bool) i v s.
        (!t. t SUBSET II ==> v t IN ring_carrier r) /\ i IN II /\ s SUBSET II
        ==> abc_polar_cube_lower r i v s IN ring_carrier r`,
  ASM_SMT_TAC[abc_polar_cube_lower; RING_0]);;

let ABC_POLAR_CUBE_RAISE_IN = prove
 (`!(r:R ring) (II:A->bool) i v s.
        (!t. t SUBSET II ==> v t IN ring_carrier r) /\ s SUBSET II
        ==> abc_polar_cube_raise r i v s IN ring_carrier r`,
  ASM_SMT_TAC[abc_polar_cube_raise; RING_0]);;

let ABC_POLAR_CUBE_MAP_DOWN = prove
 (`!(r:R ring) (r':S ring) (II:A->bool) (A:A->B->int) j v (f:R->S) s.
        FINITE II /\
        group_homomorphism (ring_additive_group r,ring_additive_group r') f /\
        (!t. t SUBSET II ==> v t IN ring_carrier r) /\
        s SUBSET II
        ==> f(abc_polar_cube_down r II A j v s) =
            abc_polar_cube_down r' II A j (\t. f(v t)) s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_polar_cube_down] THEN
  FIRST_ASSUM(fun th -> W(MP_TAC o PART_MATCH (lhand o rand)
    (MATCH_MP ABC_POLAR_CUBE_HOM_RING_SUM th) o lhand o snd)) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_MUL; RING_OF_INT; ABC_POLAR_CUBE_LOWER_IN];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN
  X_GEN_TAC `i:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `abc_polar_cube_lower (r:R ring) (i:A) (v:(A->bool)->R) s IN ring_carrier r`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_POLAR_CUBE_LOWER_IN];
    ASM_SIMP_TAC[ABC_POLAR_CUBE_HOM_ZMUL; ABC_POLAR_CUBE_HOM_LOWER]]);;

let ABC_POLAR_CUBE_DOWN_CONGR = prove
 (`!(r:R ring) (II:A->bool) (A:A->B->int) j s v w.
        FINITE II /\ s SUBSET II /\
        (!t. t SUBSET II /\ CARD t = CARD s + 1 ==> v t = w t)
        ==> abc_polar_cube_down r II A j v s =
            abc_polar_cube_down r II A j w s`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[abc_polar_cube_down; abc_polar_cube_lower] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN ASM_SMT_TAC[CARD_CLAUSES; FINITE_SUBSET]);;

let ABC_POLAR_CUBE_DOWN_ZERO = prove
 (`!(r:R ring) (II:A->bool) (A:A->B->int) j s v.
        FINITE II /\ s SUBSET II /\
        (!t. t SUBSET II /\ CARD t = CARD s + 1 ==> v t = ring_0 r)
        ==> abc_polar_cube_down r II A j v s = ring_0 r`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[abc_polar_cube_down; abc_polar_cube_lower] THEN
  MATCH_MP_TAC RING_SUM_EQ_0 THEN ASM_SMT_TAC[RING_MUL_RZERO; RING_OF_INT; CARD_CLAUSES;
    FINITE_SUBSET]);;

let ABC_POLAR_CUBE_PURE_DOWN = prove
 (`!(r:R ring) (II:A->bool) (A:A->B->int) j d v.
        FINITE II /\ abc_polar_cube_pure r II (d + 1) v
        ==> abc_polar_cube_pure r II d (abc_polar_cube_down r II A j v)`,
  ASM_SMT_TAC[abc_polar_cube_pure; ABC_POLAR_CUBE_DOWN_ZERO]);;

let ABC_POLAR_CUBE_PURE_UP = prove
 (`!(r:R ring) (II:A->bool) (A:A->B->int) j d v.
        FINITE II /\ abc_polar_cube_pure r II d v
        ==> abc_polar_cube_pure r II (d + 1) (abc_polar_cube_up r II A j v)`,
  REWRITE_TAC[abc_polar_cube_pure; abc_polar_cube_up; abc_polar_cube_raise] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `i:A` THEN STRIP_TAC THEN BETA_TAC THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO; RING_OF_INT] THEN
  SUBGOAL_THEN `(v:(A->bool)->R) (s DELETE i) = ring_0 r` SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[CARD_DELETE; CARD_EQ_0; FINITE_SUBSET];
    SIMP_TAC[RING_MUL_RZERO; RING_OF_INT]]);;

let ABC_POLAR_CUBE_RING_MUL_LCOMM = prove
 (`!(r:R ring) a b x.
        a IN ring_carrier r /\ b IN ring_carrier r /\ x IN ring_carrier r
        ==> ring_mul r a (ring_mul r b x) = ring_mul r b (ring_mul r a x)`,
  RING_TAC);;

let ABC_POLAR_CUBE_LOWER_SUM = prove
 (`!(r:R ring) (k:A) (K:X->bool) c (w:X->(A->bool)->R) s.
        abc_polar_cube_lower r k
          (\t. ring_sum r K (\x. ring_mul r (ring_of_int r (c x)) (w x t))) s =
        ring_sum r K (\x. ring_mul r (ring_of_int r (c x))
                                     (abc_polar_cube_lower r k (w x) s))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_polar_cube_lower] THEN
  COND_CASES_TAC THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_OF_INT; RING_SUM_0]);;

let ABC_POLAR_CUBE_RAISE_SUM = prove
 (`!(r:R ring) (k:A) (K:X->bool) c (w:X->(A->bool)->R) s.
        abc_polar_cube_raise r k
          (\t. ring_sum r K (\x. ring_mul r (ring_of_int r (c x)) (w x t))) s =
        ring_sum r K (\x. ring_mul r (ring_of_int r (c x))
                                     (abc_polar_cube_raise r k (w x) s))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_polar_cube_raise] THEN
  COND_CASES_TAC THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_OF_INT; RING_SUM_0]);;

let ABC_POLAR_CUBE_DOWN_SUM = prove
 (`!(r:R ring) (II:A->bool) (A:A->B->int) j (K:X->bool) c
    (w:X->(A->bool)->R) s.
        FINITE II /\ FINITE K /\
        (!x t. x IN K /\ t SUBSET II ==> w x t IN ring_carrier r) /\
        s SUBSET II
        ==> abc_polar_cube_down r II A j
              (\t. ring_sum r K (\x. ring_mul r (ring_of_int r (c x)) (w x t)))
              s =
            ring_sum r K (\x. ring_mul r (ring_of_int r (c x))
                                         (abc_polar_cube_down r II A j (w x) s))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_polar_cube_down; ABC_POLAR_CUBE_LOWER_SUM] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r II
      (\k. ring_sum r K
             (\x. ring_mul r (ring_of_int r ((A:A->B->int) k j))
                    (ring_mul r (ring_of_int r (c x))
                       (abc_polar_cube_lower r k ((w:X->(A->bool)->R) x) s))))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; RING_SUM_LMUL; RING_OF_INT; RING_MUL;
      ABC_POLAR_CUBE_LOWER_IN];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
  ASM_SMT_TAC[RING_OF_INT; RING_MUL; RING_SUM_EQ; ABC_POLAR_CUBE_RING_MUL_LCOMM;
    RING_SUM_LMUL; ABC_POLAR_CUBE_LOWER_IN]);;

let ABC_POLAR_CUBE_LOWER_LOWER_IN = prove
 (`!(r:R ring) (II:A->bool) i k v s.
        (!t. t SUBSET II ==> v t IN ring_carrier r) /\ i IN II /\ k IN II /\
        s SUBSET II
        ==> abc_polar_cube_lower r i (abc_polar_cube_lower r k v) s IN
            ring_carrier r`,
  ASM_SMT_TAC[ABC_POLAR_CUBE_LOWER_IN]);;

let ABC_POLAR_CUBE_DOWN_DOWN = prove
 (`!(r:R ring) (II:A->bool) (A:A->B->int) j l v s.
        FINITE II /\ (!t. t SUBSET II ==> v t IN ring_carrier r) /\
        s SUBSET II
        ==> abc_polar_cube_down r II A j (abc_polar_cube_down r II A l v) s =
            ring_sum r II
             (\k. ring_sum r II
                    (\i. ring_mul r (ring_of_int r (A k l))
                           (ring_mul r (ring_of_int r (A i j))
                              (abc_polar_cube_lower r i
                                 (abc_polar_cube_lower r k v) s))))`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV)
   [ABC_POLAR_CUBE_DOWN_APPLY] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABC_POLAR_CUBE_DOWN_SUM o lhand o snd) THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[ETA_AX] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[ABC_POLAR_CUBE_LOWER_IN];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:A` THEN DISCH_TAC THEN
  BETA_TAC THEN REWRITE_TAC[abc_polar_cube_down] THEN
  ASM_SMT_TAC[RING_SUM_LMUL; RING_OF_INT; RING_MUL; ABC_POLAR_CUBE_LOWER_LOWER_IN]);;

let ABC_POLAR_CUBE_DOWN_COMM = prove
 (`!(r:R ring) (II:A->bool) (A:A->B->int) j l v s.
        FINITE II /\ (!t. t SUBSET II ==> v t IN ring_carrier r) /\
        s SUBSET II
        ==> abc_polar_cube_down r II A j (abc_polar_cube_down r II A l v) s =
            abc_polar_cube_down r II A l (abc_polar_cube_down r II A j v) s`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ABC_POLAR_CUBE_DOWN_DOWN] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_MUL; RING_OF_INT; ABC_POLAR_CUBE_LOWER_LOWER_IN];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN BETA_TAC THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o RAND_CONV o RATOR_CONV)
   [ABC_POLAR_CUBE_LOWER_COMM] THEN
  ASM_SMT_TAC[ABC_POLAR_CUBE_RING_MUL_LCOMM; RING_OF_INT; ABC_POLAR_CUBE_LOWER_LOWER_IN]);;

let ABC_POLAR_CUBE_DOWN_RAISE = prove
 (`!(r:R ring) (II:A->bool) (A:A->B->int) j i v s.
        FINITE II /\ i IN II /\ (!t. t SUBSET II ==> v t IN ring_carrier r) /\
        s SUBSET II
        ==> ring_sub r
              (abc_polar_cube_down r II A j (abc_polar_cube_raise r i v) s)
              (abc_polar_cube_raise r i (abc_polar_cube_down r II A j v) s) =
            ring_mul r
              (ring_of_int r (A i j * (if i IN s then --(&1) else &1)))
              (v s)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ABC_POLAR_CUBE_RAISE_SUM; ETA_AX;
    abc_polar_cube_down] THEN
  SUBGOAL_THEN
   `!k. k IN II
        ==> abc_polar_cube_lower r k (abc_polar_cube_raise r (i:A) v) s IN
            ring_carrier r /\
            abc_polar_cube_raise r i (abc_polar_cube_lower r k (v:(A->bool)->R)) s IN
            ring_carrier r`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_POLAR_CUBE_LOWER_IN; ABC_POLAR_CUBE_RAISE_IN];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_SUB o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_OF_INT]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r II
      (\k. if k = i
           then ring_mul r
                  (ring_of_int r ((A:A->B->int) i j *
                                  (if (i:A) IN s then --(&1) else &1)))
                  ((v:(A->bool)->R) s)
           else ring_0 r)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:A` THEN DISCH_TAC THEN
    BETA_TAC THEN COND_CASES_TAC THENL
     [ASM_SMT_TAC[RING_SUB_LDISTRIB; RING_OF_INT; ABC_POLAR_CUBE_COMMUTATOR;
       RING_OF_INT_MUL; RING_MUL_ASSOC];
      ASM_SIMP_TAC[ABC_POLAR_CUBE_LOWER_RAISE_COMM] THEN
      ASM_SMT_TAC[RING_SUB_REFL; RING_MUL; RING_OF_INT]];
    REWRITE_TAC[RING_SUM_DELTA] THEN ASM_SMT_TAC[RING_MUL; RING_OF_INT]]);;

let ABC_POLAR_CUBE_DOWN_UP = prove
 (`!(r:R ring) (II:A->bool) (A:A->B->int) j l v s.
        FINITE II /\ (!t. t SUBSET II ==> v t IN ring_carrier r) /\
        s SUBSET II
        ==> ring_sub r
              (abc_polar_cube_down r II A j (abc_polar_cube_up r II A l v) s)
              (abc_polar_cube_up r II A l (abc_polar_cube_down r II A j v) s) =
            ring_sum r II
              (\i. ring_mul r
                     (ring_of_int r
                        (A i l * A i j * (if i IN s then --(&1) else &1)))
                     (v s))`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RATOR_CONV o RAND_CONV)
   [ABC_POLAR_CUBE_UP_APPLY] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABC_POLAR_CUBE_DOWN_SUM o
    lhand o lhand o snd) THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[ETA_AX] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[ABC_POLAR_CUBE_RAISE_IN];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[abc_polar_cube_up] THEN
  ASM_SMT_TAC[ABC_POLAR_CUBE_DOWN_IN_CARRIER; ABC_POLAR_CUBE_RAISE_IN; RING_SUM_SUB;
    RING_MUL; RING_OF_INT; RING_SUM_EQ; RING_SUB_LDISTRIB; ABC_POLAR_CUBE_DOWN_RAISE;
    RING_OF_INT_MUL; RING_MUL_ASSOC]);;
