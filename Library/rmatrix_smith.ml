(* ========================================================================= *)
(* Matrices over index sets that are invertible over a subring: the inverse, *)
(* the permutation matrix of a transposition, and the determinant test over  *)
(* the valuation ring of a nonarchimedean absolute value.                    *)
(*                                                                           *)
(* Matrices are those of Library/rmatrix.ml, functions on index sets. The    *)
(* matrices with entries in a subring h of a commutative ring r are          *)
(* rmatrix (subring_generated r h) s t, and the group of matrices invertible *)
(* over h is                                                                 *)
(*                                                                           *)
(*   group_carrier (rmatrix_general_linear_group (subring_generated r h) s)  *)
(*                                                                           *)
(* written GL_s(h) in these comments. Its members are matrices over r.       *)
(*                                                                           *)
(*   RMATRIX_GL_SUBRING_INV: the inverse rmatrix_inv r s a, taken in the big *)
(*       ring, of a member a of GL_s(h) is a member of GL_s(h).              *)
(*   rmatrix_swap r s p q         the permutation matrix of swap(p,q);       *)
(*       multiplying by it on the left or on the right exchanges the rows or *)
(*       the columns p and q (RMATRIX_SWAP_MUL_COMPONENT,                    *)
(*       RMATRIX_MUL_SWAP_COMPONENT), and its square is 1                    *)
(*       (RMATRIX_SWAP_MUL_SWAP).                                            *)
(*   IN_RMATRIX_GL_NONARCHIMEDEAN_INTEGERS: over a field with a              *)
(*       nonarchimedean absolute value v, a matrix lies in GL_s of the       *)
(*       valuation ring iff its entries have v <= 1 and its determinant has  *)
(*       v = 1.                                                              *)
(* ========================================================================= *)
(* Pruned for this repository: 13 of the 59 theorems of this file are kept.  *)

needs "Library/rmatrix.ml";;

(* The statements are written for these priorities of the overloaded         *)
(* arithmetic symbols: natural numbers first, then reals, then integers.     *)

prioritize_int();; prioritize_real();; prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Invertible matrices over a subring: the group                             *)
(* rmatrix_general_linear_group (subring_generated r h) s inside the         *)
(* matrices over r.                                                          *)
(* ------------------------------------------------------------------------- *)

let RMATRIX_GL_SUBRING_INV = prove
 (`!(r:A ring) h (s:K->bool) a.
        h subring_of r /\ FINITE s /\
        a IN group_carrier
              (rmatrix_general_linear_group (subring_generated r h) s)
        ==> rmatrix_inv r s a IN
            group_carrier
             (rmatrix_general_linear_group (subring_generated r h) s)`,
  ASM_SMT_TAC[GROUP_INV; RMATRIX_GENERAL_LINEAR_GROUP;
    RMATRIX_INV_SUBRING_GENERATED; IN_RMATRIX_GENERAL_LINEAR_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* The permutation matrix of a transposition.                                *)
(* ------------------------------------------------------------------------- *)

let rmatrix_swap = new_definition
 `rmatrix_swap (r:A ring) (s:K->bool) p q =
        RESTRICTION s (\i. RESTRICTION s
          (\j. if j = swap(p,q) i then ring_1 r else ring_0 r))`;;

let RMATRIX_SWAP = prove
 (`!(r:A ring) (s:K->bool) p q. rmatrix_swap r s p q IN rmatrix r s s`,
  REWRITE_TAC[rmatrix_swap; RMATRIX_RESTRICTION] THEN
  MESON_TAC[RING_0; RING_1]);;

let RMATRIX_SWAP_COMPONENT = prove
 (`!(r:A ring) (s:K->bool) p q i j.
        i IN s /\ j IN s
        ==> rmatrix_swap r s p q i j =
            if j = swap(p,q) i then ring_1 r else ring_0 r`,
  SIMP_TAC[rmatrix_swap; RESTRICTION]);;

let SWAP_IN_SET = prove
 (`!(s:K->bool) p q i. p IN s /\ q IN s /\ i IN s ==> swap(p,q) i IN s`,
  REWRITE_TAC[swap] THEN MESON_TAC[]);;

let RMATRIX_SWAP_MUL_COMPONENT = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) p q y i j.
        p IN s /\ q IN s /\ y IN rmatrix r s t /\ i IN s /\ j IN t
        ==> rmatrix_mul r s s t (rmatrix_swap r s p q) y i j =
            y (swap(p,q) i) j`,
  REPEAT STRIP_TAC THEN RMATRIX_ENTRIES_TAC THEN
  ASM_SIMP_TAC[RMATRIX_MUL_COMPONENT] THEN
  SUBGOAL_THEN
   `ring_sum r (s:K->bool)
      (\k. ring_mul r (rmatrix_swap r s p q i k) ((y:K->L->A) k j)) =
    ring_sum r s (\k. if k = swap(p,q) i then y (swap(p,q) i) j
                      else ring_0 r)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; RMATRIX_SWAP_COMPONENT; RING_MUL_LID;
     RING_MUL_LZERO];
    REWRITE_TAC[RING_SUM_DELTA] THEN
    ASM_MESON_TAC[SWAP_IN_SET]]);;

let RMATRIX_MUL_SWAP_COMPONENT = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) p q y i j.
        p IN s /\ q IN s /\ y IN rmatrix r t s /\ i IN t /\ j IN s
        ==> rmatrix_mul r t s s y (rmatrix_swap r s p q) i j =
            y i (swap(p,q) j)`,
  REPEAT STRIP_TAC THEN RMATRIX_ENTRIES_TAC THEN
  ASM_SIMP_TAC[RMATRIX_MUL_COMPONENT] THEN
  SUBGOAL_THEN
   `ring_sum r (s:K->bool)
      (\k. ring_mul r ((y:L->K->A) i k) (rmatrix_swap r s p q k j)) =
    ring_sum r s (\k. if k = swap(p,q) j then y i (swap(p,q) j)
                      else ring_0 r)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:K` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RMATRIX_SWAP_COMPONENT] THEN
    SUBGOAL_THEN `j = swap(p:K,q) k <=> k = swap(p,q) j` SUBST1_TAC THENL
     [REWRITE_TAC[swap] THEN MESON_TAC[]; ALL_TAC] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO] THEN
    MATCH_MP_TAC RING_MUL_RID THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_MESON_TAC[SWAP_IN_SET];
    REWRITE_TAC[RING_SUM_DELTA] THEN
    ASM_MESON_TAC[SWAP_IN_SET]]);;

let RMATRIX_SWAP_MUL_SWAP = prove
 (`!(r:A ring) (s:K->bool) p q.
        p IN s /\ q IN s
        ==> rmatrix_mul r s s s (rmatrix_swap r s p q)
                                (rmatrix_swap r s p q) = rmatrix_1 r s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RMATRIX_EQ THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `s:K->bool`; `s:K->bool`] THEN
  ASM_SMT_TAC[RMATRIX_MUL; RMATRIX_1; RMATRIX_SWAP_MUL_COMPONENT; RMATRIX_SWAP;
    RMATRIX_SWAP_COMPONENT; RMATRIX_1_COMPONENT; swap]);;

(* ------------------------------------------------------------------------- *)
(* Products with diagonal matrices.                                          *)
(* ------------------------------------------------------------------------- *)

let RMATRIX_MUL_DIAGONAL_ENTRY = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) a d i j.
        a IN rmatrix r s t /\ (!k. k IN t ==> d k IN ring_carrier r) /\
        i IN s /\ j IN t
        ==> rmatrix_mul r s t t a (rmatrix_diagonal r t d) i j =
            ring_mul r (a i j) (d j)`,
  REPEAT STRIP_TAC THEN RMATRIX_ENTRIES_TAC THEN
  ASM_SIMP_TAC[RMATRIX_MUL_COMPONENT] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r (t:L->bool)
      (\k. if k = j then ring_mul r ((a:K->L->A) i j) (d j)
           else ring_0 r)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:L` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RMATRIX_DIAGONAL_COMPONENT] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO];
    ASM_SIMP_TAC[RING_SUM_DELTA; RING_MUL]]);;

let RMATRIX_DIAGONAL_MUL_ENTRY = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) a d i j.
        a IN rmatrix r s t /\ (!k. k IN s ==> d k IN ring_carrier r) /\
        i IN s /\ j IN t
        ==> rmatrix_mul r s s t (rmatrix_diagonal r s d) a i j =
            ring_mul r (d i) (a i j)`,
  REPEAT STRIP_TAC THEN RMATRIX_ENTRIES_TAC THEN
  ASM_SIMP_TAC[RMATRIX_MUL_COMPONENT] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r (s:K->bool)
      (\k. if k = i then ring_mul r (d i) ((a:K->L->A) i j)
           else ring_0 r)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:K` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RMATRIX_DIAGONAL_COMPONENT] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_LZERO] THEN
    ASM_MESON_TAC[];
    ASM_SIMP_TAC[RING_SUM_DELTA; RING_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* The valuation ring of a nonarchimedean absolute value v on a field k (a   *)
(* real-valued function, as nonarchimedean_absolute_value k v of             *)
(* ANT/dedekind_absolute.ml, whose clauses are spelt out here), and the      *)
(* determinant test for matrices invertible over it.                         *)
(* ------------------------------------------------------------------------- *)

let NONARCHIMEDEAN_VALUE_BASICS = prove
 (`!(k:A ring) (v:A->real).
        field k /\
        (!x. x IN ring_carrier k
             ==> &0 <= v x /\ (v x = &0 <=> x = ring_0 k)) /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k
               ==> v(ring_mul k x y) = v x * v y)
        ==> v(ring_1 k) = &1 /\
            (!x. x IN ring_carrier k ==> v(ring_neg k x) = v x) /\
            (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
                 ==> v(ring_inv k x) = inv(v x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(v:A->real)(ring_1 k) = &1` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`ring_1 k:A`; `ring_1 k:A`]) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ring_1 k:A`) THEN
    SIMP_TAC[RING_1; RING_MUL_LID] THEN
    SUBGOAL_THEN `~(ring_1 k:A = ring_0 k)` ASSUME_TAC THENL
     [ASM_MESON_TAC[field]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_RING `x = x * x <=> x = &0 \/ x = &1`] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `(v:A->real)(ring_neg k (ring_1 k)) = &1` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL
       [`ring_neg k (ring_1 k):A`; `ring_neg k (ring_1 k):A`]) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `ring_neg k (ring_1 k):A`) THEN
      SIMP_TAC[RING_1; RING_NEG; RING_MUL_LNEG; RING_NEG_NEG;
        RING_MUL_LID] THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      DISCH_THEN(MP_TAC o MATCH_MP (REAL_RING
       `&1 = x * x ==> x = &1 \/ x = -- &1`)) THEN
      ASM_REAL_ARITH_TAC;
      ASM_SMT_TAC[RING_1; RING_NEG; RING_MUL_LNEG; RING_MUL_LID]];
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`x:A`; `ring_inv k x:A`]) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN
    ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV] THEN STRIP_TAC THEN
    UNDISCH_TAC `~((v:A->real) x = &0)` THEN CONV_TAC REAL_FIELD]);;

let SUBRING_OF_NONARCHIMEDEAN_INTEGERS = prove
 (`!(k:A ring) (v:A->real).
        field k /\
        (!x. x IN ring_carrier k
             ==> &0 <= v x /\ (v x = &0 <=> x = ring_0 k)) /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k
               ==> v(ring_mul k x y) = v x * v y) /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k
               ==> v(ring_add k x y) <= max (v x) (v y))
        ==> {x | x IN ring_carrier k /\ v x <= &1} subring_of k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NONARCHIMEDEAN_VALUE_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[subring_of; SUBSET; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[RING_0; RING_1; RING_NEG; RING_ADD; RING_MUL; REAL_LE_REFL] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_0];
    ASM_SMT_TAC[];
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[]]);;

let IN_RMATRIX_GL_NONARCHIMEDEAN_INTEGERS = prove
 (`!(k:A ring) (v:A->real) (s:K->bool) g.
        field k /\ FINITE s /\
        (!x. x IN ring_carrier k
             ==> &0 <= v x /\ (v x = &0 <=> x = ring_0 k)) /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k
               ==> v(ring_mul k x y) = v x * v y) /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k
               ==> v(ring_add k x y) <= max (v x) (v y))
        ==> (g IN group_carrier
                   (rmatrix_general_linear_group
                     (subring_generated k
                        {x | x IN ring_carrier k /\ v x <= &1}) s) <=>
             g IN rmatrix k s s /\
             (!i j. i IN s /\ j IN s ==> v(g i j) <= &1) /\
             v(ring_det k s g) = &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL SUBRING_OF_NONARCHIMEDEAN_INTEGERS) THEN
  MP_TAC(SPEC_ALL NONARCHIMEDEAN_VALUE_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `h = {x:A | x IN ring_carrier k /\ (v:A->real) x <= &1}` THEN
  DISCH_TAC THEN
  ASM_SIMP_TAC[IN_RMATRIX_GENERAL_LINEAR_GROUP; RMATRIX_SUBRING] THEN
  ASM_CASES_TAC `(g:K->K->A) IN rmatrix k s s` THEN ASM_REWRITE_TAC[] THEN
  RMATRIX_ENTRIES_TAC THEN
  SUBGOAL_THEN
   `(!i j. i IN s /\ j IN s ==> (g:K->K->A) i j IN h) <=>
    (!i j. i IN s /\ j IN s ==> (v:A->real)(g i j) <= &1)`
  SUBST1_TAC THENL
   [EXPAND_TAC "h" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `!i j. i IN s /\ j IN s ==> (v:A->real)((g:K->K->A) i j) <= &1` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_det (subring_generated k h) s (g:K->K->A) = ring_det k s g`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_DET_SUBRING_GENERATED THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "h" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED; FIELD_UNIT] THEN
  ABBREV_TAC `dt:A = ring_det k s (g:K->K->A)` THEN
  SUBGOAL_THEN `(dt:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "dt" THEN REWRITE_TAC[RING_DET]; ALL_TAC] THEN
  EXPAND_TAC "h" THEN ASM_SMT_TAC[RING_INV; REAL_INV_1_LE; REAL_INV_INV;
    REAL_INV_1]);;
