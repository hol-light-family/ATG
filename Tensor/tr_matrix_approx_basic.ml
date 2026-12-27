(* ========================================================================= *)
(* Elementary matrix-approximation lemmas: the calculus of                   *)
(* tr_matrix_approx_low_rank (rank bounds: monotone, zero, width, height,    *)
(* sums, products, submatrices, columns).                                    *)
(*                                                                           *)
(* Encoding (see Tensor/tr_matrix_approx_defs.ml).                           *)
(* - Matrices are those of Library/rmatrix.ml over index sets s:K->bool and  *)
(*   t:L->bool, with its operations: sum and product are rmatrix_add and     *)
(*   rmatrix_mul; the submatrix of a along f and g is                        *)
(*   rmatrix_reindex f g p q a, with f mapping p into s and g mapping q into *)
(*   t; the zero matrix is rmatrix_0; a finite sum is rmatrix_sum r s t k a  *)
(*   of Library/rmatrix_idempotent.ml, k the index set (finite) and          *)
(*   a:I->K->L->A the family.                                                *)
(* - That the entries of a matrix lie in the carrier is a hypothesis         *)
(*   a IN rmatrix r s t where the proof needs it. The predicate only looks   *)
(*   at the entries indexed by s and t (TR_MATRIX_APPROX_BASIC_LOW_RANK_EQ), *)
(*   so a matrix given by a lambda can be replaced by its restriction        *)
(*   RESTRICTION s (\i. RESTRICTION t (\j. a i j)).                          *)
(* - That an index set is finite is FINITE t where the proof needs it, and   *)
(*   the number of its elements is CARD t.                                   *)
(* - tr_matrix_approx_low_rank is the factorization of                       *)
(*   Tensor/tr_matrix_approx_defs.ml, which makes sense over any ring: the   *)
(*   lemmas need no field hypothesis.                                        *)
(* - Reindexing by a bijection is the submatrix by the inverse bijections:   *)
(*   it is covered by TR_MATRIX_APPROX_LOW_RANK_SUBMATRIX. Sums over a whole *)
(*   index set are covered by TR_MATRIX_APPROX_LOW_RANK_FINSET_SUM with k    *)
(*   the whole index set.                                                    *)
(* - The matrices are named a, b, c and the rank bounds rk, rk'.             *)
(* Priority: prioritize_real, mostly real bounds.                            *)
(* ========================================================================= *)
(* Pruned for this repository: 14 of the 69 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Library/rmatrix_idempotent.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "Tensor/lib_real_log.ml";;
needs "Tensor/tr_matrix_approx_defs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The predicate only depends on the entries indexed by s and t.             *)
(* ------------------------------------------------------------------------- *)

let TR_MATRIX_APPROX_BASIC_LOW_RANK_EQ = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) rk (a:K->L->A) b.
        (!i j. i IN s /\ j IN t ==> a i j = b i j)
        ==> (tr_matrix_approx_low_rank r s t rk a <=>
             tr_matrix_approx_low_rank r s t rk b)`,
  ASM_SIMP_TAC[tr_matrix_approx_low_rank]);;

let TR_MATRIX_APPROX_BASIC_LOW_RANK_CARRIER = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) rk (a:K->L->A) i j.
        tr_matrix_approx_low_rank r s t rk a /\ i IN s /\ j IN t
        ==> a i j IN ring_carrier r`,
  ASM_SMT_TAC[tr_matrix_approx_low_rank; RMATRIX_MUL_COMPONENT; RING_SUM]);;

(* ------------------------------------------------------------------------- *)
(* Rank bounds (tr_matrix_approx_low_rank).                                  *)
(* ------------------------------------------------------------------------- *)

(* Helpers: congruence of products, factorization through any finite set.    *)

let TR_MATRIX_APPROX_BASIC_RMATRIX_MUL_EQ = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) (u:M->bool) (a:K->L->A) a'
    (b:L->M->A) b'.
        (!i j. i IN s /\ j IN t ==> a i j = a' i j) /\
        (!i j. i IN t /\ j IN u ==> b i j = b' i j)
        ==> rmatrix_mul r s t u a b = rmatrix_mul r s t u a' b'`,
  REWRITE_TAC[rmatrix_mul; RMATRIX_RESTRICTION_EQ] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[]);;

let TR_MATRIX_APPROX_BASIC_LOW_RANK_FACTOR = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) (w:M->bool) rk (a:K->L->A) b c.
        FINITE w /\ &(CARD w) <= rk /\
        b IN rmatrix r s w /\ c IN rmatrix r w t /\
        (!i j. i IN s /\ j IN t ==> a i j = rmatrix_mul r s w t b c i j)
        ==> tr_matrix_approx_low_rank r s t rk a`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`w:M->bool`; `CARD(w:M->bool)`] HAS_SIZE_INDEX) THEN
  ASM_REWRITE_TAC[HAS_SIZE; EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:num->M` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[tr_matrix_approx_low_rank] THEN
  MAP_EVERY EXISTS_TAC
   [`CARD(w:M->bool)`;
    `RESTRICTION s (\i. RESTRICTION {k | k < CARD(w:M->bool)}
       (\k. (b:K->M->A) i (f k)))`;
    `RESTRICTION {k | k < CARD(w:M->bool)}
       (\k. RESTRICTION t (\j. (c:M->L->A) (f k) j))`] THEN
  ASM_REWRITE_TAC[RMATRIX_RESTRICTION; IN_ELIM_THM] THEN
  RMATRIX_ENTRIES_TAC THEN ASM_SIMP_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RMATRIX_MUL_COMPONENT] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r (IMAGE (f:num->M) {k | k < CARD(w:M->bool)})
      (\l. ring_mul r ((b:K->M->A) i l) ((c:M->L->A) l j))` THEN
  CONJ_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_SMT_TAC[IN_IMAGE];
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[];
                    DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN
    ASM_SIMP_TAC[RESTRICTION; o_THM]]);;

let TR_MATRIX_APPROX_LOW_RANK_MONO = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) rk rk' (a:K->L->A).
        tr_matrix_approx_low_rank r s t rk a /\ rk <= rk'
        ==> tr_matrix_approx_low_rank r s t rk' a`,
  REWRITE_TAC[tr_matrix_approx_low_rank] THEN SMT_TAC[]);;

let TR_MATRIX_APPROX_LOW_RANK_ZERO = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool).
        tr_matrix_approx_low_rank r s t (&0) (rmatrix_0 r s t)`,
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC(INST_TYPE [`:num`,`:M`] TR_MATRIX_APPROX_BASIC_LOW_RANK_FACTOR) THEN
  MAP_EVERY EXISTS_TAC
   [`{}:num->bool`; `rmatrix_0 (r:A ring) (s:K->bool) ({}:num->bool)`;
    `rmatrix_0 (r:A ring) ({}:num->bool) (t:L->bool)`] THEN
  SIMP_TAC[FINITE_EMPTY; CARD_CLAUSES; REAL_LE_REFL; RMATRIX_0; RMATRIX_0_COMPONENT;
    RMATRIX_MUL_COMPONENT; RING_SUM_CLAUSES]);;

let TR_MATRIX_APPROX_LOW_RANK_WIDTH = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) (a:K->L->A).
        FINITE t /\ a IN rmatrix r s t
        ==> tr_matrix_approx_low_rank r s t (&(CARD t)) a`,
  ASM_SMT_TAC[TR_MATRIX_APPROX_BASIC_LOW_RANK_FACTOR; RMATRIX_1;
    RMATRIX_MUL_RID]);;

let TR_MATRIX_APPROX_LOW_RANK_HEIGHT = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) (a:K->L->A).
        FINITE s /\ a IN rmatrix r s t
        ==> tr_matrix_approx_low_rank r s t (&(CARD s)) a`,
  ASM_SMT_TAC[TR_MATRIX_APPROX_BASIC_LOW_RANK_FACTOR; RMATRIX_1;
    RMATRIX_MUL_LID]);;

let TR_MATRIX_APPROX_LOW_RANK_ADD = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) rk rk' (a:K->L->A) b.
        tr_matrix_approx_low_rank r s t rk a /\
        tr_matrix_approx_low_rank r s t rk' b
        ==> tr_matrix_approx_low_rank r s t (rk + rk') (rmatrix_add r s t a b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_matrix_approx_low_rank] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `d1:num` (X_CHOOSE_THEN `b1:K->num->A`
     (X_CHOOSE_THEN `c1:num->L->A` STRIP_ASSUME_TAC)))
   (X_CHOOSE_THEN `d2:num` (X_CHOOSE_THEN `b2:K->num->A`
     (X_CHOOSE_THEN `c2:num->L->A` STRIP_ASSUME_TAC)))) THEN
  MAP_EVERY EXISTS_TAC
   [`d1 + d2:num`;
    `RESTRICTION s (\i. RESTRICTION {k | k < d1 + d2}
       (\k. if k < d1 then (b1:K->num->A) i k else (b2:K->num->A) i (k - d1)))`;
    `RESTRICTION {k | k < d1 + d2} (\k. RESTRICTION t
       (\j. if k < d1 then (c1:num->L->A) k j else (c2:num->L->A) (k - d1) j))`] THEN
  RMATRIX_ENTRIES_TAC THEN
  ASM_SIMP_TAC[RMATRIX_RESTRICTION; IN_ELIM_THM; GSYM REAL_OF_NUM_ADD;
               REAL_LE_ADD2] THEN
  REPEAT CONJ_TAC THENL [ASM_SMT_TAC[]; ASM_SMT_TAC[]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RMATRIX_ADD_COMPONENT; RMATRIX_MUL_COMPONENT;
               RING_SUM_NUMSEG_LT_ADD] THEN
  BINOP_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM; ARITH_RULE `(k:num) < d1 ==> k < d1 + d2`;
               LT_ADD_LCANCEL; ARITH_RULE `~(d1 + k < d1:num)`; ADD_SUB2]);;

let TR_MATRIX_APPROX_LOW_RANK_MUL_RIGHT = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) (u:M->bool) rk
    (a:K->L->A) (b:L->M->A).
        FINITE t /\ b IN rmatrix r t u /\
        tr_matrix_approx_low_rank r s t rk a
        ==> tr_matrix_approx_low_rank r s u rk (rmatrix_mul r s t u a b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_matrix_approx_low_rank] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `d:num` (X_CHOOSE_THEN `x:K->num->A`
     (X_CHOOSE_THEN `y:num->L->A` STRIP_ASSUME_TAC))))) THEN
  MAP_EVERY EXISTS_TAC
   [`d:num`; `x:K->num->A`;
    `rmatrix_mul r {k | k < d} t u (y:num->L->A) (b:L->M->A)`] THEN
  ASM_REWRITE_TAC[RMATRIX_MUL] THEN
  SUBGOAL_THEN
   `rmatrix_mul r s t u (a:K->L->A) (b:L->M->A) =
    rmatrix_mul r s t u (rmatrix_mul r s {k | k < d:num} t
                          (x:K->num->A) (y:num->L->A)) b`
   SUBST1_TAC THENL
   [MATCH_MP_TAC TR_MATRIX_APPROX_BASIC_RMATRIX_MUL_EQ THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[GSYM RMATRIX_MUL_ASSOC; FINITE_NUMSEG_LT]]);;

let TR_MATRIX_APPROX_LOW_RANK_MUL_LEFT = prove
 (`!(r:A ring) (p:P->bool) (s:K->bool) (t:L->bool) rk
    (b:P->K->A) (a:K->L->A).
        FINITE s /\ b IN rmatrix r p s /\
        tr_matrix_approx_low_rank r s t rk a
        ==> tr_matrix_approx_low_rank r p t rk (rmatrix_mul r p s t b a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_matrix_approx_low_rank] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `d:num` (X_CHOOSE_THEN `x:K->num->A`
     (X_CHOOSE_THEN `y:num->L->A` STRIP_ASSUME_TAC))))) THEN
  MAP_EVERY EXISTS_TAC
   [`d:num`; `rmatrix_mul r p s {k | k < d} (b:P->K->A) (x:K->num->A)`;
    `y:num->L->A`] THEN
  ASM_REWRITE_TAC[RMATRIX_MUL] THEN
  SUBGOAL_THEN
   `rmatrix_mul r p s t (b:P->K->A) (a:K->L->A) =
    rmatrix_mul r p s t b (rmatrix_mul r s {k | k < d:num} t
                          (x:K->num->A) (y:num->L->A))`
   SUBST1_TAC THENL
   [MATCH_MP_TAC TR_MATRIX_APPROX_BASIC_RMATRIX_MUL_EQ THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[RMATRIX_MUL_ASSOC; FINITE_NUMSEG_LT]]);;

let TR_MATRIX_APPROX_LOW_RANK_SUBMATRIX = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) (p:P->bool) (q:Q->bool) rk
    (a:K->L->A) (f:P->K) (g:Q->L).
        tr_matrix_approx_low_rank r s t rk a /\
        (!i. i IN p ==> f i IN s) /\ (!j. j IN q ==> g j IN t)
        ==> tr_matrix_approx_low_rank r p q rk (rmatrix_reindex f g p q a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_matrix_approx_low_rank] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `d:num` (X_CHOOSE_THEN `x:K->num->A`
     (X_CHOOSE_THEN `y:num->L->A` STRIP_ASSUME_TAC))) STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`d:num`;
    `RESTRICTION p (\i. RESTRICTION {k | k < d}
       (\k. (x:K->num->A) ((f:P->K) i) k))`;
    `RESTRICTION {k | k < d} (\k. RESTRICTION q
       (\j. (y:num->L->A) k ((g:Q->L) j)))`] THEN
  RMATRIX_ENTRIES_TAC THEN
  ASM_SIMP_TAC[RMATRIX_RESTRICTION; RMATRIX_REINDEX_COMPONENT;
               RMATRIX_MUL_COMPONENT] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
  ASM_SIMP_TAC[RESTRICTION]);;

let TR_MATRIX_APPROX_LOW_RANK_FINSET_SUM = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) (k:I->bool) (rk:I->real)
    (a:I->K->L->A).
        FINITE k /\
        (!x. x IN k ==> tr_matrix_approx_low_rank r s t (rk x) (a x))
        ==> tr_matrix_approx_low_rank r s t (sum k rk) (rmatrix_sum r s t k a)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[SUM_CLAUSES; RMATRIX_SUM_EMPTY;
                TR_MATRIX_APPROX_LOW_RANK_ZERO];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SUM_CLAUSES] THEN
  SUBGOAL_THEN
   `tr_matrix_approx_low_rank r s t (rk(x:I) + sum k rk)
      (rmatrix_add r s t ((a:I->K->L->A) x) (rmatrix_sum r s t k a))`
   MP_TAC THENL
   [MATCH_MP_TAC TR_MATRIX_APPROX_LOW_RANK_ADD THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(p <=> q) ==> p ==> q`) THEN
  ASM_SMT_TAC[TR_MATRIX_APPROX_BASIC_LOW_RANK_EQ;
    TR_MATRIX_APPROX_BASIC_LOW_RANK_CARRIER; RMATRIX_ADD_COMPONENT;
    RMATRIX_SUM_COMPONENT; RING_SUM_CLAUSES]);;

let TR_MATRIX_APPROX_LOW_RANK_OF_COLS = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) (pp:L->bool) (a:K->L->A).
        FINITE t /\ a IN rmatrix r s t /\
        (!i j. i IN s /\ j IN t /\ ~pp j ==> a i j = ring_0 r)
        ==> tr_matrix_approx_low_rank r s t (&(CARD {j | j IN t /\ pp j})) a`,
  REPEAT STRIP_TAC THEN RMATRIX_ENTRIES_TAC THEN
  MATCH_MP_TAC(INST_TYPE [`:L`,`:M`] TR_MATRIX_APPROX_BASIC_LOW_RANK_FACTOR) THEN
  EXISTS_TAC `{j | j IN t /\ (pp:L->bool) j}` THEN
  EXISTS_TAC `RESTRICTION s (\i. RESTRICTION {j | j IN t /\ (pp:L->bool) j}
                (\j. (a:K->L->A) i j))` THEN
  EXISTS_TAC `RESTRICTION {j | j IN t /\ (pp:L->bool) j}
                (\j. RESTRICTION t (\k. if j = k then ring_1 r
                                        else ring_0 (r:A ring)))` THEN
  ASM_SIMP_TAC[FINITE_RESTRICT; REAL_LE_REFL; RMATRIX_RESTRICTION;
               IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RMATRIX_MUL_COMPONENT] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r {j | j IN t /\ (pp:L->bool) j}
      (\l. if l = j then (a:K->L->A) i j else ring_0 r)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM] THEN
    ASM_CASES_TAC `(pp:L->bool) j` THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC RING_SUM_EQ THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO]]);;
