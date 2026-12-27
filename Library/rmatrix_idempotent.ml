(* ========================================================================= *)
(* Finite sums of matrices over index sets.                                  *)
(*                                                                           *)
(* Matrices are those of Library/rmatrix.ml: functions on index sets s, t    *)
(* with entries in a commutative ring.                                       *)
(*                                                                           *)
(*   rmatrix_sum r s t d f                                                   *)
(*        the sum of the matrices f p over p in d (entrywise ring_sum; d a   *)
(*        set of any type). RMATRIX_SUM (it is a matrix over s, t),          *)
(*        RMATRIX_SUM_COMPONENT (its entries), RMATRIX_SUM_EMPTY, _EQ,       *)
(*        _DELTA, and the product with a matrix on the left,                 *)
(*        RMATRIX_SUM_LMUL.                                                  *)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 29 theorems of this file are kept.   *)

needs "Library/rmatrix_dettrick.ml";;
needs "Library/fieldtheory.ml";;

let rmatrix_idempotent_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Finite sums of matrices.                                                  *)
(* ------------------------------------------------------------------------- *)

let rmatrix_sum = new_definition
 `rmatrix_sum (r:A ring) (s:K->bool) (t:L->bool) (d:P->bool) (f:P->K->L->A) =
        RESTRICTION s (\i. RESTRICTION t (\j. ring_sum r d (\p. f p i j)))`;;

let RMATRIX_SUM = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) (d:P->bool) f.
        rmatrix_sum r s t d f IN rmatrix r s t`,
  REWRITE_TAC[rmatrix_sum; RMATRIX_RESTRICTION; RING_SUM]);;

let RMATRIX_SUM_COMPONENT = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) (d:P->bool) f i j.
        i IN s /\ j IN t
        ==> rmatrix_sum r s t d f i j = ring_sum r d (\p. f p i j)`,
  SIMP_TAC[rmatrix_sum; RMATRIX_RESTRICTION_COMPONENT]);;

let RMATRIX_SUM_EMPTY = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) (f:P->K->L->A).
        rmatrix_sum r s t {} f = rmatrix_0 r s t`,
  REWRITE_TAC[rmatrix_sum; rmatrix_0; RING_SUM_CLAUSES]);;

let RMATRIX_SUM_LMUL = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) (u:M->bool) (d:P->bool) x f.
        FINITE d /\ FINITE t /\ x IN rmatrix r s t /\
        (!p. p IN d ==> f p IN rmatrix r t u)
        ==> rmatrix_mul r s t u x (rmatrix_sum r t u d f) =
            rmatrix_sum r s u d (\p. rmatrix_mul r s t u x (f p))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rmatrix_sum; rmatrix_mul; RMATRIX_RESTRICTION_EQ] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RMATRIX_RESTRICTION_COMPONENT] THEN
  SUBGOAL_THEN
   `(!l. l IN t ==> (x:K->L->A) i l IN ring_carrier r) /\
    (!p l. p IN d /\ l IN t ==> (f:P->L->M->A) p l j IN ring_carrier r)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[RMATRIX_ENTRY]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o rand o snd) THEN
  ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN
  ASM_SIMP_TAC[RMATRIX_RESTRICTION_COMPONENT; RING_SUM_LMUL]);;

let RMATRIX_SUM_EQ = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) (d:P->bool) f g.
        (!p. p IN d ==> f p = g p)
        ==> rmatrix_sum r s t d f = rmatrix_sum r s t d g`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rmatrix_sum; RMATRIX_RESTRICTION_EQ] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[]);;

let RMATRIX_SUM_DELTA = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) (d:P->bool) q x.
        q IN d /\ x IN rmatrix r s t
        ==> rmatrix_sum r s t d (\p. if p = q then x else rmatrix_0 r s t) =
            x`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RMATRIX_EQ THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `s:K->bool`; `t:L->bool`] THEN
  ASM_SIMP_TAC[RMATRIX_SUM; RMATRIX_SUM_COMPONENT; COND_RATOR;
    RMATRIX_0_COMPONENT; RING_SUM_DELTA; RMATRIX_ENTRY]);;

(* ------------------------------------------------------------------------- *)
(* The rank factorization of an idempotent matrix.                           *)
(* ------------------------------------------------------------------------- *)

let RING_SUM_MUL_DELTA = prove
 (`!(k:A ring) (s:K->bool) (a:K->A) j.
        (!l. l IN s ==> a l IN ring_carrier k)
        ==> ring_sum k s
              (\l. ring_mul k (a l) (if l = j then ring_1 k else ring_0 k)) =
            if j IN s then a j else ring_0 k`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k (s:K->bool) (\l. if l = j then (a:K->A) j else ring_0 k)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `l:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO] THEN ASM_MESON_TAC[];
    REWRITE_TAC[RING_SUM_DELTA] THEN ASM_MESON_TAC[]]);;

the_interface := rmatrix_idempotent_interface;;
