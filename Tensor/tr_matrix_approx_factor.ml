(* ========================================================================= *)
(* Block diagonal matrices and their rank bound                              *)
(* (TR_MATRIX_APPROX_LOW_RANK_BLOCK_DIAGONAL).                               *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Matrices as in Tensor/tr_matrix_approx_basic.ml.                        *)
(* - tr_matrix_approx_low_rank is the factorization of                       *)
(*   Tensor/tr_matrix_approx_defs.ml;                                        *)
(*   TR_MATRIX_APPROX_LOW_RANK_BLOCK_DIAGONAL holds over any ring (no field  *)
(*   hypothesis).                                                            *)
(* - The block diagonal matrix of a family p over u is                       *)
(*   tr_matrix_approx_factor_block_diagonal r u s t p, RESTRICTION-ed to     *)
(*   s CROSS u and t CROSS u, entry p k i j at the pairs (i,k) and (j,l)     *)
(*   with k = l and ring_0 r otherwise.                                      *)
(* Priority: prioritize_real, mostly real bounds.                            *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 32 theorems of this file are kept.   *)

type_invention_error := false;;
needs "Tensor/tr_matrix_approx_basic.ml";;
needs "Tensor/tr_shared_rank.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Block diagonal matrices.                                                  *)
(* ------------------------------------------------------------------------- *)

let tr_matrix_approx_factor_block_diagonal = new_definition
 `tr_matrix_approx_factor_block_diagonal (r:A ring) (u:I->bool) (s:K->bool)
                                         (t:L->bool) (p:I->K->L->A) =
        RESTRICTION (s CROSS u) (\x. RESTRICTION (t CROSS u)
          (\y. if SND x = SND y then p (SND x) (FST x) (FST y)
               else ring_0 r))`;;

let TR_MATRIX_APPROX_FACTOR_BLOCK_DIAGONAL_APPLY = prove
 (`!(r:A ring) (u:I->bool) (s:K->bool) (t:L->bool) (p:I->K->L->A) i k j l.
        i IN s /\ k IN u /\ j IN t /\ l IN u
        ==> tr_matrix_approx_factor_block_diagonal r u s t p (i,k) (j,l) =
            if k = l then p k i j else ring_0 r`,
  SIMP_TAC[tr_matrix_approx_factor_block_diagonal; RESTRICTION; IN_CROSS]);;

(* Helper: a sum over a cross product as an iterated sum. *)

let TR_MATRIX_APPROX_FACTOR_RING_SUM_CROSS = prove
 (`!(r:A ring) (s:K->bool) (u:I->bool) (f:K#I->A).
        FINITE s /\ FINITE u /\
        (!x y. x IN s /\ y IN u ==> f(x,y) IN ring_carrier r)
        ==> ring_sum r (s CROSS u) f =
            ring_sum r s (\x. ring_sum r u (\y. f(x,y)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:K->bool`; `\i:K. (u:I->bool)`;
                 `\i j. (f:K#I->A)(i,j)`] RING_SUM_SUM_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[CROSS] THEN MATCH_MP_TAC RING_SUM_EQ THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[]);;

(* Helper: a single diagonal block has the rank bound of the block. *)

let TR_MATRIX_APPROX_FACTOR_LOW_RANK_BLOCK = prove
 (`!(r:A ring) (u:I->bool) (s:K->bool) (t:L->bool) rk (p:K->L->A) k.
        tr_matrix_approx_low_rank r s t rk p
        ==> tr_matrix_approx_low_rank r (s CROSS u) (t CROSS u) rk
              (RESTRICTION (s CROSS u) (\x. RESTRICTION (t CROSS u)
                (\y. if SND x = k /\ SND y = k then p (FST x) (FST y)
                     else ring_0 r)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_matrix_approx_low_rank] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` (X_CHOOSE_THEN `b:K->num->A`
    (X_CHOOSE_THEN `c:num->L->A` STRIP_ASSUME_TAC))) THEN
  RMATRIX_ENTRIES_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`d:num`;
    `RESTRICTION ((s:K->bool) CROSS (u:I->bool)) (\x. RESTRICTION {i:num | i < d}
       (\z. if SND x = (k:I) then (b:K->num->A) (FST x) z else ring_0 r))`;
    `RESTRICTION {i:num | i < d} (\z. RESTRICTION ((t:L->bool) CROSS (u:I->bool))
       (\y. if SND y = (k:I) then (c:num->L->A) z (FST y) else ring_0 r))`] THEN
  ASM_REWRITE_TAC[RMATRIX_RESTRICTION; FORALL_PAIR_THM; IN_CROSS] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0];
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RMATRIX_MUL_COMPONENT; IN_CROSS; RESTRICTION] THEN
  ASM_SMT_TAC[RING_SUM_EQ_0; RING_0; RING_MUL_LZERO;
    RING_MUL_RZERO]);;

let TR_MATRIX_APPROX_LOW_RANK_BLOCK_DIAGONAL = prove
 (`!(r:A ring) (u:I->bool) (s:K->bool) (t:L->bool) (rk:I->real)
    (p:I->K->L->A).
        FINITE u /\
        (!k. k IN u ==> tr_matrix_approx_low_rank r s t (rk k) (p k))
        ==> tr_matrix_approx_low_rank r (s CROSS u) (t CROSS u) (sum u rk)
              (tr_matrix_approx_factor_block_diagonal r u s t p)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(s:K->bool) CROSS (u:I->bool)`; `(t:L->bool) CROSS (u:I->bool)`;
    `u:I->bool`; `rk:I->real`;
    `\k:I. RESTRICTION ((s:K->bool) CROSS (u:I->bool)) (\x. RESTRICTION
       ((t:L->bool) CROSS u)
       (\y. if SND x = k /\ SND y = k then (p:I->K->L->A) k (FST x) (FST y)
            else ring_0 r))`]
   TR_MATRIX_APPROX_LOW_RANK_FINSET_SUM) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_MATRIX_APPROX_FACTOR_LOW_RANK_BLOCK]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(p <=> q) ==> p ==> q`) THEN
  MATCH_MP_TAC TR_MATRIX_APPROX_BASIC_LOW_RANK_EQ THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN
  MAP_EVERY X_GEN_TAC [`i:K`; `k1:I`; `j:L`; `l1:I`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RMATRIX_SUM_COMPONENT; IN_CROSS;
               TR_MATRIX_APPROX_FACTOR_BLOCK_DIAGONAL_APPLY; RESTRICTION] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r u (\k:I. if k = k1 then (if l1 = k1 then
       (p:I->K->L->A) k1 i j else ring_0 r) else ring_0 r)` THEN
  CONJ_TAC THENL [ASM_SMT_TAC[RING_SUM_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `(p:I->K->L->A) k1 i j IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_MATRIX_APPROX_BASIC_LOW_RANK_CARRIER]; ALL_TAC] THEN
  ASM_CASES_TAC `(l1:I) = k1` THEN
  ASM_SIMP_TAC[RING_SUM_DELTA; RING_0] THEN ASM_MESON_TAC[]);;
