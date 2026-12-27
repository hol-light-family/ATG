(* ========================================================================= *)
(* Discrepancy and cost identities used in composing transports (Section     *)
(* 7.1): the composition rule for discrepancies                              *)
(* (ABC_TRANSPORT_DISCREPANCY_MUL), reduction modulo p as a ring map on      *)
(* matrices, and the closure properties of abc_transport_row_cost.           *)
(*                                                                           *)
(* Encoding (see ABC/abc_transport_core.ml).                                 *)
(* - Matrices are a:K->L->A with index sets given separately; products are   *)
(*   rmatrix_mul r s t u (Library/rmatrix.ml), the identity rmatrix_1 r s.   *)
(*   Matrix identities are stated entrywise on the index sets (rmatrix_mul   *)
(*   and rmatrix_1 are ARB outside them). The ring operations need their     *)
(*   arguments in ring_carrier r: these are hypotheses.                      *)
(* - The block diagonal matrix of the blocks M k is                          *)
(*   tr_matrix_approx_factor_block_diagonal r u s t M                        *)
(*   (Tensor/tr_matrix_approx_factor.ml, loaded for this reason): u is the   *)
(*   block index set, s and t the row and column sets of the blocks.         *)
(* - The Kronecker product (S (x) 1 in the composition rule) is              *)
(*   tr_matrix_kronecker r s s vv vv S (rmatrix_1 r vv)                      *)
(*   (Tensor/tr_shared_kronecker_rank.ml, loaded for this reason); matrix    *)
(*   sums are rmatrix_add. So ABC_TRANSPORT_DISCREPANCY_MUL is a matrix      *)
(*   identity, entrywise on the index sets.                                  *)
(* - The submatrix of R along f and g is rmatrix_reindex f g u v R (as in    *)
(*   Tensor/tr_matrix_approx_basic.ml); a bijection g is BIJ g v t.          *)
(* - Integer matrices live in integer_ring, so that ring_det integer_ring    *)
(*   and rmatrix_mul integer_ring apply; their reductions in                 *)
(*   integer_mod_ring p.                                                     *)
(* Priority: real.                                                           *)
(* ========================================================================= *)
(* Pruned for this repository: 14 of the 17 theorems of this file are kept.  *)

type_invention_error := false;;
needs "ABC/abc_transport_core.ml";;
needs "Tensor/tr_matrix_approx_factor.ml";;
needs "Tensor/tr_shared_kronecker_rank.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Discrepancy.                                                              *)
(* ------------------------------------------------------------------------- *)

let ABC_TRANSPORT_DISCREPANCY_APPLY = prove
 (`!(r:A ring) (x:I->V->B->A) y R i v j b.
        abc_transport_discrepancy r x y R (i,v) (j,b) =
        ring_mul r (R i j) (ring_sub r (x j v b) (y i v b))`,
  REWRITE_TAC[abc_transport_discrepancy]);;

(* Main composition rule (manuscript, 7.1). *)

let ABC_TRANSPORT_MATRIX_RING_SUM_CROSS = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) f.
        FINITE s /\ FINITE t /\
        (!i j. i IN s /\ j IN t ==> f(i,j) IN ring_carrier r)
        ==> ring_sum r (s CROSS t) f =
            ring_sum r s (\i. ring_sum r t (\j. f(i,j)))`,
  MATCH_ACCEPT_TAC TR_MATRIX_APPROX_FACTOR_RING_SUM_CROSS);;

let ABC_TRANSPORT_MATRIX_KRON_LEFT = prove
 (`!(r:A ring) (s:I->bool) (vv:V->bool) (tt:C->bool) (S:I->I->A) D i v w.
        FINITE s /\ FINITE vv /\ i IN s /\ v IN vv /\ w IN tt /\
        (!k. k IN s ==> S i k IN ring_carrier r) /\
        (!k v'. k IN s /\ v' IN vv ==> D (k,v') w IN ring_carrier r)
        ==> rmatrix_mul r (s CROSS vv) (s CROSS vv) tt
              (tr_matrix_kronecker r s s vv vv S (rmatrix_1 r vv)) D (i,v) w =
            ring_sum r s (\k. ring_mul r (S i k) (D (k,v) w))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RMATRIX_MUL_COMPONENT; IN_CROSS] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABC_TRANSPORT_MATRIX_RING_SUM_CROSS o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_MATRIX_KRONECKER_COMPONENT; RMATRIX_1_COMPONENT; RING_MUL; RING_0;
     RING_1];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:I` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS `ring_sum (r:A ring) (vv:V->bool) (\v':V. if v' = v then ring_mul r
    ((S:I->I->A) i k) ((D:I#V->C->A) (k,v) (w:C)) else ring_0 r)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; TR_MATRIX_KRONECKER_COMPONENT; RMATRIX_1_COMPONENT;
     RING_MUL_RID; RING_MUL_RZERO; RING_MUL_LZERO];
    ASM_SIMP_TAC[RING_SUM_DELTA; RING_MUL]]);;

let abc_transport_carrier_tac =
  REWRITE_TAC[RING_SUM; RING_0; RING_1] THEN
  REPEAT(CONJ_TAC ORELSE MATCH_MP_TAC RING_MUL ORELSE
         MATCH_MP_TAC RING_SUB ORELSE MATCH_MP_TAC RING_ADD ORELSE
         MATCH_MP_TAC RING_NEG) THEN
  REWRITE_TAC[RING_SUM; RING_0; RING_1] THEN ASM_MESON_TAC[];;

let ABC_TRANSPORT_MATRIX_KRON_RIGHT = prove
 (`!(r:A ring) (s:I->bool) (bb:B->bool) (ss:C->bool) (R:I->I->A) D u j b.
        FINITE s /\ FINITE bb /\ u IN ss /\ j IN s /\ b IN bb /\
        (!k. k IN s ==> R k j IN ring_carrier r) /\
        (!k b'. k IN s /\ b' IN bb ==> D u (k,b') IN ring_carrier r)
        ==> rmatrix_mul r ss (s CROSS bb) (s CROSS bb) D
              (tr_matrix_kronecker r s s bb bb R (rmatrix_1 r bb)) u (j,b) =
            ring_sum r s (\k. ring_mul r (D u (k,b)) (R k j))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RMATRIX_MUL_COMPONENT; IN_CROSS] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABC_TRANSPORT_MATRIX_RING_SUM_CROSS o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_MATRIX_KRONECKER_COMPONENT; RMATRIX_1_COMPONENT; RING_MUL; RING_0;
     RING_1];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:I` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS `ring_sum (r:A ring) (bb:B->bool) (\b':B. if b' = b then ring_mul r
    ((D:C->I#B->A) (u:C) (k,b)) ((R:I->I->A) k j) else ring_0 r)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; TR_MATRIX_KRONECKER_COMPONENT; RMATRIX_1_COMPONENT;
     RING_MUL_RID; RING_MUL_RZERO];
    ASM_SIMP_TAC[RING_SUM_DELTA; RING_MUL]]);;

let ABC_TRANSPORT_DISCREPANCY_MUL = prove
 (`!(r:A ring) (s:I->bool) (vv:V->bool) (bb:B->bool)
    (x:I->V->B->A) y z R S.
        FINITE s /\ FINITE vv /\ FINITE bb /\
        (!i j. i IN s /\ j IN s
               ==> R i j IN ring_carrier r /\ S i j IN ring_carrier r) /\
        (!i v b. i IN s /\ v IN vv /\ b IN bb
                 ==> x i v b IN ring_carrier r /\ y i v b IN ring_carrier r /\
                     z i v b IN ring_carrier r)
        ==> !u w. u IN s CROSS vv /\ w IN s CROSS bb
                  ==> abc_transport_discrepancy r x z (rmatrix_mul r s s s S R)
                        u w =
                      rmatrix_add r (s CROSS vv) (s CROSS bb)
                       (rmatrix_mul r (s CROSS vv) (s CROSS vv) (s CROSS bb)
                         (tr_matrix_kronecker r s s vv vv S (rmatrix_1 r vv))
                         (abc_transport_discrepancy r x y R))
                       (rmatrix_mul r (s CROSS vv) (s CROSS bb) (s CROSS bb)
                         (abc_transport_discrepancy r y z S)
                         (tr_matrix_kronecker r s s bb bb R (rmatrix_1 r bb)))
                       u w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN
  MAP_EVERY X_GEN_TAC [`i:I`; `v:V`; `j:I`; `b:B`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RMATRIX_ADD_COMPONENT; IN_CROSS] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:I->bool`; `vv:V->bool`; `(s:I->bool) CROSS (bb:B->bool)`;
                 `S:I->I->A`; `abc_transport_discrepancy (r:A ring) (x:I->V->B->A) y R`;
                 `i:I`; `v:V`; `(j:I,b:B)`] ABC_TRANSPORT_MATRIX_KRON_LEFT) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:I->bool`; `bb:B->bool`; `(s:I->bool) CROSS (vv:V->bool)`;
                 `R:I->I->A`; `abc_transport_discrepancy (r:A ring) (y:I->V->B->A) z S`;
                 `(i:I,v:V)`; `j:I`; `b:B`] ABC_TRANSPORT_MATRIX_KRON_RIGHT) THEN
  ASM_SIMP_TAC[IN_CROSS; ABC_TRANSPORT_DISCREPANCY_APPLY; RING_MUL; RING_SUB] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  ASM_SIMP_TAC[RMATRIX_MUL_COMPONENT] THEN
  TRANS_TAC EQ_TRANS `ring_sum (r:A ring) (s:I->bool) (\k. ring_mul r (ring_mul r
    ((S:I->I->A) i k) ((R:I->I->A) k j)) (ring_sub r ((x:I->V->B->A) j v b) (z i v b)))`
    THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_RMUL THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [abc_transport_carrier_tac; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN abc_transport_carrier_tac;
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_ADD o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN abc_transport_carrier_tac;
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:I` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  RING_TAC THEN
  abc_transport_carrier_tac);;

(* ------------------------------------------------------------------------- *)
(* Reduction modulo p.                                                       *)
(* ------------------------------------------------------------------------- *)

let ABC_TRANSPORT_RED_APPLY = prove
 (`!p (R:I->J->int) i k. abc_transport_red p R i k = R i k rem &p`,
  REWRITE_TAC[abc_transport_red]);;

let ABC_TRANSPORT_RED_MUL = prove
 (`!p (s:I->bool) (t:J->bool) (u:L->bool) R S i j.
        FINITE t /\ i IN s /\ j IN u
        ==> abc_transport_red p (rmatrix_mul integer_ring s t u R S) i j =
            rmatrix_mul (integer_mod_ring p) s t u
              (abc_transport_red p R) (abc_transport_red p S) i j`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RMATRIX_MUL_COMPONENT; abc_transport_red; INTEGER_RING] THEN
  SUBGOAL_THEN
   `ring_homomorphism(integer_ring,integer_mod_ring p) (\x:int. x rem &p)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INTEGER_MOD_RING_TRIVIAL;
                RING_HOMOMORPHISM_INTEGER_MOD_RINGS; DIVIDES_0];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o ISPECL
   [`\k:J. (R:I->J->int) i k * (S:J->L->int) k j`; `t:J->bool`] o
   MATCH_MP RING_HOMOMORPHISM_SUM) THEN
  ASM_REWRITE_TAC[INTEGER_RING; IN_UNIV] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[o_THM; INTEGER_MOD_RING] THEN
  REPEAT STRIP_TAC THEN CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Row costs.                                                                *)
(* ------------------------------------------------------------------------- *)

let ABC_TRANSPORT_ROW_COST_MONO = prove
 (`!(s:I->bool) (t:J->bool) R h k.
        abc_transport_row_cost s t R h /\ h <= k
        ==> abc_transport_row_cost s t R k`,
  REWRITE_TAC[abc_transport_row_cost] THEN
  MESON_TAC[REAL_LE_TRANS; REAL_EXP_MONO_LE]);;

let ABC_TRANSPORT_ROW_COST_ENTRY_LE = prove
 (`!(s:I->bool) (t:J->bool) R h i j.
        FINITE t /\ abc_transport_row_cost s t R h /\ i IN s /\ j IN t
        ==> abs(real_of_int(R i j)) <= exp h`,
  REWRITE_TAC[abc_transport_row_cost] THEN ASM_SMT_TAC[REAL_LE_TRANS; SUM_SUBSET_SIMPLE;
    SUM_SING]);;

let ABC_TRANSPORT_ROW_COST_ONE = prove
 (`!s:I->bool. abc_transport_row_cost s s (rmatrix_1 integer_ring s) (&0)`,
  REWRITE_TAC[abc_transport_row_cost; REAL_EXP_0] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_EQ_IMP_LE THEN
  ASM_SMT_TAC[SUM_EQ; RMATRIX_1_COMPONENT; INTEGER_RING; SUM_DELTA]);;

let ABC_TRANSPORT_ROW_COST_SUBMATRIX = prove
 (`!(s:I->bool) (t:J->bool) (u:K->bool) (v:L->bool) R h f g.
        abc_transport_row_cost s t R h /\
        (!i. i IN u ==> f i IN s) /\ BIJ g v t /\ FINITE v
        ==> abc_transport_row_cost u v (rmatrix_reindex f g u v R) h`,
  REWRITE_TAC[abc_transport_row_cost] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `sum (v:L->bool)
        (\j. abs(real_of_int(rmatrix_reindex (f:K->I) (g:L->J) u v
                                (R:I->J->int) i j))) =
    sum (t:J->bool) (\j. abs(real_of_int(R (f i) j)))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `(t:J->bool) = IMAGE (g:L->J) v` SUBST1_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[BIJ; INJ; SURJ]) THEN ASM SET_TAC[];
      ALL_TAC] THEN
    ASM_SMT_TAC[SUM_IMAGE; BIJ; INJ; SUM_EQ; RMATRIX_REINDEX_COMPONENT; o_THM];
    ASM_SIMP_TAC[]]);;

let ABC_TRANSPORT_MATRIX_SUM_CROSS = prove
 (`!(t:J->bool) (u:K->bool) f.
        FINITE t /\ FINITE u
        ==> sum (t CROSS u) f = sum t (\j. sum u (\l. f(j,l)))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[SUM_SUM_PRODUCT; GSYM CROSS] THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM]);;

let ABC_TRANSPORT_ROW_COST_BLOCK_DIAGONAL = prove
 (`!(s:I->bool) (t:J->bool) (u:K->bool) Q h.
        FINITE t /\ FINITE u /\
        (!k. k IN u ==> abc_transport_row_cost s t (Q k) h)
        ==> abc_transport_row_cost (s CROSS u) (t CROSS u)
              (tr_matrix_approx_factor_block_diagonal integer_ring u s t Q) h`,
  REWRITE_TAC[abc_transport_row_cost; FORALL_PAIR_THM; IN_CROSS] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ABC_TRANSPORT_MATRIX_SUM_CROSS] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum (t:J->bool) (\j. abs(real_of_int((Q:K->I->J->int) p2 p1 j)))` THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC REAL_EQ_IMP_LE THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `j:J` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS `sum (u:K->bool) (\l. if l = p2 then
    abs(real_of_int((Q:K->I->J->int) p2 p1 j)) else &0)` THEN
  ASM_SMT_TAC[SUM_EQ; TR_MATRIX_APPROX_FACTOR_BLOCK_DIAGONAL_APPLY; INTEGER_RING;
    SUM_DELTA]);;

let ABC_TRANSPORT_ROW_COST_MUL = prove
 (`!(s:I->bool) (t:J->bool) (u:K->bool) R S h k.
        FINITE t /\ FINITE u /\
        abc_transport_row_cost s t R h /\ abc_transport_row_cost t u S k
        ==> abc_transport_row_cost s u (rmatrix_mul integer_ring s t u R S)
              (h + k)`,
  REWRITE_TAC[abc_transport_row_cost] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RMATRIX_MUL_COMPONENT; INTEGER_RING_SUM; INTEGER_RING;
               int_isum; int_mul_th] THEN
  TRANS_TAC REAL_LE_TRANS `sum (u:K->bool) (\j. sum (t:J->bool) (\m.
    abs(real_of_int((R:I->J->int) i m)) * abs(real_of_int((S:J->K->int) m j))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) SUM_ABS o lhand o snd) THEN
    ASM_REWRITE_TAC[REAL_ABS_MUL];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_SWAP o lhand o snd) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[SUM_LMUL] THEN
  TRANS_TAC REAL_LE_TRANS `sum (t:J->bool) (\m. abs(real_of_int((R:I->J->int) i m)) * exp
    k)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[SUM_LE; REAL_LE_LMUL];
    ASM_SIMP_TAC[SUM_RMUL; REAL_EXP_ADD; REAL_LE_RMUL; REAL_EXP_POS_LE]]);;
