(* ========================================================================= *)
(* Closure properties of transports (Section 7.1): good transport matrices   *)
(* are stable under weakening of the bounds, composition (the second matrix  *)
(* acts on the output of the first), independent reindexing of input and     *)
(* output, block diagonal sums and simultaneous left translation; the        *)
(* identity matrix is good for lists agreeing on most indices.               *)
(*                                                                           *)
(* Encoding (see ABC/abc_transport_defs.ml).                                 *)
(* - The product of S and R is rmatrix_mul integer_ring s s s S R, the       *)
(*   identity rmatrix_1 integer_ring s, the reindexed matrix                 *)
(*   rmatrix_reindex f e t t R (as in Tensor/tr_matrix_approx_basic.ml), the *)
(*   block diagonal matrix                                                   *)
(*   tr_matrix_approx_factor_block_diagonal integer_ring u s s A of          *)
(*   Tensor/tr_matrix_approx_factor.ml; the reindexings are bijections       *)
(*   BIJ e t s.                                                              *)
(* - The hypotheses: FINITE index sets, lists in group_carrier grp, and      *)
(*   validity of the packet system                                           *)
(*   (abc_decoder_packet_sys (group_carrier grp) P) where the proof needs    *)
(*   the packet coordinates finite and the sections in the carrier of        *)
(*   integer_mod_ring p.                                                     *)
(* Priority: real.                                                           *)
(* ========================================================================= *)
(* Pruned for this repository: 20 of the 21 theorems of this file are kept.  *)

type_invention_error := false;;
needs "ABC/abc_transport_defs.ml";;
needs "ABC/abc_transport_matrix.ml";;
needs "Tensor/tr_matrix_approx_factor.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ABC_TRANSPORT_GOOD_LEAKS_MONO = prove
 (`!p (P0:(idx->bool)#(idx->bool)#(idx->idx->int)#(G->idx->idx->int))
    (s:I->bool) x y R l l'.
        abc_transport_leaks p P0 s x y R l /\ l <= l'
        ==> abc_transport_leaks p P0 s x y R l'`,
  ASM_SMT_TAC[abc_transport_leaks; TR_MATRIX_APPROX_LOW_RANK_MONO;
    REAL_LE_RMUL]);;

let ABC_TRANSPORT_GOOD_MONO = prove
 (`!(grp:G group) P (s:I->bool) x y R h h' l l'.
        abc_transport_good grp P s x y R h l /\ h <= h' /\ l <= l'
        ==> abc_transport_good grp P s x y R h' l'`,
  ASM_SMT_TAC[abc_transport_good; ABC_TRANSPORT_ROW_COST_MONO;
    ABC_TRANSPORT_GOOD_LEAKS_MONO]);;

(* Compose two good transports (S acts on the output of R). *)

let ABC_TRANSPORT_GOOD_DET_MUL = prove
 (`!(s:I->bool) S R.
        FINITE s /\ ~(ring_det integer_ring s S = &0) /\
        ~(ring_det integer_ring s R = &0)
        ==> ~(ring_det integer_ring s (rmatrix_mul integer_ring s s s S R) = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `s:I->bool`; `S:I->I->int`; `R:I->I->int`]
    RING_DET_MUL) THEN
  ASM_REWRITE_TAC[INTEGER_RING; IN_UNIV] THEN
  MATCH_MP_TAC(MESON[INT_ENTIRE]
   `~(a = &0) /\ ~(b = &0) /\ d = d' ==> d' = a * b ==> ~(d:int = &0)`) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_DET_EQ THEN
  SIMP_TAC[RMATRIX_MUL_COMPONENT; INTEGER_RING]);;

let ABC_TRANSPORT_GOOD_PACKET_FACTS = prove
 (`!p (gs:G->bool)
    (P0:(idx->bool)#(idx->bool)#(idx->idx->int)#(G->idx->idx->int)).
        abc_decoder_packet p gs P0
        ==> ~(p = 0) /\
            FINITE(abc_decoder_packet_v P0) /\
            FINITE(abc_decoder_packet_b P0) /\
            (!g v b. g IN gs /\ v IN abc_decoder_packet_v P0 /\
                     b IN abc_decoder_packet_b P0
                     ==> abc_decoder_packet_f P0 g v b IN
                         ring_carrier(integer_mod_ring p))`,
  ASM_SMT_TAC[abc_decoder_packet; IN_RMATRIX; PRIME_0]);;

let ABC_TRANSPORT_GOOD_LEAKS_TRANS = prove
 (`!p (gs:G->bool)
    (P0:(idx->bool)#(idx->bool)#(idx->idx->int)#(G->idx->idx->int))
    (s:I->bool) x y z R S l l'.
        FINITE s /\ abc_decoder_packet p gs P0 /\
        (!i. i IN s ==> x i IN gs /\ y i IN gs /\ z i IN gs) /\
        abc_transport_leaks p P0 s x y R l /\
        abc_transport_leaks p P0 s y z S l'
        ==> abc_transport_leaks p P0 s x z
              (rmatrix_mul integer_ring s s s S R) (l + l')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_TRANSPORT_GOOD_PACKET_FACTS) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[abc_transport_leaks]) THEN
  REWRITE_TAC[abc_transport_leaks] THEN
  ABBREV_TAC `V = abc_decoder_packet_v
    (P0:(idx->bool)#(idx->bool)#(idx->idx->int)#(G->idx->idx->int))` THEN
  ABBREV_TAC `B = abc_decoder_packet_b
    (P0:(idx->bool)#(idx->bool)#(idx->idx->int)#(G->idx->idx->int))` THEN
  ABBREV_TAC `F0 = abc_decoder_packet_f
    (P0:(idx->bool)#(idx->bool)#(idx->idx->int)#(G->idx->idx->int))` THEN
  MP_TAC(ISPECL
   [`integer_mod_ring p`; `s:I->bool`; `V:idx->bool`; `B:idx->bool`;
    `\i:I. (F0:G->idx->idx->int) (x i)`; `\i:I. (F0:G->idx->idx->int) (y i)`;
    `\i:I. (F0:G->idx->idx->int) (z i)`;
    `abc_transport_red p (R:I->I->int)`; `abc_transport_red p (S:I->I->int)`]
   ABC_TRANSPORT_DISCREPANCY_MUL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[abc_transport_red; INTEGER_MOD_RING_CARRIER_REM];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MATCH_MP_TAC(MESON[TR_MATRIX_APPROX_BASIC_LOW_RANK_EQ]
     `!b. (!i j. i IN s /\ j IN t ==> (a:K->L->A) i j = b i j) /\
          tr_matrix_approx_low_rank r s t rk b
          ==> tr_matrix_approx_low_rank r s t rk a`) THEN
    EXISTS_TAC
     `abc_transport_discrepancy (integer_mod_ring p)
        (\i:I. (F0:G->idx->idx->int) (x i)) (\i. F0 (z i))
        (rmatrix_mul (integer_mod_ring p) s s s
           (abc_transport_red p (S:I->I->int)) (abc_transport_red p R))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[FORALL_PAIR_THM; IN_CROSS; ABC_TRANSPORT_RED_MUL;
        ABC_TRANSPORT_DISCREPANCY_APPLY];
      REWRITE_TAC[REWRITE_RULE[ETA_AX]
        (MATCH_MP TR_MATRIX_APPROX_BASIC_LOW_RANK_EQ th)]]) THEN
  MATCH_MP_TAC TR_MATRIX_APPROX_LOW_RANK_MONO THEN
  EXISTS_TAC `(l * &(CARD(s:I->bool))) * &(CARD(B:idx->bool)) +
              (l' * &(CARD s)) * &(CARD B)` THEN
  ASM_SMT_TAC[TR_MATRIX_APPROX_LOW_RANK_ADD; TR_MATRIX_APPROX_LOW_RANK_MUL_LEFT;
    TR_MATRIX_APPROX_LOW_RANK_MUL_RIGHT; FINITE_CROSS;
    TR_MATRIX_KRONECKER_IN_RMATRIX; abc_transport_red;
    INTEGER_MOD_RING_CARRIER_REM; RMATRIX_1_COMPONENT; RING_0; RING_1]);;

let ABC_TRANSPORT_GOOD_TRANS = prove
 (`!(grp:G group) P (s:I->bool) x y z R S h h' l l'.
        FINITE s /\ abc_decoder_packet_sys (group_carrier grp) P /\
        (!i. i IN s
             ==> x i IN group_carrier grp /\ y i IN group_carrier grp /\
                 z i IN group_carrier grp) /\
        abc_transport_good grp P s x y R h l /\
        abc_transport_good grp P s y z S h' l'
        ==> abc_transport_good grp P s x z (rmatrix_mul integer_ring s s s S R)
              (h + h') (l + l')`,
  ASM_SMT_TAC[abc_transport_good; abc_decoder_packet_sys;
    ABC_TRANSPORT_GOOD_DET_MUL; ABC_TRANSPORT_ROW_COST_MUL;
    ABC_TRANSPORT_GOOD_LEAKS_TRANS; GROUP_MUL]);;

(* Change input and output indexing independently. *)

let ABC_TRANSPORT_GOOD_DET_REINDEX = prove
 (`!(s:I->bool) (t:K->bool) R e f.
        FINITE s /\ BIJ e t s /\ BIJ f t s /\
        ~(ring_det integer_ring s R = &0)
        ==> ~(ring_det integer_ring t (rmatrix_reindex f e t t R) = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:K->I`; `t:K->bool`; `s:I->bool`]
         BIJECTIVE_ON_LEFT_RIGHT_INVERSE) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[BIJ; INJ; SURJ]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:I->K` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `FINITE(t:K->bool)` ASSUME_TAC THENL
   [SUBGOAL_THEN `t = IMAGE (g:I->K) s` SUBST1_TAC THENL
     [ASM SET_TAC[]; ASM_SIMP_TAC[FINITE_IMAGE]];
    ALL_TAC] THEN
  ABBREV_TAC `q = \j:I. if j IN s then (e:K->I)((g:I->K) j) else j` THEN
  SUBGOAL_THEN `(q:I->I) permutes s` ASSUME_TAC THENL
   [ASM_SMT_TAC[PERMUTES_FINITE_INJECTIVE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_det integer_ring t (rmatrix_reindex (f:K->I) (e:K->I) t t R) =
    ring_det integer_ring t
     (rmatrix_reindex f f t t (\i j. (R:I->I->int) i ((q:I->I) j)))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RING_DET_EQ; RMATRIX_REINDEX_COMPONENT];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_DET_RMATRIX_REINDEX o lhand o
    rand o snd) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `IMAGE (f:K->I) t = s` SUBST1_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_DET_PERMUTE_COLUMNS; INTEGER_RING; INT_ENTIRE; ring_sign] THEN
  COND_CASES_TAC THEN INT_ARITH_TAC);;

let ABC_TRANSPORT_GOOD_LEAKS_EQ = prove
 (`!p (P0:(idx->bool)#(idx->bool)#(idx->idx->int)#(G->idx->idx->int))
    (s:I->bool) x x' y y' R R' l.
        (!i. i IN s ==> x i = x' i /\ y i = y' i) /\
        (!i j. i IN s /\ j IN s ==> R i j = R' i j)
        ==> (abc_transport_leaks p P0 s x y R l <=>
             abc_transport_leaks p P0 s x' y' R' l)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_transport_leaks] THEN
  MATCH_MP_TAC TR_MATRIX_APPROX_BASIC_LOW_RANK_EQ THEN
  ASM_SIMP_TAC[FORALL_PAIR_THM; IN_CROSS; ABC_TRANSPORT_DISCREPANCY_APPLY;
    abc_transport_red]);;

let ABC_TRANSPORT_GOOD_LEAKS_REINDEX = prove
 (`!p (P0:(idx->bool)#(idx->bool)#(idx->idx->int)#(G->idx->idx->int))
    (s:I->bool) (t:K->bool) x y R l e f.
        FINITE s /\ BIJ e t s /\ BIJ f t s /\
        abc_transport_leaks p P0 s x y R l
        ==> abc_transport_leaks p P0 t (x o e) (y o f)
              (rmatrix_reindex f e t t R) l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `CARD(t:K->bool) = CARD(s:I->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC BIJECTIONS_CARD_EQ THEN
    ASM_SMT_TAC[BIJ; INJ; SURJ];
    ALL_TAC] THEN
  UNDISCH_TAC `abc_transport_leaks p P0 s (x:I->G) y R l` THEN
  ASM_REWRITE_TAC[abc_transport_leaks] THEN
  DISCH_THEN(MP_TAC o ISPECL
   [`(t:K->bool) CROSS abc_decoder_packet_v
       (P0:(idx->bool)#(idx->bool)#(idx->idx->int)#(G->idx->idx->int))`;
    `(t:K->bool) CROSS abc_decoder_packet_b
       (P0:(idx->bool)#(idx->bool)#(idx->idx->int)#(G->idx->idx->int))`;
    `\u:K#idx. ((f:K->I) (FST u),SND u)`; `\w:K#idx. ((e:K->I) (FST w),SND w)`] o
   MATCH_MP (REWRITE_RULE[IMP_CONJ] TR_MATRIX_APPROX_LOW_RANK_SUBMATRIX)) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BIJ; INJ; IN_CROSS];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BIJ; INJ; IN_CROSS];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(a <=> b) ==> a ==> b`) THEN
  ASM_SMT_TAC[TR_MATRIX_APPROX_BASIC_LOW_RANK_EQ; IN_CROSS;
    RMATRIX_REINDEX_COMPONENT; ABC_TRANSPORT_DISCREPANCY_APPLY; abc_transport_red;
    o_THM]);;

let ABC_TRANSPORT_GOOD_REINDEX = prove
 (`!(grp:G group) P (s:I->bool) (t:K->bool) x y R h l e f.
        FINITE s /\ BIJ e t s /\ BIJ f t s /\
        abc_transport_good grp P s x y R h l
        ==> abc_transport_good grp P t (x o e) (y o f)
              (rmatrix_reindex f e t t R) h l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_transport_good] THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(t:K->bool)` ASSUME_TAC THENL
   [SUBGOAL_THEN `t = IMAGE (\x:I. @y:K. y IN t /\ (f:K->I) y = x) s`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[BIJ; INJ; SURJ; IN_IMAGE];
      ASM_SIMP_TAC[FINITE_IMAGE]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[ABC_TRANSPORT_GOOD_DET_REINDEX];
    ASM_SMT_TAC[ABC_TRANSPORT_ROW_COST_SUBMATRIX; BIJ; INJ];
    EXISTS_TAC `N:num` THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`p:num`; `(P:num->(idx->bool)#(idx->bool)#(idx->idx->int)#
                       (G->idx->idx->int)) p`;
                   `s:I->bool`; `t:K->bool`;
                   `\i:I. group_mul (grp:G group) g ((x:I->G) i)`;
                   `\i:I. group_mul (grp:G group) g ((y:I->G) i)`;
                   `R:I->I->int`; `l:real`; `e:K->I`; `f:K->I`]
           ABC_TRANSPORT_GOOD_LEAKS_REINDEX) THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC(TAUT `(a <=> b) ==> a ==> b`) THEN
    MATCH_MP_TAC ABC_TRANSPORT_GOOD_LEAKS_EQ THEN SIMP_TAC[o_THM]]);;

(* Combine parallel transports in block diagonal. *)

let ABC_TRANSPORT_GOOD_BLOCK_IN_RMATRIX = prove
 (`!(u:K->bool) (s:I->bool) (A:K->I->I->int).
        tr_matrix_approx_factor_block_diagonal integer_ring u s s A IN
        rmatrix integer_ring (s CROSS u) (s CROSS u)`,
  ASM_SIMP_TAC[IN_RMATRIX; INTEGER_RING; IN_UNIV;
    tr_matrix_approx_factor_block_diagonal; EXTENSIONAL; IN_ELIM_THM;
    RESTRICTION]);;

let ABC_TRANSPORT_GOOD_DET_BLOCK_DIAGONAL_LEMMA = prove
 (`!u:K->bool.
        FINITE u
        ==> !(s:I->bool) (A:K->I->I->int).
              FINITE s /\
              (!k. k IN u ==> ~(ring_det integer_ring s (A k) = &0))
              ==> ~(ring_det integer_ring (s CROSS u)
                     (tr_matrix_approx_factor_block_diagonal integer_ring
                        u s s A) = &0)`,
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[CROSS_EMPTY; RING_DET_EMPTY; INTEGER_RING] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`k:K`; `u:K->bool`] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(s:I->bool) CROSS ((k:K) INSERT u) =
                (s CROSS {k}) UNION (s CROSS u)` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; FORALL_PAIR_THM; IN_CROSS; IN_INSERT;
                IN_SING] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_det integer_ring ((s:I->bool) CROSS {k:K} UNION s CROSS u)
      (tr_matrix_approx_factor_block_diagonal integer_ring (k INSERT u) s s
         (A:K->I->I->int)) =
    ring_det integer_ring (s CROSS {k} UNION s CROSS u)
      (rmatrix_direct_sum integer_ring (s CROSS {k}) (s CROSS {k})
         (s CROSS u) (s CROSS u)
         (tr_matrix_approx_factor_block_diagonal integer_ring {k} s s A)
         (tr_matrix_approx_factor_block_diagonal integer_ring u s s A))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_DET_EQ THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
    ASM_SMT_TAC[RMATRIX_DIRECT_SUM_COMPONENT; IN_CROSS;
      TR_MATRIX_APPROX_FACTOR_BLOCK_DIAGONAL_APPLY];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_DET_RMATRIX_DIRECT_SUM o
    lhand o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_CROSS; FINITE_SING; ABC_TRANSPORT_GOOD_BLOCK_IN_RMATRIX;
      DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY; FORALL_PAIR_THM; IN_CROSS;
      IN_SING] THEN
    ASM_MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[INTEGER_RING; INT_ENTIRE; DE_MORGAN_THM] THEN CONJ_TAC THENL
   [ALL_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[IN_INSERT]] THEN
  MP_TAC(ISPECL [`integer_ring`; `\i:I. (i,(k:K))`; `s:I->bool`;
                 `tr_matrix_approx_factor_block_diagonal integer_ring
                    {k:K} (s:I->bool) s (A:K->I->I->int)`]
         RING_DET_RMATRIX_REINDEX) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[PAIR_EQ] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (\i:I. (i,(k:K))) s = s CROSS {k}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; FORALL_PAIR_THM; IN_CROSS; IN_SING;
                PAIR_EQ] THEN MESON_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  SUBGOAL_THEN `~(ring_det integer_ring s ((A:K->I->I->int) k) = &0)` MP_TAC
  THENL [ASM_MESON_TAC[IN_INSERT]; ALL_TAC] THEN
  ASM_SMT_TAC[RING_DET_EQ; RMATRIX_REINDEX_COMPONENT;
    TR_MATRIX_APPROX_FACTOR_BLOCK_DIAGONAL_APPLY]);;

let ABC_TRANSPORT_GOOD_LEAKS_BLOCK = prove
 (`!p (P0:(idx->bool)#(idx->bool)#(idx->idx->int)#(G->idx->idx->int))
    (s:I->bool) (u:K->bool) (A:K->I->I->int) x y l.
        FINITE s /\ FINITE u /\
        (!k. k IN u
             ==> abc_transport_leaks p P0 s (\i. x(i,k)) (\i. y(i,k)) (A k) l)
        ==> abc_transport_leaks p P0 (s CROSS u) x y
              (tr_matrix_approx_factor_block_diagonal integer_ring u s s A) l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[abc_transport_leaks]) THEN
  REWRITE_TAC[abc_transport_leaks] THEN
  ABBREV_TAC `V = abc_decoder_packet_v
    (P0:(idx->bool)#(idx->bool)#(idx->idx->int)#(G->idx->idx->int))` THEN
  ABBREV_TAC `B = abc_decoder_packet_b
    (P0:(idx->bool)#(idx->bool)#(idx->idx->int)#(G->idx->idx->int))` THEN
  ABBREV_TAC `F0 = abc_decoder_packet_f
    (P0:(idx->bool)#(idx->bool)#(idx->idx->int)#(G->idx->idx->int))` THEN
  MP_TAC(ISPECL
   [`integer_mod_ring p`; `u:K->bool`; `(s:I->bool) CROSS (V:idx->bool)`;
    `(s:I->bool) CROSS (B:idx->bool)`;
    `\k:K. (l * &(CARD(s:I->bool))) * &(CARD(B:idx->bool))`;
    `\k:K. abc_transport_discrepancy (integer_mod_ring p)
             (\i:I. (F0:G->idx->idx->int) ((x:I#K->G)(i,k)))
             (\i. F0 ((y:I#K->G)(i,k))) (abc_transport_red p (A k))`]
   TR_MATRIX_APPROX_LOW_RANK_BLOCK_DIAGONAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o ISPECL
   [`((s:I->bool) CROSS (u:K->bool)) CROSS (V:idx->bool)`;
    `((s:I->bool) CROSS (u:K->bool)) CROSS (B:idx->bool)`;
    `\w:(I#K)#idx. ((FST(FST w),SND w),SND(FST w))`;
    `\w:(I#K)#idx. ((FST(FST w),SND w),SND(FST w))`] o
   MATCH_MP (REWRITE_RULE[IMP_CONJ] TR_MATRIX_APPROX_LOW_RANK_SUBMATRIX)) THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN
  ANTS_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  ANTS_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_CONST] THEN
  DISCH_TAC THEN MATCH_MP_TAC TR_MATRIX_APPROX_LOW_RANK_MONO THEN
  EXISTS_TAC `&(CARD(u:K->bool)) * (l * &(CARD(s:I->bool))) *
              &(CARD(B:idx->bool))` THEN
  CONJ_TAC THENL
   [POP_ASSUM MP_TAC THEN MATCH_MP_TAC(TAUT `(a <=> b) ==> a ==> b`) THEN
    MATCH_MP_TAC TR_MATRIX_APPROX_BASIC_LOW_RANK_EQ THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN
    MAP_EVERY X_GEN_TAC [`i:I`; `k:K`; `v:idx`; `j:I`; `k':K`; `b:idx`] THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[RMATRIX_REINDEX_COMPONENT; IN_CROSS;
      TR_MATRIX_APPROX_FACTOR_BLOCK_DIAGONAL_APPLY;
      ABC_TRANSPORT_DISCREPANCY_APPLY; abc_transport_red; INTEGER_RING;
      INTEGER_MOD_RING; INTEGER_MOD_RING_SUB] THEN
    COND_CASES_TAC THEN
    ASM_REWRITE_TAC[INT_REM_ZERO; INT_MUL_LZERO];
    ASM_SIMP_TAC[CARD_CROSS; GSYM REAL_OF_NUM_MUL] THEN REAL_ARITH_TAC]);;

let ABC_TRANSPORT_GOOD_BLOCK_DIAGONAL = prove
 (`!(grp:G group) P (s:I->bool) (u:K->bool) (A:K->I->I->int) x y h l.
        FINITE s /\ FINITE u /\
        (!k. k IN u
             ==> abc_transport_good grp P s (\i. x(i,k)) (\i. y(i,k)) (A k)
                   h l)
        ==> abc_transport_good grp P (s CROSS u) x y
              (tr_matrix_approx_factor_block_diagonal integer_ring u s s A)
              h l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_transport_good] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[ABC_TRANSPORT_GOOD_DET_BLOCK_DIAGONAL_LEMMA];
    MATCH_MP_TAC ABC_TRANSPORT_ROW_COST_BLOCK_DIAGONAL THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] o
    MATCH_MP (MESON[] `(!k:K. Pp k ==> (Aa:K->bool) k /\ (Bb:K->bool) k /\
                                       (Cc:K->bool) k)
                       ==> (!k. Pp k ==> Cc k)`)) THEN
  DISCH_THEN(X_CHOOSE_TAC `NN:K->num`) THEN
  MP_TAC(ISPECL [`NN:K->num`; `u:K->bool`] UPPER_BOUND_FINITE_SET) THEN
  ASM_SMT_TAC[ABC_TRANSPORT_GOOD_LEAKS_BLOCK]);;

(* Identity transport for lists agreeing outside a small set. *)

let ABC_TRANSPORT_GOOD_DISC_CARRIER = prove
 (`!p (x:I->V->B->int) y R u w.
        ~(p = 0)
        ==> abc_transport_discrepancy (integer_mod_ring p) x y R u w IN
            ring_carrier(integer_mod_ring p)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_transport_discrepancy; INTEGER_MOD_RING;
    INTEGER_MOD_RING_CARRIER_REM]);;

let ABC_TRANSPORT_GOOD_LOW_RANK_RESTRICT = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) rk a.
        tr_matrix_approx_low_rank r s t rk
          (RESTRICTION s (\u. RESTRICTION t (a u)))
        ==> tr_matrix_approx_low_rank r s t rk a`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC(TAUT `(a <=> b) ==> a ==> b`) THEN
  MATCH_MP_TAC TR_MATRIX_APPROX_BASIC_LOW_RANK_EQ THEN
  SIMP_TAC[RESTRICTION]);;

let ABC_TRANSPORT_GOOD_LEAKS_ONE = prove
 (`!p (gs:G->bool)
    (P0:(idx->bool)#(idx->bool)#(idx->idx->int)#(G->idx->idx->int))
    (s:I->bool) x y l.
        FINITE s /\ abc_decoder_packet p gs P0 /\
        &(CARD {i | i IN s /\ ~(x i = y i)}) <= l * &(CARD s)
        ==> abc_transport_leaks p P0 s x y (rmatrix_1 integer_ring s) l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_TRANSPORT_GOOD_PACKET_FACTS) THEN
  REWRITE_TAC[abc_transport_leaks] THEN
  MATCH_MP_TAC TR_MATRIX_APPROX_LOW_RANK_MONO THEN
  EXISTS_TAC `&(CARD {w | w IN (s:I->bool) CROSS abc_decoder_packet_b
     (P0:(idx->bool)#(idx->bool)#(idx->idx->int)#(G->idx->idx->int)) /\
     ~((x:I->G) (FST w) = y (FST w))})` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ABC_TRANSPORT_GOOD_LOW_RANK_RESTRICT THEN
    MATCH_MP_TAC TR_MATRIX_APPROX_LOW_RANK_OF_COLS THEN
    ASM_SIMP_TAC[FINITE_CROSS; IN_RMATRIX; EXTENSIONAL; IN_ELIM_THM; RESTRICTION;
      ABC_TRANSPORT_GOOD_DISC_CARRIER; FORALL_PAIR_THM; IN_CROSS] THEN
    MAP_EVERY X_GEN_TAC [`i:I`; `v:idx`; `j:I`; `b:idx`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[ABC_TRANSPORT_DISCREPANCY_APPLY; abc_transport_red;
      RMATRIX_1_COMPONENT; INTEGER_RING; INTEGER_MOD_RING;
      INTEGER_MOD_RING_SUB] THEN
    ASM_SMT_TAC[INT_REM_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{w | w IN (s:I->bool) CROSS abc_decoder_packet_b
         (P0:(idx->bool)#(idx->bool)#(idx->idx->int)#(G->idx->idx->int)) /\
         ~((x:I->G) (FST w) = y (FST w))} =
    {i | i IN s /\ ~(x i = y i)} CROSS abc_decoder_packet_b P0`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
    MESON_TAC[];
    ASM_SIMP_TAC[CARD_CROSS; FINITE_RESTRICT; GSYM REAL_OF_NUM_MUL] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_POS]]);;

let ABC_TRANSPORT_GOOD_ONE = prove
 (`!(grp:G group) P (s:I->bool) x y l.
        FINITE s /\ abc_decoder_packet_sys (group_carrier grp) P /\
        &(CARD {i | i IN s /\ ~(x i = y i)}) <= l * &(CARD s)
        ==> abc_transport_good grp P s x y (rmatrix_1 integer_ring s) (&0) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_transport_good; abc_decoder_packet_sys] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[RING_DET_RMATRIX_1; INTEGER_RING;
    ABC_TRANSPORT_ROW_COST_ONE; INT_OF_NUM_EQ; ARITH_EQ] THEN
  EXISTS_TAC `0` THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ABC_TRANSPORT_GOOD_LEAKS_ONE THEN
  EXISTS_TAC `group_carrier(grp:G group)` THEN ASM_SIMP_TAC[] THEN
  TRANS_TAC REAL_LE_TRANS `&(CARD {i | i IN s /\ ~((x:I->G) i = y i)})` THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN MATCH_MP_TAC CARD_SUBSET THEN
  ASM_SIMP_TAC[FINITE_RESTRICT] THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  MESON_TAC[]);;

(* Uniformity in the simultaneous left translation. *)

let ABC_TRANSPORT_GOOD_LEFT_TRANSLATE = prove
 (`!(grp:G group) P (s:I->bool) x y R h l g.
        g IN group_carrier grp /\
        (!i. i IN s
             ==> x i IN group_carrier grp /\ y i IN group_carrier grp) /\
        abc_transport_good grp P s x y R h l
        ==> abc_transport_good grp P s (\i. group_mul grp g (x i))
              (\i. group_mul grp g (y i)) R h l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_transport_good] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `N:num` THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `a:G` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `group_mul (grp:G group) a g`) THEN
  ASM_SIMP_TAC[GROUP_MUL] THEN MATCH_MP_TAC(TAUT `(a <=> b) ==> a ==> b`) THEN
  MATCH_MP_TAC ABC_TRANSPORT_GOOD_LEAKS_EQ THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC]);;

(* Leakage estimate on the original lists. *)

let ABC_TRANSPORT_GOOD_EVENTUALLY_LEAKS = prove
 (`!(grp:G group) P (s:I->bool) x y R h l.
        (!i. i IN s
             ==> x i IN group_carrier grp /\ y i IN group_carrier grp) /\
        abc_transport_good grp P s x y R h l
        ==> ?N. !p. N <= p /\ prime p
                    ==> abc_transport_leaks p (P p) s x y R l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_transport_good] THEN STRIP_TAC THEN
  EXISTS_TAC `N:num` THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `group_id(grp:G group)`) THEN
  REWRITE_TAC[GROUP_ID] THEN MATCH_MP_TAC(TAUT `(a <=> b) ==> a ==> b`) THEN
  MATCH_MP_TAC ABC_TRANSPORT_GOOD_LEAKS_EQ THEN
  ASM_SIMP_TAC[GROUP_MUL_LID]);;
