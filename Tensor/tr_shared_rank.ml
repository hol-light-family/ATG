(* ========================================================================= *)
(* The rank of a matrix over a field and its detection by minors: a nonzero  *)
(* minor of size n gives rank at least n                                     *)
(* (TR_MATRIX_LE_RANK_OF_SUBMATRIX_DET_NE_ZERO).                             *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Matrices are those of Library/rmatrix.ml: over a ring r, rows indexed   *)
(*   by s:K->bool and columns by t:L->bool, a:K->L->A; only the entries on   *)
(*   s and t matter. Index sets are FINITE and the entries are in the        *)
(*   carrier by hypothesis, where a theorem needs it.                        *)
(* - The rank is the constant tr_matrix_rank r s t a: the least n such       *)
(*   that every minor of size m above n vanishes: rows f 0, ..., f(m-1) in   *)
(*   s, columns g 0, ..., g(m-1) in t, ring_det over the numbers below m;    *)
(*   so it is the largest size of a nonzero minor (0 has the empty minor,    *)
(*   of determinant 1 in a field). Over a field with t finite this is the    *)
(*   dimension of the column space; the main theorems assume field r and     *)
(*   FINITE t, some also FINITE s.                                           *)
(* - A minor on an index set is indexed by a finite set u:Q->bool, with      *)
(*   selections f, g of rows and columns.                                    *)
(* - Further properties of the rank, needed by the users of this file:       *)
(*   TR_MATRIX_RANK_LE_CARD_HEIGHT, TR_MATRIX_RANK_LE_OF_FACTOR (rank at     *)
(*   most CARD w if the matrix factors through w; with w the numbers below   *)
(*   d this is the factorization of tr_matrix_approx_low_rank in             *)
(*   Tensor/tr_matrix_approx_defs.ml) and TR_MATRIX_RANK_ONE.                *)
(* - Proofs: the minimal exists since a minor larger than CARD t has two     *)
(*   equal columns; a matrix that factors through w has rank at most CARD w  *)
(*   by Cauchy-Binet (RING_DET_RMATRIX_MUL_LOW_RANK).                        *)
(* Priority: num, ranks and sizes are natural numbers.                       *)
(* ========================================================================= *)
(* Pruned for this repository: 12 of the 30 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The rank: the largest size of a nonzero minor.                            *)
(* ------------------------------------------------------------------------- *)

let tr_matrix_rank = new_definition
 `tr_matrix_rank (r:A ring) (s:K->bool) (t:L->bool) (a:K->L->A) =
        minimal n. !m (f:num->K) (g:num->L).
                        n < m /\ (!i. i < m ==> f i IN s) /\
                        (!i. i < m ==> g i IN t)
                        ==> ring_det r {i | i < m} (\i j. a (f i) (g j)) =
                            ring_0 r`;;

(* ------------------------------------------------------------------------- *)
(* Detection of the rank by minors.                                          *)
(* ------------------------------------------------------------------------- *)

let TR_MATRIX_RANK_PIGEONHOLE = prove
 (`!(g:num->L) t m.
        FINITE t /\ CARD t < m /\ (!i. i < m ==> g i IN t)
        ==> ?i j. i < m /\ j < m /\ ~(i = j) /\ g i = g j`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`g:num->L`; `{i:num | i < m}`] CARD_IMAGE_INJ) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; IN_ELIM_THM] THEN
  MATCH_MP_TAC(TAUT `~q /\ (~p ==> r) ==> (p ==> q) ==> r`) THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`IMAGE (g:num->L) {i | i < m}`; `t:L->bool`] CARD_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN ASM_ARITH_TAC;
    MESON_TAC[]]);;

let TR_MATRIX_RANK_WIDTH_VANISH = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) (a:K->L->A) m f g.
        FINITE t /\ CARD t < m /\
        (!i. i < m ==> f i IN s) /\ (!i. i < m ==> g i IN t)
        ==> ring_det r {i | i < m} (\i j. a (f i) (g j)) = ring_0 r`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`g:num->L`; `t:L->bool`; `m:num`] TR_MATRIX_RANK_PIGEONHOLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC RING_DET_IDENTICAL_COLUMNS THEN
  MAP_EVERY EXISTS_TAC [`i:num`; `j:num`] THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM]);;

let TR_MATRIX_RANK_HEIGHT_VANISH = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) (a:K->L->A) m f g.
        FINITE s /\ CARD s < m /\
        (!i. i < m ==> f i IN s) /\ (!i. i < m ==> g i IN t)
        ==> ring_det r {i | i < m} (\i j. a (f i) (g j)) = ring_0 r`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:num->K`; `s:K->bool`; `m:num`] TR_MATRIX_RANK_PIGEONHOLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC RING_DET_IDENTICAL_ROWS THEN
  MAP_EVERY EXISTS_TAC [`i:num`; `j:num`] THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM]);;

let TR_MATRIX_RANK_MINIMAL = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) (a:K->L->A).
        FINITE t
        ==> (!m f g. tr_matrix_rank r s t a < m /\
                     (!i. i < m ==> f i IN s) /\ (!i. i < m ==> g i IN t)
                     ==> ring_det r {i | i < m} (\i j. a (f i) (g j)) =
                         ring_0 r) /\
            (!n. n < tr_matrix_rank r s t a
                 ==> ?m f g. n < m /\ (!i. i < m ==> f i IN s) /\
                             (!i. i < m ==> g i IN t) /\
                             ~(ring_det r {i | i < m} (\i j. a (f i) (g j)) =
                               ring_0 r))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPEC
   `\n. !m (f:num->K) (g:num->L).
          n < m /\ (!i. i < m ==> f i IN s) /\ (!i. i < m ==> g i IN t)
          ==> ring_det (r:A ring) {i | i < m} (\i j. (a:K->L->A) (f i) (g j)) =
              ring_0 r` MINIMAL) THEN
  REWRITE_TAC[GSYM tr_matrix_rank] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
  CONJ_TAC THENL
   [EXISTS_TAC `CARD(t:L->bool)` THEN
    ASM_SMT_TAC[TR_MATRIX_RANK_WIDTH_VANISH];
    REWRITE_TAC[NOT_FORALL_THM; NOT_IMP; GSYM CONJ_ASSOC] THEN
    DISCH_THEN ACCEPT_TAC]);;

let TR_MATRIX_RANK_VANISH = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) (a:K->L->A) m f g.
        FINITE t /\ tr_matrix_rank r s t a < m /\
        (!i. i < m ==> f i IN s) /\ (!i. i < m ==> g i IN t)
        ==> ring_det r {i | i < m} (\i j. a (f i) (g j)) = ring_0 r`,
  SMT_TAC[TR_MATRIX_RANK_MINIMAL]);;

let TR_MATRIX_RANK_LE_VANISH = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) (a:K->L->A) n.
        FINITE t /\
        (!m f g. n < m /\
                 (!i. i < m ==> f i IN s) /\ (!i. i < m ==> g i IN t)
                 ==> ring_det r {i | i < m} (\i j. a (f i) (g j)) = ring_0 r)
        ==> tr_matrix_rank r s t a <= n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL TR_MATRIX_RANK_MINIMAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `n:num` o CONJUNCT2) THEN
  ASM_SMT_TAC[]);;

let TR_MATRIX_DET_ENUM = prove
 (`!(r:A ring) (u:Q->bool).
        FINITE u
        ==> ?e. (!m. m < CARD u ==> e m IN u) /\
                (!x. x IN u ==> ?m. m < CARD u /\ e m = x) /\
                (!m n. m < CARD u /\ n < CARD u /\ e m = e n ==> m = n) /\
                (!b. ring_det r u b =
                     ring_det r {m | m < CARD u} (\i j. b (e i) (e j)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`u:Q->bool`; `CARD(u:Q->bool)`] HAS_SIZE_INDEX) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num->Q` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `e:num->Q` THEN
  SUBGOAL_THEN
   `!m n. m < CARD(u:Q->bool) /\ n < CARD u /\ (e:num->Q) m = e n ==> m = n`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:Q. x IN u ==> ?m. m < CARD u /\ (e:num->Q) m = x`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `b:Q->Q->A` THEN
  TRANS_TAC EQ_TRANS
   `ring_det (r:A ring) (IMAGE (e:num->Q) {m | m < CARD(u:Q->bool)}) b` THEN
  CONJ_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    MATCH_MP_TAC RING_DET_REINDEX THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM]]);;

let TR_MATRIX_LE_RANK_OF_SUBMATRIX_DET_NE_ZERO = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) (a:K->L->A) (u:Q->bool) f g.
        field r /\ FINITE t /\
        (!i j. i IN s /\ j IN t ==> a i j IN ring_carrier r) /\
        FINITE u /\ (!i. i IN u ==> f i IN s) /\ (!i. i IN u ==> g i IN t) /\
        ~(ring_det r u (\i j. a (f i) (g j)) = ring_0 r)
        ==> CARD u <= tr_matrix_rank r s t a`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_MATRIX_DET_ENUM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num->Q` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `~(ring_det (r:A ring) (u:Q->bool)
                  (\i j. (a:K->L->A) ((f:Q->K) i) ((g:Q->L) j)) =
                 ring_0 r)` THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:K->bool`; `t:L->bool`; `a:K->L->A`;
                 `CARD(u:Q->bool)`; `\i. (f:Q->K) ((e:num->Q) i)`;
                 `\i. (g:Q->L) ((e:num->Q) i)`] TR_MATRIX_RANK_VANISH) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Further properties of the rank, needed by the users of this file.         *)
(* ------------------------------------------------------------------------- *)

let TR_MATRIX_RANK_LE_CARD_HEIGHT = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) (a:K->L->A).
        field r /\ FINITE s /\ FINITE t /\
        (!i j. i IN s /\ j IN t ==> a i j IN ring_carrier r)
        ==> tr_matrix_rank r s t a <= CARD s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_MATRIX_RANK_LE_VANISH THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC TR_MATRIX_RANK_HEIGHT_VANISH THEN
  MAP_EVERY EXISTS_TAC [`s:K->bool`; `t:L->bool`] THEN ASM_REWRITE_TAC[]);;

let TR_MATRIX_RANK_LE_OF_FACTOR = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) (w:M->bool) (a:K->L->A) b c.
        FINITE t /\ FINITE w /\ b IN rmatrix r s w /\ c IN rmatrix r w t /\
        (!i j. i IN s /\ j IN t ==> a i j = rmatrix_mul r s w t b c i j)
        ==> tr_matrix_rank r s t a <= CARD w`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_MATRIX_RANK_LE_VANISH THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`m:num`; `f:num->K`; `g:num->L`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `{i:num | i < m}`; `w:M->bool`;
    `RESTRICTION {i:num | i < m}
       (\i. RESTRICTION (w:M->bool) (\k. (b:K->M->A) ((f:num->K) i) k))`;
    `RESTRICTION (w:M->bool)
       (\k. RESTRICTION {i:num | i < m} (\j. (c:M->L->A) k ((g:num->L) j)))`]
    RING_DET_RMATRIX_MUL_LOW_RANK) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; RMATRIX_RESTRICTION;
                  IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC RMATRIX_ENTRY THENL
     [MAP_EVERY EXISTS_TAC [`s:K->bool`; `w:M->bool`];
      MAP_EVERY EXISTS_TAC [`w:M->bool`; `t:L->bool`]] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC RING_DET_EQ THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[rmatrix_mul; RMATRIX_RESTRICTION_COMPONENT; IN_ELIM_THM] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN ASM_SMT_TAC[RESTRICTION]);;

let TR_MATRIX_RANK_ONE = prove
 (`!(r:A ring) (s:K->bool).
        field r /\ FINITE s
        ==> tr_matrix_rank r s s (rmatrix_1 r s) = CARD s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM LE_ANTISYM] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[TR_MATRIX_RANK_LE_CARD_HEIGHT; RMATRIX_ENTRY; RMATRIX_1];
    MP_TAC(ISPECL [`r:A ring`; `s:K->bool`; `s:K->bool`;
                   `rmatrix_1 (r:A ring) (s:K->bool)`; `s:K->bool`;
                   `\x:K. x`; `\x:K. x`]
      TR_MATRIX_LE_RANK_OF_SUBMATRIX_DET_NE_ZERO) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MESON_TAC[RMATRIX_ENTRY; RMATRIX_1];
      SUBGOAL_THEN
       `ring_det (r:A ring) s (\i j. rmatrix_1 r (s:K->bool) i j) =
        ring_det r s (\i j. if i = j then ring_1 r else ring_0 r)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC RING_DET_EQ THEN
        SIMP_TAC[rmatrix_1; RMATRIX_RESTRICTION_COMPONENT];
        ASM_SIMP_TAC[RING_DET_I; FIELD_NONTRIVIAL]]]]);;
