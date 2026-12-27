(* ========================================================================= *)
(* Abstract Wick expansion, block reversal and the canonical anticommutation *)
(* relations.  Normal ordering puts the creator part of the first field on   *)
(* the left and its annihilator part on the right; the product of two normal *)
(* products is the sum over the partial matchings of the two words of the    *)
(* signed products of the contraction scalars times the normal product of    *)
(* the unmatched fields.  The finite fermion creation and annihilation       *)
(* matrices on the subsets of the modes below N, with Laurent coefficients,  *)
(* realize the hypotheses.  Part of the shifted crossing proof.              *)
(*                                                                           *)
(*   tr_shared_spectral_books_fermion_normal r k c an l                      *)
(*                     the normal product of the word l, a matrix over the   *)
(*                     index set k with entries in r                         *)
(*   tr_shared_spectral_books_fermion_erase_idx j l                          *)
(*                     l with its element at position j removed              *)
(*   tr_shared_spectral_books_fermion_matching l r                           *)
(*                     the partial matchings of the words l and r            *)
(*   tr_shared_spectral_books_fermion_matching_residual l r m,               *)
(*   tr_shared_spectral_books_fermion_matching_weight rg kappa l r m         *)
(*                     the word of the unmatched fields, and the signed      *)
(*                     product of the contraction scalars, of the matching m *)
(*   tr_shared_spectral_books_fermion_wick_sum rg k kappa hh l r             *)
(*                     the sum over the matchings m of the weight of m times *)
(*                     the matrix hh of its residual                         *)
(*   tr_shared_spectral_books_fermion_fock_state n                           *)
(*                     the subsets of the modes below n                      *)
(*   tr_shared_spectral_books_fermion_creation rg n q,                       *)
(*   tr_shared_spectral_books_fermion_annihilation rg n q                    *)
(*                     the matrices of the exterior product and contraction  *)
(*                     at mode q                                             *)
(*   tr_shared_spectral_books_fermion_contraction_polynomial n f g,          *)
(*   tr_shared_spectral_books_fermion_creation_field n f,                    *)
(*   tr_shared_spectral_books_fermion_annihilation_field n f                 *)
(*                     the Laurent fields cut off at n modes                 *)
(*                                                                           *)
(* Main results: the Wick expansion                                          *)
(* (TR_SHARED_SPECTRAL_BOOKS_FERMION_WICK_NORMAL_MUL_NORMAL), the block      *)
(* reversal (_WICK_SUM_REVERSE), and the expansion for the Laurent fields at *)
(* a finite cutoff (_FINITE_NORMAL_MUL_NORMAL).                              *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - The algebra of the fields is the algebra of square matrices            *)
(*    rmatrix r k k over a ring r and a finite index set k                   *)
(*    (Library/rmatrix.ml).  The scalar action is rmatrix_cmul, the unit of  *)
(*    the algebra is rmatrix_1 and a scalar c is rmatrix_cmul c of it.       *)
(*  - The matchings of l and r are the finite set                            *)
(*    tr_shared_spectral_books_fermion_matching l r of lists m of num        *)
(*    option: m has one entry per field of l, NONE for an unmatched field    *)
(*    and SOME j when the field is matched with position j of the right word *)
(*    left after the earlier matches.  Sums over the matchings are ring_sum  *)
(*    over that set.  The reversal of a matching                             *)
(*    (tr_shared_spectral_books_fermion_matching_reverse, with _opt_suc,     *)
(*    _pair_at, _matching_edges, _left_rest, _right_rest) only serves the    *)
(*    proof of TR_SHARED_SPECTRAL_BOOKS_FERMION_WICK_SUM_REVERSE.            *)
(*  - The states with modes below n are the set                              *)
(*    tr_shared_spectral_books_fermion_fock_state n; removing and adding a   *)
(*    mode are DELETE and INSERT.                                            *)
(*  - The Laurent polynomial ring is tr_shared_spectral_books_laurent_ring   *)
(*    of Tensor/tr_shared_spectral_books_fermion.ml.                         *)
(*  - Auxiliary lemmas: TR_SHARED_SPECTRAL_BOOKS_FERMION_ANN_MUL_NORMAL, the *)
(*    swap lemmas (_NORMAL_SWAP_BASE, _NORMAL_SWAP_ADJACENT,                 *)
(*    _NORMAL_SWAP_BLOCKS, _NORMAL_APPEND_SWAP), the matching reversal       *)
(*    lemmas (_MATCHING_REVERSE_MEM, _REVERSE_REVERSE, _EDGES_REVERSE,       *)
(*    _WEIGHT_REVERSE, _REST_REVERSE), the anticommutation relations         *)
(*    (_ANNIHILATION_CREATION_CAR, _CREATION_ANTICOMMUTE,                    *)
(*    _ANNIHILATION_ANTICOMMUTE, _FIELD_MIXED_CAR,                           *)
(*    _CREATION_FIELD_ANTICOMMUTE, _ANNIHILATION_FIELD_ANTICOMMUTE).         *)
(*                                                                           *)
(* Arithmetic: num, int and ring terms. The file sets prioritize_int() in    *)
(* its preamble and annotates the types of its numeric variables anyway.     *)
(* ========================================================================= *)
(* Pruned for this repository: 131 of 132 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Library/rmatrix_cauchy_binet.ml";;
needs "Tensor/tr_shared_spectral_books_fermion.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
prioritize_int();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Normal-ordered products of fields.                                        *)
(* ------------------------------------------------------------------------- *)

let tr_shared_spectral_books_fermion_normal = new_recursive_definition list_RECURSION
 `(tr_shared_spectral_books_fermion_normal
     (r:A ring) (k:K->bool) (c:B->K->K->A) (an:B->K->K->A) [] =
     rmatrix_1 r k) /\
  (tr_shared_spectral_books_fermion_normal r k c an (CONS (f:B) l) =
     rmatrix_add r k k
       (rmatrix_mul r k k k (c f)
          (tr_shared_spectral_books_fermion_normal r k c an l))
       (rmatrix_cmul r k k (ring_pow r (ring_neg r (ring_1 r)) (LENGTH l))
          (rmatrix_mul r k k k
             (tr_shared_spectral_books_fermion_normal r k c an l) (an f))))`;;

(* ------------------------------------------------------------------------- *)
(* Partial matchings of the positions of two words.                          *)
(* ------------------------------------------------------------------------- *)

let tr_shared_spectral_books_fermion_erase_idx = new_recursive_definition list_RECURSION
 `(tr_shared_spectral_books_fermion_erase_idx (j:num) ([]:B list) = []) /\
  (tr_shared_spectral_books_fermion_erase_idx j (CONS (h:B) t) =
     if j = 0 then t
     else CONS h (tr_shared_spectral_books_fermion_erase_idx (j - 1) t))`;;

let tr_shared_spectral_books_fermion_matching = new_recursive_definition list_RECURSION
 `(tr_shared_spectral_books_fermion_matching ([]:B list) (r:B list) =
     {[]:(num option)list}) /\
  (tr_shared_spectral_books_fermion_matching (CONS (x:B) l) r =
     IMAGE (CONS NONE) (tr_shared_spectral_books_fermion_matching l r) UNION
     {CONS (SOME j) m | j < LENGTH r /\
                        m IN tr_shared_spectral_books_fermion_matching l
                               (tr_shared_spectral_books_fermion_erase_idx j r)})`;;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_FINITE_MATCHING = prove
 (`!(l:B list) (r:B list). FINITE(tr_shared_spectral_books_fermion_matching l r)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[tr_shared_spectral_books_fermion_matching; FINITE_SING] THEN
  GEN_TAC THEN REWRITE_TAC[FINITE_UNION] THEN ASM_SIMP_TAC[FINITE_IMAGE] THEN
  MP_TAC(ISPECL [`\j m. CONS (SOME j) (m:(num option)list)`;
                 `{j:num | j < LENGTH(r:B list)}`;
                 `\j. tr_shared_spectral_books_fermion_matching (t:B list)
                        (tr_shared_spectral_books_fermion_erase_idx j r)`]
    FINITE_PRODUCT_DEPENDENT) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_NIL = prove
 (`!(r:B list) (m:(num option)list).
        m IN tr_shared_spectral_books_fermion_matching [] r <=> m = []`,
  REWRITE_TAC[tr_shared_spectral_books_fermion_matching; IN_SING]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_CONS = prove
 (`!(x:B) (l:B list) (r:B list) (m:(num option)list).
        m IN tr_shared_spectral_books_fermion_matching (CONS x l) r <=>
        (?m'. m = CONS NONE m' /\ m' IN tr_shared_spectral_books_fermion_matching l r) \/
        (?j m'. m = CONS (SOME j) m' /\ j < LENGTH r /\
                m' IN tr_shared_spectral_books_fermion_matching l
                        (tr_shared_spectral_books_fermion_erase_idx j r))`,
  REWRITE_TAC[tr_shared_spectral_books_fermion_matching; IN_UNION; IN_IMAGE;
              IN_ELIM_THM] THEN
  MESON_TAC[]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_SELECT_EQ = prove
 (`!a:A. (@x. a = x) = a`,
  GEN_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN MESON_TAC[]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_SELECT_SOME = prove
 (`!j:num. (@k. SOME j = SOME k) = j`,
  REWRITE_TAC[option_INJ; TR_SHARED_SPECTRAL_BOOKS_FERMION_SELECT_EQ]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_MEM_ERASE_IDX = prove
 (`!(l:B list) (j:num) (y:B).
        MEM y (tr_shared_spectral_books_fermion_erase_idx j l) ==> MEM y l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[tr_shared_spectral_books_fermion_erase_idx; MEM] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[MEM] THEN
  ASM_MESON_TAC[]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_LENGTH_ERASE_IDX = prove
 (`!(l:B list) (j:num).
        j < LENGTH l
        ==> LENGTH (tr_shared_spectral_books_fermion_erase_idx j l) = LENGTH l - 1`,
  LIST_INDUCT_TAC THEN ASM_SMT_TAC[tr_shared_spectral_books_fermion_erase_idx; LENGTH]);;

let tr_shared_spectral_books_fermion_matching_residual = new_recursive_definition list_RECURSION
 `(tr_shared_spectral_books_fermion_matching_residual
     ([]:B list) (r:B list) (m:(num option)list) = r) /\
  (tr_shared_spectral_books_fermion_matching_residual (CONS (x:B) l) r m =
     if HD m = NONE
     then CONS x (tr_shared_spectral_books_fermion_matching_residual l r (TL m))
     else tr_shared_spectral_books_fermion_matching_residual l
            (tr_shared_spectral_books_fermion_erase_idx (@j. HD m = SOME j) r)
            (TL m))`;;

let tr_shared_spectral_books_fermion_matching_weight = new_recursive_definition list_RECURSION
 `(tr_shared_spectral_books_fermion_matching_weight
     (rg:A ring) (kappa:B->B->A) ([]:B list) (r:B list) (m:(num option)list) =
     ring_1 rg) /\
  (tr_shared_spectral_books_fermion_matching_weight rg kappa (CONS (x:B) l) r m =
     if HD m = NONE
     then tr_shared_spectral_books_fermion_matching_weight rg kappa l r (TL m)
     else let j = (@j. HD m = SOME j) in
          ring_mul rg
            (ring_mul rg (ring_pow rg (ring_neg rg (ring_1 rg)) (LENGTH l))
               (ring_mul rg (ring_pow rg (ring_neg rg (ring_1 rg)) j)
                  (kappa x (EL j r))))
            (tr_shared_spectral_books_fermion_matching_weight rg kappa l
               (tr_shared_spectral_books_fermion_erase_idx j r) (TL m)))`;;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_WEIGHT_CARRIER = prove
 (`!(rg:A ring) (kappa:B->B->A) (l:B list) (r:B list) (m:(num option)list).
        (!x y. kappa x y IN ring_carrier rg)
        ==> tr_shared_spectral_books_fermion_matching_weight rg kappa l r m IN
            ring_carrier rg`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[tr_shared_spectral_books_fermion_matching_weight; RING_1] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  RING_CARRIER_TAC THEN ASM_REWRITE_TAC[]);;

let tr_shared_spectral_books_fermion_wick_sum = new_definition
 `tr_shared_spectral_books_fermion_wick_sum
     (rg:A ring) (k:K->bool) (kappa:B->B->A) (hh:B list->K->K->A)
     (l:B list) (r:B list) =
  RESTRICTION k (\i. RESTRICTION k (\j.
    ring_sum rg (tr_shared_spectral_books_fermion_matching l r)
      (\m. ring_mul rg
             (tr_shared_spectral_books_fermion_matching_weight rg kappa l r m)
             (hh (tr_shared_spectral_books_fermion_matching_residual l r m)
                 i j))))`;;

(* ------------------------------------------------------------------------- *)
(* Exchanging the two blocks of the Wick sum, with the reoriented kernel,    *)
(* gives the sign of the block exchange.                                     *)
(* ------------------------------------------------------------------------- *)

let tr_shared_spectral_books_fermion_msum = new_definition
 `tr_shared_spectral_books_fermion_msum (rg:A ring) (k:K->bool) (s:B->bool)
     (f:B->K->K->A) =
  RESTRICTION k (\i. RESTRICTION k (\j. ring_sum rg s (\x. f x i j)))`;;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_RMATRIX = prove
 (`!(rg:A ring) (k:K->bool) (s:B->bool) (f:B->K->K->A).
        tr_shared_spectral_books_fermion_msum rg k s f IN rmatrix rg k k`,
  REWRITE_TAC[tr_shared_spectral_books_fermion_msum; RMATRIX_RESTRICTION; RING_SUM]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_COMPONENT = prove
 (`!(rg:A ring) (k:K->bool) (s:B->bool) (f:B->K->K->A) i j.
        i IN k /\ j IN k
        ==> tr_shared_spectral_books_fermion_msum rg k s f i j =
            ring_sum rg s (\x. f x i j)`,
  SIMP_TAC[tr_shared_spectral_books_fermion_msum; RESTRICTION]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_EQ = prove
 (`!(rg:A ring) (k:K->bool) (s:B->bool) (f:B->K->K->A) g.
        (!x. x IN s ==> f x = g x)
        ==> tr_shared_spectral_books_fermion_msum rg k s f =
            tr_shared_spectral_books_fermion_msum rg k s g`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_shared_spectral_books_fermion_msum] THEN
  AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_MUL_RIGHT = prove
 (`!(rg:A ring) (k:K->bool) (s:B->bool) (f:B->K->K->A) b.
        FINITE k /\ FINITE s /\ (!x. x IN s ==> f x IN rmatrix rg k k) /\
        b IN rmatrix rg k k
        ==> rmatrix_mul rg k k k (tr_shared_spectral_books_fermion_msum rg k s f) b =
            tr_shared_spectral_books_fermion_msum rg k s
              (\x. rmatrix_mul rg k k k (f x) b)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC(ISPECL [`rg:A ring`; `k:K->bool`; `k:K->bool`]
    RMATRIX_EQ) THEN
  REWRITE_TAC[RMATRIX_MUL; TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_RMATRIX] THEN
  MAP_EVERY X_GEN_TAC [`i:K`; `j:K`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RMATRIX_MUL_COMPONENT; TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_COMPONENT] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum rg k (\z. ring_sum rg s (\x. ring_mul rg ((f:B->K->K->A) x i z) ((b:K->K->A) z j)))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_COMPONENT; RING_SUM_RMUL;
     RMATRIX_ENTRY];
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
    ASM_SMT_TAC[RING_MUL; RMATRIX_ENTRY]]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_MUL_LEFT = prove
 (`!(rg:A ring) (k:K->bool) (s:B->bool) (f:B->K->K->A) a.
        FINITE k /\ FINITE s /\ (!x. x IN s ==> f x IN rmatrix rg k k) /\
        a IN rmatrix rg k k
        ==> rmatrix_mul rg k k k a (tr_shared_spectral_books_fermion_msum rg k s f) =
            tr_shared_spectral_books_fermion_msum rg k s
              (\x. rmatrix_mul rg k k k a (f x))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC(ISPECL [`rg:A ring`; `k:K->bool`; `k:K->bool`]
    RMATRIX_EQ) THEN
  REWRITE_TAC[RMATRIX_MUL; TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_RMATRIX] THEN
  MAP_EVERY X_GEN_TAC [`i:K`; `j:K`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RMATRIX_MUL_COMPONENT; TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_COMPONENT] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum rg k (\z. ring_sum rg s (\x. ring_mul rg ((a:K->K->A) i z) ((f:B->K->K->A) x z j)))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_COMPONENT; RING_SUM_LMUL;
     RMATRIX_ENTRY];
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
    ASM_SMT_TAC[RING_MUL; RMATRIX_ENTRY]]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_CMUL = prove
 (`!(rg:A ring) (k:K->bool) (s:B->bool) (f:B->K->K->A) c.
        FINITE s /\ c IN ring_carrier rg /\ (!x. x IN s ==> f x IN rmatrix rg k k)
        ==> rmatrix_cmul rg k k c (tr_shared_spectral_books_fermion_msum rg k s f) =
            tr_shared_spectral_books_fermion_msum rg k s
              (\x. rmatrix_cmul rg k k c (f x))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC(ISPECL [`rg:A ring`; `k:K->bool`; `k:K->bool`]
    RMATRIX_EQ) THEN
  ASM_SIMP_TAC[RMATRIX_CMUL; TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_RMATRIX] THEN
  MAP_EVERY X_GEN_TAC [`i:K`; `j:K`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RMATRIX_CMUL_COMPONENT; TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_COMPONENT] THEN
  ASM_SMT_TAC[RING_SUM_LMUL; RMATRIX_ENTRY]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_ADD = prove
 (`!(rg:A ring) (k:K->bool) (s:B->bool) (f:B->K->K->A) g.
        FINITE s /\ (!x. x IN s ==> f x IN rmatrix rg k k /\ g x IN rmatrix rg k k)
        ==> rmatrix_add rg k k (tr_shared_spectral_books_fermion_msum rg k s f)
              (tr_shared_spectral_books_fermion_msum rg k s g) =
            tr_shared_spectral_books_fermion_msum rg k s
              (\x. rmatrix_add rg k k (f x) (g x))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC(ISPECL [`rg:A ring`; `k:K->bool`; `k:K->bool`]
    RMATRIX_EQ) THEN
  ASM_SIMP_TAC[RMATRIX_ADD; TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_RMATRIX] THEN
  MAP_EVERY X_GEN_TAC [`i:K`; `j:K`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RMATRIX_ADD_COMPONENT; TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_COMPONENT] THEN
  ASM_SMT_TAC[RING_SUM_ADD; RMATRIX_ENTRY]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_SWAP = prove
 (`!(rg:A ring) (k:K->bool) (s:B->bool) (t:C->bool) (f:B->C->K->K->A).
        FINITE s /\ FINITE t /\
        (!x y. x IN s /\ y IN t ==> f x y IN rmatrix rg k k)
        ==> tr_shared_spectral_books_fermion_msum rg k s
              (\x. tr_shared_spectral_books_fermion_msum rg k t (f x)) =
            tr_shared_spectral_books_fermion_msum rg k t
              (\y. tr_shared_spectral_books_fermion_msum rg k s (\x. f x y))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC(ISPECL [`rg:A ring`; `k:K->bool`; `k:K->bool`]
    RMATRIX_EQ) THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_RMATRIX] THEN
  MAP_EVERY X_GEN_TAC [`i:K`; `j:K`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_COMPONENT] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[RMATRIX_ENTRY]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_SCALAR = prove
 (`!(rg:A ring) (k:K->bool) (s:B->bool) (c:B->A) a.
        FINITE s /\ a IN rmatrix rg k k /\ (!x. x IN s ==> c x IN ring_carrier rg)
        ==> tr_shared_spectral_books_fermion_msum rg k s
              (\x. rmatrix_cmul rg k k (c x) a) =
            rmatrix_cmul rg k k (ring_sum rg s c) a`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC(ISPECL [`rg:A ring`; `k:K->bool`; `k:K->bool`]
    RMATRIX_EQ) THEN
  ASM_SIMP_TAC[RMATRIX_CMUL; RING_SUM; TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_RMATRIX] THEN
  MAP_EVERY X_GEN_TAC [`i:K`; `j:K`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RMATRIX_CMUL_COMPONENT; TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_COMPONENT] THEN
  ASM_SMT_TAC[RING_SUM_RMUL; RMATRIX_ENTRY]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_0 = prove
 (`!(rg:A ring) (k:K->bool) (s:B->bool).
        tr_shared_spectral_books_fermion_msum rg k s (\x. rmatrix_0 rg k k) =
        rmatrix_0 rg k k`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC(ISPECL [`rg:A ring`; `k:K->bool`; `k:K->bool`]
    RMATRIX_EQ) THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_RMATRIX; RMATRIX_0] THEN
  SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_COMPONENT; RMATRIX_0_COMPONENT;
           RING_SUM_0]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_PRODUCT = prove
 (`!(rg:A ring) (k:K->bool) (I:B->bool) (J:C->bool) (v:B->A) (w:C->A)
    (P:B->K->K->A) (Q:C->K->K->A).
        FINITE k /\ FINITE I /\ FINITE J /\
        (!r. r IN I ==> v r IN ring_carrier rg /\ P r IN rmatrix rg k k) /\
        (!s. s IN J ==> w s IN ring_carrier rg /\ Q s IN rmatrix rg k k)
        ==> rmatrix_mul rg k k k
              (tr_shared_spectral_books_fermion_msum rg k I
                 (\r. rmatrix_cmul rg k k (v r) (P r)))
              (tr_shared_spectral_books_fermion_msum rg k J
                 (\s. rmatrix_cmul rg k k (w s) (Q s))) =
            tr_shared_spectral_books_fermion_msum rg k I
              (\r. tr_shared_spectral_books_fermion_msum rg k J
                     (\s. rmatrix_cmul rg k k (ring_mul rg (v r) (w s))
                            (rmatrix_mul rg k k k (P r) (Q s))))`,
  ASM_SMT_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_MUL_RIGHT; RMATRIX_CMUL;
    TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_RMATRIX; TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_EQ;
    TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_MUL_LEFT; RMATRIX_MUL_LCMUL; RMATRIX_MUL_RCMUL;
    RMATRIX_MUL; RMATRIX_CMUL_ASSOC]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_ANTICOMMUTATOR = prove
 (`!(rg:A ring) (k:K->bool) (I:B->bool) (v:B->A) (w:B->A)
    (P:B->K->K->A) (Q:B->K->K->A).
        FINITE k /\ FINITE I /\
        (!r. r IN I ==> v r IN ring_carrier rg /\ w r IN ring_carrier rg /\
                        P r IN rmatrix rg k k /\ Q r IN rmatrix rg k k)
        ==> rmatrix_add rg k k
              (rmatrix_mul rg k k k
                 (tr_shared_spectral_books_fermion_msum rg k I
                    (\r. rmatrix_cmul rg k k (v r) (P r)))
                 (tr_shared_spectral_books_fermion_msum rg k I
                    (\s. rmatrix_cmul rg k k (w s) (Q s))))
              (rmatrix_mul rg k k k
                 (tr_shared_spectral_books_fermion_msum rg k I
                    (\s. rmatrix_cmul rg k k (w s) (Q s)))
                 (tr_shared_spectral_books_fermion_msum rg k I
                    (\r. rmatrix_cmul rg k k (v r) (P r)))) =
            tr_shared_spectral_books_fermion_msum rg k I
              (\r. tr_shared_spectral_books_fermion_msum rg k I
                     (\s. rmatrix_cmul rg k k (ring_mul rg (v r) (w s))
                            (rmatrix_add rg k k (rmatrix_mul rg k k k (P r) (Q s))
                                                (rmatrix_mul rg k k k (Q s) (P r)))))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_PRODUCT] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_SWAP o
    rand o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RMATRIX_CMUL; RMATRIX_MUL; RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_ADD;
    TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_RMATRIX; TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_EQ;
    RMATRIX_CMUL; RMATRIX_MUL; RING_MUL; RMATRIX_CMUL_ADD_LDISTRIB; RING_MUL_SYM]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_DELTA = prove
 (`!(rg:A ring) (k:K->bool) (s:B->bool) (a:B) (f:B->K->K->A).
        f a IN rmatrix rg k k
        ==> tr_shared_spectral_books_fermion_msum rg k s
              (\x. if a = x then f x else rmatrix_0 rg k k) =
            if a IN s then f a else rmatrix_0 rg k k`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`rg:A ring`; `k:K->bool`; `k:K->bool`] RMATRIX_EQ) THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_RMATRIX] THEN CONJ_TAC THENL
   [COND_CASES_TAC THEN ASM_REWRITE_TAC[RMATRIX_0]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:K`; `j:K`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_COMPONENT] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum rg s (\x:B. if x = a then (f:B->K->K->A) a i j else ring_0 rg)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SMT_TAC[RMATRIX_0_COMPONENT];
    ASM_SMT_TAC[RING_SUM_DELTA; RMATRIX_ENTRY; RMATRIX_0_COMPONENT]]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_EMPTY = prove
 (`!(rg:A ring) (k:K->bool) (f:B->K->K->A).
        tr_shared_spectral_books_fermion_msum rg k {} f = rmatrix_0 rg k k`,
  REWRITE_TAC[tr_shared_spectral_books_fermion_msum; rmatrix_0; RING_SUM_CLAUSES]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_MDIST =
 [RMATRIX_ADD_LDISTRIB; RMATRIX_ADD_RDISTRIB; RMATRIX_MUL_LCMUL; RMATRIX_MUL_RCMUL;
  RMATRIX_CMUL_ADD_LDISTRIB; RMATRIX_CMUL_ASSOC; RMATRIX_MUL_ASSOC;
  RMATRIX_MUL_LID; RMATRIX_MUL_RID; RMATRIX_ADD; RMATRIX_CMUL; RMATRIX_MUL;
  RMATRIX_1; RMATRIX_0; RING_MUL; RING_NEG; RING_1; RING_ADD; RING_0; RING_POW;
  RING_OF_INT; FINITE_NUMSEG_LT; RING_DET; RING_SUM;
  RMATRIX_MUL_LZERO; RMATRIX_MUL_RZERO; RMATRIX_CMUL_RZERO; RMATRIX_CMUL_LZERO;
  RMATRIX_ADD_LZERO; RMATRIX_ADD_RZERO];;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_DEEP_SIMP_TAC thl =
  CONV_TAC(GEN_SIMPLIFY_CONV TOP_DEPTH_SQCONV (basic_ss []) 30 thl);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_MEMB_SIMP_TAC thl =
  let is_memb tm =
    match tm with
      Comb(Comb(Const("IN",_),_),Comb(Comb(Comb(Const("rmatrix",_),_),_),_)) -> true
    | Comb(Comb(Const("IN",_),_),Comb(Const("ring_carrier",_),_)) -> true
    | Comb(Const("FINITE",_),_) -> true
    | _ -> is_forall tm &&
           (match snd(strip_forall tm) with
              Comb(Comb(Const("IN",_),_),Comb(Comb(Comb(Const("rmatrix",_),_),_),_)) -> true
            | Comb(Comb(Const("IN",_),_),Comb(Const("ring_carrier",_),_)) -> true
            | _ -> false) in
  ASSUM_LIST(fun ths ->
    TR_SHARED_SPECTRAL_BOOKS_FERMION_DEEP_SIMP_TAC
      (TR_SHARED_SPECTRAL_BOOKS_FERMION_MDIST @ thl @ filter (is_memb o concl) ths));;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_MATRIX_ENTRY_RING_TAC : tactic =
  MATCH_MP_TAC(ISPECL [`rg:A ring`; `k:K->bool`; `k:K->bool`] RMATRIX_EQ) THEN
  TR_SHARED_SPECTRAL_BOOKS_FERMION_MEMB_SIMP_TAC [] THEN
  MAP_EVERY X_GEN_TAC [`i:K`; `j:K`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RMATRIX_ADD_COMPONENT; RMATRIX_CMUL_COMPONENT; RMATRIX_0_COMPONENT] THEN
  W(fun (asl,w) -> let th = RING_RULE w in
       MATCH_ACCEPT_TAC th ORELSE (fun g -> MATCH_MP_TAC th g)) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  TRY(MATCH_MP_TAC RMATRIX_ENTRY THEN EXISTS_TAC `k:K->bool` THEN EXISTS_TAC `k:K->bool` THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC)) THEN
  TR_SHARED_SPECTRAL_BOOKS_FERMION_MEMB_SIMP_TAC [];;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_RMATRIX_ADD_EQ_IMP = prove
 (`!(rg:A ring) (k:K->bool) (x:K->K->A) y z.
        FINITE k /\ x IN rmatrix rg k k /\ y IN rmatrix rg k k /\ z IN rmatrix rg k k /\
        rmatrix_add rg k k x y = z
        ==> x = rmatrix_add rg k k z (rmatrix_cmul rg k k (ring_neg rg (ring_1 rg)) y)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (SUBST1_TAC o SYM))))) THEN
  TR_SHARED_SPECTRAL_BOOKS_FERMION_MATRIX_ENTRY_RING_TAC);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_RMATRIX_MUL_MOVE = prove
 (`!(rg:A ring) (k:K->bool) (x:K->K->A) y w.
        rmatrix_mul rg k k k x y = w
        ==> !z. FINITE k /\ x IN rmatrix rg k k /\ y IN rmatrix rg k k /\
                z IN rmatrix rg k k
                ==> rmatrix_mul rg k k k (rmatrix_mul rg k k k z x) y =
                    rmatrix_mul rg k k k z w`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REPEAT STRIP_TAC THEN
  TR_SHARED_SPECTRAL_BOOKS_FERMION_MEMB_SIMP_TAC []);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_ALG_ANN_STEP = prove
 (`!(rg:A ring) (k:K->bool) a c n af kk s kap.
  FINITE k /\ (a:K->K->A) IN rmatrix rg k k /\ (c:K->K->A) IN rmatrix rg k k /\ (n:K->K->A) IN rmatrix rg k k /\ (af:K->K->A) IN rmatrix rg k k /\ (kk:K->K->A) IN rmatrix rg k k /\ (s:A) IN ring_carrier rg /\ (kap:A) IN ring_carrier rg /\
  (rmatrix_add (rg:A ring) (k:K->bool) k (rmatrix_mul (rg:A ring) (k:K->bool) k k ((a:K->K->A)) ((c:K->K->A))) (rmatrix_mul (rg:A ring) (k:K->bool) k k ((c:K->K->A)) ((a:K->K->A))) = rmatrix_cmul (rg:A ring) (k:K->bool) k ((kap:A)) (rmatrix_1 (rg:A ring) (k:K->bool))) /\ (rmatrix_add (rg:A ring) (k:K->bool) k (rmatrix_mul (rg:A ring) (k:K->bool) k k ((a:K->K->A)) ((af:K->K->A))) (rmatrix_mul (rg:A ring) (k:K->bool) k k ((af:K->K->A)) ((a:K->K->A))) = rmatrix_0 (rg:A ring) (k:K->bool) k) /\ (rmatrix_mul (rg:A ring) (k:K->bool) k k ((a:K->K->A)) ((n:K->K->A)) = rmatrix_add (rg:A ring) (k:K->bool) k (rmatrix_cmul (rg:A ring) (k:K->bool) k ((s:A)) (rmatrix_mul (rg:A ring) (k:K->bool) k k ((n:K->K->A)) ((a:K->K->A)))) ((kk:K->K->A)))
  ==> rmatrix_mul (rg:A ring) (k:K->bool) k k ((a:K->K->A)) (rmatrix_add (rg:A ring) (k:K->bool) k (rmatrix_mul (rg:A ring) (k:K->bool) k k ((c:K->K->A)) ((n:K->K->A))) (rmatrix_cmul (rg:A ring) (k:K->bool) k ((s:A)) (rmatrix_mul (rg:A ring) (k:K->bool) k k ((n:K->K->A)) ((af:K->K->A))))) =
      rmatrix_add (rg:A ring) (k:K->bool) k (rmatrix_cmul (rg:A ring) (k:K->bool) k (ring_neg (rg:A ring) (s:A)) (rmatrix_mul (rg:A ring) (k:K->bool) k k (rmatrix_add (rg:A ring) (k:K->bool) k (rmatrix_mul (rg:A ring) (k:K->bool) k k ((c:K->K->A)) ((n:K->K->A))) (rmatrix_cmul (rg:A ring) (k:K->bool) k ((s:A)) (rmatrix_mul (rg:A ring) (k:K->bool) k k ((n:K->K->A)) ((af:K->K->A))))) ((a:K->K->A)))) (rmatrix_add (rg:A ring) (k:K->bool) k (rmatrix_add (rg:A ring) (k:K->bool) k (rmatrix_cmul (rg:A ring) (k:K->bool) k ((kap:A)) ((n:K->K->A))) (rmatrix_cmul (rg:A ring) (k:K->bool) k (ring_neg (rg:A ring) (ring_1 rg)) (rmatrix_mul (rg:A ring) (k:K->bool) k k ((c:K->K->A)) ((kk:K->K->A))))) (rmatrix_cmul (rg:A ring) (k:K->bool) k ((s:A)) (rmatrix_mul (rg:A ring) (k:K->bool) k k ((kk:K->K->A)) ((af:K->K->A)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_SHARED_SPECTRAL_BOOKS_FERMION_RMATRIX_MUL_MOVE) THEN
  MP_TAC(ISPECL [`rg:A ring`; `k:K->bool`; `rmatrix_mul rg k k k (a:K->K->A) c`;
                 `rmatrix_mul rg k k k (c:K->K->A) a`;
                 `rmatrix_cmul rg k k (kap:A) (rmatrix_1 rg (k:K->bool))`]
    TR_SHARED_SPECTRAL_BOOKS_FERMION_RMATRIX_ADD_EQ_IMP) THEN
  MP_TAC(ISPECL [`rg:A ring`; `k:K->bool`; `rmatrix_mul rg k k k (a:K->K->A) af`;
                 `rmatrix_mul rg k k k (af:K->K->A) a`; `rmatrix_0 (rg:A ring) (k:K->bool) k`]
    TR_SHARED_SPECTRAL_BOOKS_FERMION_RMATRIX_ADD_EQ_IMP) THEN
  ASM_SIMP_TAC[RMATRIX_MUL; RMATRIX_0; RMATRIX_CMUL; RMATRIX_1] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP TR_SHARED_SPECTRAL_BOOKS_FERMION_RMATRIX_MUL_MOVE) THEN
  DISCH_TAC THEN
  ASSUM_LIST(fun ths -> TR_SHARED_SPECTRAL_BOOKS_FERMION_DEEP_SIMP_TAC
    (TR_SHARED_SPECTRAL_BOOKS_FERMION_MDIST @ ths)) THEN
  TR_SHARED_SPECTRAL_BOOKS_FERMION_MATRIX_ENTRY_RING_TAC);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_NORMAL_RMATRIX = prove
 (`!(rg:A ring) (k:K->bool) (c:B->K->K->A) (an:B->K->K->A) l.
        (!x. c x IN rmatrix rg k k) /\ (!x. an x IN rmatrix rg k k)
        ==> tr_shared_spectral_books_fermion_normal rg k c an l IN rmatrix rg k k`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[tr_shared_spectral_books_fermion_normal; RMATRIX_1] THEN
  STRIP_TAC THEN MATCH_MP_TAC RMATRIX_ADD THEN REWRITE_TAC[RMATRIX_MUL] THEN
  MATCH_MP_TAC RMATRIX_CMUL THEN REWRITE_TAC[RMATRIX_MUL] THEN
  MATCH_MP_TAC RING_POW THEN MATCH_MP_TAC RING_NEG THEN REWRITE_TAC[RING_1]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_NORMAL_RMATRIX_GEN = prove
 (`!(rg:A ring) (k:K->bool) (c:B->K->K->A) (an:B->K->K->A).
        (!x. c x IN rmatrix rg k k) /\ (!x. an x IN rmatrix rg k k)
        ==> !l. tr_shared_spectral_books_fermion_normal rg k c an l IN rmatrix rg k k`,
  MESON_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_NORMAL_RMATRIX]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_SIGN_SUC = prove
 (`!(rg:A ring) n.
        ring_pow rg (ring_neg rg (ring_1 rg)) (SUC n) =
        ring_neg rg (ring_pow rg (ring_neg rg (ring_1 rg)) n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_pow] THEN
  TR_SHARED_SPECTRAL_BOOKS_FERMION_DEEP_SIMP_TAC
   [RING_MUL_LNEG; RING_POW; RING_NEG; RING_1; RING_MUL_LID]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_SIGN_SQUARE = prove
 (`!(rg:A ring) n.
        ring_mul rg (ring_pow rg (ring_neg rg (ring_1 rg)) n)
                    (ring_pow rg (ring_neg rg (ring_1 rg)) n) = ring_1 rg`,
  GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[ring_pow] THEN SIMP_TAC[RING_MUL_LID; RING_1];
    REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_SIGN_SUC] THEN
    TR_SHARED_SPECTRAL_BOOKS_FERMION_DEEP_SIMP_TAC
     [RING_MUL_LNEG; RING_MUL_RNEG; RING_NEG_NEG; RING_POW; RING_NEG; RING_1; RING_MUL] THEN
    ASM_REWRITE_TAC[]]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_RING_SUM_LT_SUC_LEFT = prove
 (`!(rg:A ring) (f:num->A) n.
        f 0 IN ring_carrier rg
        ==> ring_sum rg {j | j < SUC n} f =
            ring_add rg (f 0) (ring_sum rg {j | j < n} (\j. f (SUC j)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{j:num | j < SUC n} = 0 INSERT IMAGE SUC {j | j < n}` SUBST1_TAC THENL
   [ASM_SMT_TAC[IN_IMAGE; num_CASES];
    ALL_TAC] THEN
  SIMP_TAC[RING_SUM_CLAUSES; FINITE_IMAGE; FINITE_NUMSEG_LT] THEN
  ASM_SMT_TAC[IN_IMAGE; RING_SUM_IMAGE; o_DEF]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_LT_SUC_LEFT = prove
 (`!(rg:A ring) (k:K->bool) (f:num->K->K->A) n.
        f 0 IN rmatrix rg k k
        ==> tr_shared_spectral_books_fermion_msum rg k {j | j < SUC n} f =
            rmatrix_add rg k k (f 0)
              (tr_shared_spectral_books_fermion_msum rg k {j | j < n} (\j. f (SUC j)))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`rg:A ring`; `k:K->bool`; `k:K->bool`] RMATRIX_EQ) THEN
  ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_RMATRIX; RMATRIX_ADD] THEN
  MAP_EVERY X_GEN_TAC [`i:K`; `j:K`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_COMPONENT; RMATRIX_ADD_COMPONENT] THEN
  ASM_SMT_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_RING_SUM_LT_SUC_LEFT; RMATRIX_ENTRY]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_CONTRACTIONS_CONS = prove
 (`!(rg:A ring) (k:K->bool) (c:B->K->K->A) (an:B->K->K->A) (kappa:B->B->A) (x:B) (f:B) (r:B list).
     FINITE k /\ (!x. c x IN rmatrix rg k k) /\ (!x. an x IN rmatrix rg k k) /\
     (!x y. kappa x y IN ring_carrier rg)
     ==> tr_shared_spectral_books_fermion_msum rg k {j | j < LENGTH (CONS f r)}
           (\j. rmatrix_cmul rg k k
                  (ring_mul rg (ring_pow rg (ring_neg rg (ring_1 rg)) j)
                     (kappa x (EL j (CONS f r))))
                  (tr_shared_spectral_books_fermion_normal rg k c an
                     (tr_shared_spectral_books_fermion_erase_idx j (CONS f r)))) =
         rmatrix_add rg k k
           (rmatrix_add rg k k
              (rmatrix_cmul rg k k (kappa x f) (tr_shared_spectral_books_fermion_normal rg k c an r))
              (rmatrix_cmul rg k k (ring_neg rg (ring_1 rg))
                 (rmatrix_mul rg k k k (c f)
                    (tr_shared_spectral_books_fermion_msum rg k {j | j < LENGTH r}
                       (\j. rmatrix_cmul rg k k
                              (ring_mul rg (ring_pow rg (ring_neg rg (ring_1 rg)) j)
                                 (kappa x (EL j r)))
                              (tr_shared_spectral_books_fermion_normal rg k c an
                                 (tr_shared_spectral_books_fermion_erase_idx j r)))))))
           (rmatrix_cmul rg k k (ring_pow rg (ring_neg rg (ring_1 rg)) (LENGTH r))
              (rmatrix_mul rg k k k
                 (tr_shared_spectral_books_fermion_msum rg k {j | j < LENGTH r}
                    (\j. rmatrix_cmul rg k k
                           (ring_mul rg (ring_pow rg (ring_neg rg (ring_1 rg)) j)
                              (kappa x (EL j r)))
                           (tr_shared_spectral_books_fermion_normal rg k c an
                              (tr_shared_spectral_books_fermion_erase_idx j r))))
                 (an f)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LENGTH] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_LT_SUC_LEFT o
    lhand o snd) THEN
  ANTS_TAC THENL
   [TR_SHARED_SPECTRAL_BOOKS_FERMION_MEMB_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_NORMAL_RMATRIX];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[EL; HD; TL; tr_shared_spectral_books_fermion_erase_idx; NOT_SUC; SUC_SUB1;
              RING_POW_0; TR_SHARED_SPECTRAL_BOOKS_FERMION_SIGN_SUC] THEN
  TR_SHARED_SPECTRAL_BOOKS_FERMION_MEMB_SIMP_TAC
   [TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_MUL_LEFT;
    TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_MUL_RIGHT;
    TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_CMUL; TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_ADD;
    GSYM RMATRIX_ADD_ASSOC; RING_MUL_LID; TR_SHARED_SPECTRAL_BOOKS_FERMION_NORMAL_RMATRIX;
    TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_RMATRIX] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_EQ THEN
  X_GEN_TAC `j:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  REWRITE_TAC[tr_shared_spectral_books_fermion_normal] THEN
  ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_LENGTH_ERASE_IDX] THEN
  SUBGOAL_THEN `ring_pow (rg:A ring) (ring_neg rg (ring_1 rg)) (LENGTH (r:B list)) =
                ring_neg rg (ring_pow rg (ring_neg rg (ring_1 rg)) (LENGTH r - 1))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_SIGN_SUC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rg:A ring`; `k:K->bool`; `c:B->K->K->A`; `an:B->K->K->A`]
    TR_SHARED_SPECTRAL_BOOKS_FERMION_NORMAL_RMATRIX_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  TR_SHARED_SPECTRAL_BOOKS_FERMION_MATRIX_ENTRY_RING_TAC);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_ANN_MUL_NORMAL = prove
 (`!(rg:A ring) (k:K->bool) (c:B->K->K->A) (an:B->K->K->A) (kappa:B->B->A) (x:B) (r:B list).
     FINITE k /\ (!x. c x IN rmatrix rg k k) /\ (!x. an x IN rmatrix rg k k) /\
     (!x y. kappa x y IN ring_carrier rg) /\
     (!x y. rmatrix_add rg k k (rmatrix_mul rg k k k (an x) (c y))
                               (rmatrix_mul rg k k k (c y) (an x)) =
            rmatrix_cmul rg k k (kappa x y) (rmatrix_1 rg k)) /\
     (!x y. rmatrix_add rg k k (rmatrix_mul rg k k k (an x) (an y))
                               (rmatrix_mul rg k k k (an y) (an x)) =
            rmatrix_0 rg k k)
     ==> rmatrix_mul rg k k k (an x) (tr_shared_spectral_books_fermion_normal rg k c an r) =
         rmatrix_add rg k k
           (rmatrix_cmul rg k k (ring_pow rg (ring_neg rg (ring_1 rg)) (LENGTH r))
              (rmatrix_mul rg k k k (tr_shared_spectral_books_fermion_normal rg k c an r) (an x)))
           (tr_shared_spectral_books_fermion_msum rg k {j | j < LENGTH r}
              (\j. rmatrix_cmul rg k k
                     (ring_mul rg (ring_pow rg (ring_neg rg (ring_1 rg)) j)
                        (kappa x (EL j r)))
                     (tr_shared_spectral_books_fermion_normal rg k c an
                        (tr_shared_spectral_books_fermion_erase_idx j r))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`r:B list`,`r:B list`) THEN
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[tr_shared_spectral_books_fermion_normal; LENGTH; ring_pow; CONJUNCT1 LT;
                EMPTY_GSPEC; TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_EMPTY] THEN
    TR_SHARED_SPECTRAL_BOOKS_FERMION_MEMB_SIMP_TAC[RMATRIX_CMUL_LID];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_CONTRACTIONS_CONS] THEN
  REWRITE_TAC[CONJUNCT2 tr_shared_spectral_books_fermion_normal; LENGTH;
              TR_SHARED_SPECTRAL_BOOKS_FERMION_SIGN_SUC] THEN
  MATCH_MP_TAC TR_SHARED_SPECTRAL_BOOKS_FERMION_ALG_ANN_STEP THEN
  ASM_REWRITE_TAC[] THEN
  TR_SHARED_SPECTRAL_BOOKS_FERMION_MEMB_SIMP_TAC
   [TR_SHARED_SPECTRAL_BOOKS_FERMION_NORMAL_RMATRIX;
    TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_RMATRIX]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_WICK_SUM_COMPONENT = prove
 (`!(rg:A ring) (k:K->bool) (kappa:B->B->A) (hh:B list->K->K->A) l r i j.
        i IN k /\ j IN k
        ==> tr_shared_spectral_books_fermion_wick_sum rg k kappa hh l r i j =
            ring_sum rg (tr_shared_spectral_books_fermion_matching l r)
              (\m. ring_mul rg
                     (tr_shared_spectral_books_fermion_matching_weight rg kappa l r m)
                     (hh (tr_shared_spectral_books_fermion_matching_residual l r m) i j))`,
  SIMP_TAC[tr_shared_spectral_books_fermion_wick_sum; RESTRICTION]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_WICK_SUM_RMATRIX = prove
 (`!(rg:A ring) (k:K->bool) (kappa:B->B->A) (hh:B list->K->K->A) l r.
        tr_shared_spectral_books_fermion_wick_sum rg k kappa hh l r IN rmatrix rg k k`,
  REWRITE_TAC[tr_shared_spectral_books_fermion_wick_sum; RMATRIX_RESTRICTION; RING_SUM]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_WICK_SUM_NIL = prove
 (`!(rg:A ring) (k:K->bool) (kappa:B->B->A) (hh:B list->K->K->A) r.
        hh r IN rmatrix rg k k
        ==> tr_shared_spectral_books_fermion_wick_sum rg k kappa hh [] r = hh r`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`rg:A ring`; `k:K->bool`; `k:K->bool`] RMATRIX_EQ) THEN
  ASM_REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_WICK_SUM_RMATRIX] THEN
  MAP_EVERY X_GEN_TAC [`i:K`; `j:K`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_WICK_SUM_COMPONENT] THEN
  ASM_SMT_TAC[tr_shared_spectral_books_fermion_matching; RING_SUM_SING;
    tr_shared_spectral_books_fermion_matching_weight;
    tr_shared_spectral_books_fermion_matching_residual; RMATRIX_ENTRY; RING_MUL_LID]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_RING_SUM_MATCHING_CONS = prove
 (`!(rg:A ring) (g:(num option)list->A) (x:B) (l:B list) (r:B list).
        (!m. g m IN ring_carrier rg)
        ==> ring_sum rg (tr_shared_spectral_books_fermion_matching (CONS x l) r) g =
            ring_add rg
              (ring_sum rg (tr_shared_spectral_books_fermion_matching l r)
                 (\m. g (CONS NONE m)))
              (ring_sum rg {j | j < LENGTH r}
                 (\j. ring_sum rg
                        (tr_shared_spectral_books_fermion_matching l
                           (tr_shared_spectral_books_fermion_erase_idx j r))
                        (\m. g (CONS (SOME j) m))))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[CONJUNCT2 tr_shared_spectral_books_fermion_matching] THEN
  SUBGOAL_THEN
   `{CONS (SOME j) m | j < LENGTH (r:B list) /\
                       m IN tr_shared_spectral_books_fermion_matching (l:B list)
                              (tr_shared_spectral_books_fermion_erase_idx j r)} =
    IMAGE (\(j,m). CONS (SOME j) m)
     {j,m | j IN {j | j < LENGTH r} /\
            m IN tr_shared_spectral_books_fermion_matching l
                   (tr_shared_spectral_books_fermion_erase_idx j r)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; EXISTS_PAIR_THM; IN_ELIM_THM; PAIR_EQ] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE {j,m | j IN {j | j < LENGTH (r:B list)} /\
                  m IN tr_shared_spectral_books_fermion_matching (l:B list)
                         (tr_shared_spectral_books_fermion_erase_idx j r)}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; TR_SHARED_SPECTRAL_BOOKS_FERMION_FINITE_MATCHING];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_UNION o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE; TR_SHARED_SPECTRAL_BOOKS_FERMION_FINITE_MATCHING] THEN
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_IMAGE; NOT_IN_EMPTY; EXISTS_PAIR_THM;
                IN_ELIM_THM] THEN
    SMT_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  BINOP_TAC THENL
   [ASM_SMT_TAC[RING_SUM_IMAGE; o_DEF];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_IMAGE; FORALL_PAIR_THM; CONS_11; option_INJ; PAIR_EQ] THEN
  ASM_SIMP_TAC[RING_SUM_SUM_PRODUCT; FINITE_NUMSEG_LT;
               TR_SHARED_SPECTRAL_BOOKS_FERMION_FINITE_MATCHING] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; o_THM]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_WICK_SUM_CONS = prove
 (`!(rg:A ring) (k:K->bool) (kappa:B->B->A) (hh:B list->K->K->A) (x:B) (l:B list) (r:B list).
        (!x y. kappa x y IN ring_carrier rg) /\ (!w. hh w IN rmatrix rg k k)
        ==> tr_shared_spectral_books_fermion_wick_sum rg k kappa hh (CONS x l) r =
            rmatrix_add rg k k
              (tr_shared_spectral_books_fermion_wick_sum rg k kappa (\w. hh (CONS x w)) l r)
              (tr_shared_spectral_books_fermion_msum rg k {j | j < LENGTH r}
                 (\j. rmatrix_cmul rg k k
                        (ring_mul rg (ring_pow rg (ring_neg rg (ring_1 rg)) (LENGTH l))
                           (ring_mul rg (ring_pow rg (ring_neg rg (ring_1 rg)) j)
                              (kappa x (EL j r))))
                        (tr_shared_spectral_books_fermion_wick_sum rg k kappa hh l
                           (tr_shared_spectral_books_fermion_erase_idx j r))))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`rg:A ring`; `k:K->bool`; `k:K->bool`] RMATRIX_EQ) THEN
  SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_WICK_SUM_RMATRIX; RMATRIX_ADD;
           TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_RMATRIX] THEN
  MAP_EVERY X_GEN_TAC [`i:K`; `j:K`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_WICK_SUM_COMPONENT; RMATRIX_ADD_COMPONENT;
               TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_COMPONENT] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TR_SHARED_SPECTRAL_BOOKS_FERMION_RING_SUM_MATCHING_CONS o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_MUL; TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_WEIGHT_CARRIER; RMATRIX_ENTRY];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[tr_shared_spectral_books_fermion_matching_weight;
              tr_shared_spectral_books_fermion_matching_residual; HD; TL;
              option_DISTINCT; TR_SHARED_SPECTRAL_BOOKS_FERMION_SELECT_SOME;
              LET_DEF; LET_END_DEF] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
  X_GEN_TAC `q:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RMATRIX_CMUL_COMPONENT; TR_SHARED_SPECTRAL_BOOKS_FERMION_WICK_SUM_COMPONENT] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_FINITE_MATCHING] THEN CONJ_TAC THENL
     [TR_SHARED_SPECTRAL_BOOKS_FERMION_MEMB_SIMP_TAC[];
      ASM_SMT_TAC[RING_MUL; TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_WEIGHT_CARRIER;
        RMATRIX_ENTRY]];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `m:(num option)list` THEN DISCH_TAC THEN
  BETA_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_ASSOC THEN
  ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_WEIGHT_CARRIER] THEN
  CONJ_TAC THENL [TR_SHARED_SPECTRAL_BOOKS_FERMION_MEMB_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[RMATRIX_ENTRY]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_RESIDUAL_LENGTH_PARITY = prove
 (`!(l:B list) (r:B list) (m:(num option)list).
        m IN tr_shared_spectral_books_fermion_matching l r
        ==> ?e. LENGTH (tr_shared_spectral_books_fermion_matching_residual l r m) + 2 * e =
                LENGTH l + LENGTH r`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[tr_shared_spectral_books_fermion_matching_residual; LENGTH] THEN
    REPEAT STRIP_TAC THEN EXISTS_TAC `0` THEN ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`r:B list`; `m:(num option)list`] THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_CONS] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[tr_shared_spectral_books_fermion_matching_residual; HD; TL;
                  option_DISTINCT; TR_SHARED_SPECTRAL_BOOKS_FERMION_SELECT_SOME; LENGTH] THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`r:B list`; `m':(num option)list`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN EXISTS_TAC `e:num` THEN ASM_ARITH_TAC;
    FIRST_X_ASSUM(MP_TAC o SPECL [`tr_shared_spectral_books_fermion_erase_idx j (r:B list)`;
                                  `m':(num option)list`]) THEN
    ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_LENGTH_ERASE_IDX] THEN
    STRIP_TAC THEN EXISTS_TAC `e + 1` THEN ASM_ARITH_TAC]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_SIGN_ADD = prove
 (`!(rg:A ring) m n.
        ring_pow rg (ring_neg rg (ring_1 rg)) (m + n) =
        ring_mul rg (ring_pow rg (ring_neg rg (ring_1 rg)) m)
                    (ring_pow rg (ring_neg rg (ring_1 rg)) n)`,
  SIMP_TAC[RING_POW_ADD; RING_NEG; RING_1]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_SIGN_EVEN = prove
 (`!(rg:A ring) n e.
        ring_pow rg (ring_neg rg (ring_1 rg)) (n + 2 * e) =
        ring_pow rg (ring_neg rg (ring_1 rg)) n`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES]; ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `n + 2 * SUC e = SUC(SUC(n + 2 * e))`;
              TR_SHARED_SPECTRAL_BOOKS_FERMION_SIGN_SUC] THEN
  TR_SHARED_SPECTRAL_BOOKS_FERMION_DEEP_SIMP_TAC[RING_NEG_NEG; RING_POW; RING_NEG; RING_1] THEN
  ASM_REWRITE_TAC[]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_RESIDUAL_SIGN = prove
 (`!(rg:A ring) (l:B list) (r:B list) (m:(num option)list).
        m IN tr_shared_spectral_books_fermion_matching l r
        ==> ring_pow rg (ring_neg rg (ring_1 rg))
              (LENGTH (tr_shared_spectral_books_fermion_matching_residual l r m)) =
            ring_mul rg (ring_pow rg (ring_neg rg (ring_1 rg)) (LENGTH l))
                        (ring_pow rg (ring_neg rg (ring_1 rg)) (LENGTH r))`,
  ASM_SMT_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_RESIDUAL_LENGTH_PARITY;
    TR_SHARED_SPECTRAL_BOOKS_FERMION_SIGN_ADD; TR_SHARED_SPECTRAL_BOOKS_FERMION_SIGN_EVEN]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_WICK_SUM_MSUM = prove
 (`!(rg:A ring) (k:K->bool) (kappa:B->B->A) (hh:B list->K->K->A) l r.
        tr_shared_spectral_books_fermion_wick_sum rg k kappa hh l r =
        tr_shared_spectral_books_fermion_msum rg k
          (tr_shared_spectral_books_fermion_matching l r)
          (\m. rmatrix_cmul rg k k
                 (tr_shared_spectral_books_fermion_matching_weight rg kappa l r m)
                 (hh (tr_shared_spectral_books_fermion_matching_residual l r m)))`,
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC(ISPECL [`rg:A ring`; `k:K->bool`; `k:K->bool`] RMATRIX_EQ) THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_WICK_SUM_RMATRIX;
              TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_RMATRIX] THEN
  SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_WICK_SUM_COMPONENT;
           TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_COMPONENT; RMATRIX_CMUL_COMPONENT]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_WICK_SUM_NORMAL_CONS = prove
 (`!(rg:A ring) (k:K->bool) (c:B->K->K->A) (an:B->K->K->A) (kappa:B->B->A) (x:B)
    (l:B list) (r:B list).
     FINITE k /\ (!x. c x IN rmatrix rg k k) /\ (!x. an x IN rmatrix rg k k) /\
     (!x y. kappa x y IN ring_carrier rg)
     ==> tr_shared_spectral_books_fermion_wick_sum rg k kappa
           (\w. tr_shared_spectral_books_fermion_normal rg k c an (CONS x w)) l r =
         rmatrix_add rg k k
           (rmatrix_mul rg k k k (c x)
              (tr_shared_spectral_books_fermion_wick_sum rg k kappa
                 (tr_shared_spectral_books_fermion_normal rg k c an) l r))
           (rmatrix_cmul rg k k
              (ring_mul rg (ring_pow rg (ring_neg rg (ring_1 rg)) (LENGTH l))
                           (ring_pow rg (ring_neg rg (ring_1 rg)) (LENGTH r)))
              (rmatrix_mul rg k k k
                 (tr_shared_spectral_books_fermion_wick_sum rg k kappa
                    (tr_shared_spectral_books_fermion_normal rg k c an) l r)
                 (an x)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_WICK_SUM_MSUM] THEN
  TR_SHARED_SPECTRAL_BOOKS_FERMION_MEMB_SIMP_TAC
   [TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_MUL_LEFT;
    TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_MUL_RIGHT;
    TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_CMUL; TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_ADD;
    TR_SHARED_SPECTRAL_BOOKS_FERMION_FINITE_MATCHING;
    TR_SHARED_SPECTRAL_BOOKS_FERMION_NORMAL_RMATRIX;
    TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_WEIGHT_CARRIER] THEN
  MATCH_MP_TAC TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_EQ THEN
  X_GEN_TAC `m:(num option)list` THEN DISCH_TAC THEN BETA_TAC THEN
  REWRITE_TAC[CONJUNCT2 tr_shared_spectral_books_fermion_normal] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP
   (ISPEC `rg:A ring` TR_SHARED_SPECTRAL_BOOKS_FERMION_RESIDUAL_SIGN)) THEN
  MP_TAC(ISPECL [`rg:A ring`; `k:K->bool`; `c:B->K->K->A`; `an:B->K->K->A`]
    TR_SHARED_SPECTRAL_BOOKS_FERMION_NORMAL_RMATRIX_GEN) THEN
  MP_TAC(SPEC_ALL TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_WEIGHT_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  TR_SHARED_SPECTRAL_BOOKS_FERMION_MATRIX_ENTRY_RING_TAC);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_WICK_NORMAL_MUL_NORMAL = prove
 (`!(rg:A ring) (k:K->bool) (c:B->K->K->A) (an:B->K->K->A) (kappa:B->B->A) (l:B list) (r:B list).
     FINITE (k:K->bool) /\ (!x. (c:B->K->K->A) x IN rmatrix (rg:A ring) k k) /\
     (!x. (an:B->K->K->A) x IN rmatrix rg k k) /\ (!x y. (kappa:B->B->A) x y IN ring_carrier rg) /\
     (!x y. rmatrix_add rg k k (rmatrix_mul rg k k k (an x) (c y))
                               (rmatrix_mul rg k k k (c y) (an x)) =
            rmatrix_cmul rg k k (kappa x y) (rmatrix_1 rg k)) /\
     (!x y. rmatrix_add rg k k (rmatrix_mul rg k k k (an x) (an y))
                               (rmatrix_mul rg k k k (an y) (an x)) =
            rmatrix_0 rg k k)
     ==> rmatrix_mul (rg:A ring) (k:K->bool) k k (tr_shared_spectral_books_fermion_normal (rg:A ring) (k:K->bool) (c:B->K->K->A) (an:B->K->K->A) (l:B list)) (tr_shared_spectral_books_fermion_normal (rg:A ring) (k:K->bool) (c:B->K->K->A) (an:B->K->K->A) (r:B list)) = tr_shared_spectral_books_fermion_wick_sum (rg:A ring) (k:K->bool) (kappa:B->B->A) (tr_shared_spectral_books_fermion_normal rg k c an) (l:B list) (r:B list)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SPEC_TAC(`r:B list`, `r:B list`) THEN SPEC_TAC(`l:B list`, `l:B list`) THEN
  LIST_INDUCT_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[CONJUNCT1 tr_shared_spectral_books_fermion_normal] THEN
    ASM_SIMP_TAC[RMATRIX_MUL_LID; TR_SHARED_SPECTRAL_BOOKS_FERMION_NORMAL_RMATRIX;
                 TR_SHARED_SPECTRAL_BOOKS_FERMION_WICK_SUM_NIL];
    POP_ASSUM(LABEL_TAC "ih")] THEN
  X_GEN_TAC `r:B list` THEN
  ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_WICK_SUM_CONS;
               TR_SHARED_SPECTRAL_BOOKS_FERMION_NORMAL_RMATRIX;
               TR_SHARED_SPECTRAL_BOOKS_FERMION_WICK_SUM_NORMAL_CONS] THEN
  REWRITE_TAC[CONJUNCT2 tr_shared_spectral_books_fermion_normal] THEN
  MP_TAC(ISPECL [`rg:A ring`; `k:K->bool`; `c:B->K->K->A`; `an:B->K->K->A`; `kappa:B->B->A`;
                 `h:B`; `r:B list`] TR_SHARED_SPECTRAL_BOOKS_FERMION_ANN_MUL_NORMAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "mv" o MATCH_MP TR_SHARED_SPECTRAL_BOOKS_FERMION_RMATRIX_MUL_MOVE) THEN
  REMOVE_THEN "ih" (fun ih -> REMOVE_THEN "mv" (fun mv ->
    TR_SHARED_SPECTRAL_BOOKS_FERMION_MEMB_SIMP_TAC
     [GSYM ih; mv; TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_MUL_LEFT;
      TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_CMUL; GSYM RMATRIX_ADD_ASSOC;
      TR_SHARED_SPECTRAL_BOOKS_FERMION_NORMAL_RMATRIX;
      TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_RMATRIX])));;

let tr_shared_spectral_books_fermion_opt_suc = new_recursive_definition option_RECURSION
 `(tr_shared_spectral_books_fermion_opt_suc NONE = NONE) /\
  (tr_shared_spectral_books_fermion_opt_suc (SOME (i:num)) = SOME (SUC i))`;;

let tr_shared_spectral_books_fermion_pair_at = new_recursive_definition num_RECURSION
 `(tr_shared_spectral_books_fermion_pair_at 0 (p:(num option)list) = CONS (SOME 0) p) /\
  (tr_shared_spectral_books_fermion_pair_at (SUC j) p =
     CONS (tr_shared_spectral_books_fermion_opt_suc (HD p))
          (tr_shared_spectral_books_fermion_pair_at j (TL p)))`;;

let tr_shared_spectral_books_fermion_matching_reverse =
  new_recursive_definition list_RECURSION
 `(tr_shared_spectral_books_fermion_matching_reverse ([]:B list) (r:B list)
     (m:(num option)list) = REPLICATE (LENGTH r) NONE) /\
  (tr_shared_spectral_books_fermion_matching_reverse (CONS (x:B) l) r m =
     if HD m = NONE
     then MAP tr_shared_spectral_books_fermion_opt_suc
            (tr_shared_spectral_books_fermion_matching_reverse l r (TL m))
     else tr_shared_spectral_books_fermion_pair_at (@j. HD m = SOME j)
            (tr_shared_spectral_books_fermion_matching_reverse l
               (tr_shared_spectral_books_fermion_erase_idx (@j. HD m = SOME j) r) (TL m)))`;;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_SKIP = prove
 (`!(l:B list) (r:B list) (x:B) (p:(num option)list).
        p IN tr_shared_spectral_books_fermion_matching l r
        ==> MAP tr_shared_spectral_books_fermion_opt_suc p IN
            tr_shared_spectral_books_fermion_matching l (CONS x r)`,
  LIST_INDUCT_TAC THENL
   [SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_NIL; MAP]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_CONS] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[MAP; tr_shared_spectral_books_fermion_opt_suc; CONS_11;
    GSYM option_DISTINCT; option_INJ; UNWIND_THM1] THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MAP_EVERY EXISTS_TAC
     [`SUC j`; `MAP tr_shared_spectral_books_fermion_opt_suc m'`] THEN
    ASM_SMT_TAC[LENGTH; tr_shared_spectral_books_fermion_erase_idx]]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_PAIR_AT = prove
 (`!(l:B list) (r:B list) (x:B) (j:num) (p:(num option)list).
        j < LENGTH l /\
        p IN tr_shared_spectral_books_fermion_matching
               (tr_shared_spectral_books_fermion_erase_idx j l) r
        ==> tr_shared_spectral_books_fermion_pair_at j p IN
            tr_shared_spectral_books_fermion_matching l (CONS x r)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[LENGTH; CONJUNCT1 LT]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`r:B list`; `x:B`; `j:num`; `p:(num option)list`] THEN
  STRUCT_CASES_TAC(SPEC `j:num` num_CASES) THEN
  REWRITE_TAC[tr_shared_spectral_books_fermion_erase_idx; NOT_SUC; SUC_SUB1; LENGTH;
              LT_SUC; LT_0; tr_shared_spectral_books_fermion_pair_at] THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_CONS; CONS_11; GSYM option_DISTINCT;
    option_INJ] THENL
   [STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`0`; `p:(num option)list`] THEN
    ASM_REWRITE_TAC[LENGTH; LT_0; tr_shared_spectral_books_fermion_erase_idx];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[HD; TL; tr_shared_spectral_books_fermion_opt_suc;
    GSYM option_DISTINCT; option_INJ; UNWIND_THM1] THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MAP_EVERY EXISTS_TAC [`SUC j`; `tr_shared_spectral_books_fermion_pair_at n m'`] THEN
    ASM_SMT_TAC[LENGTH; tr_shared_spectral_books_fermion_erase_idx]]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_NOCOLS = prove
 (`!l:B list. REPLICATE (LENGTH l) NONE IN tr_shared_spectral_books_fermion_matching l []`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[LENGTH; REPLICATE; TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_NIL;
                  TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_CONS; CONS_11;
                  GSYM option_DISTINCT; UNWIND_THM1]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_REVERSE_MEM = prove
 (`!(l:B list) (r:B list) (m:(num option)list).
        m IN tr_shared_spectral_books_fermion_matching l r
        ==> tr_shared_spectral_books_fermion_matching_reverse l r m IN
            tr_shared_spectral_books_fermion_matching r l`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[tr_shared_spectral_books_fermion_matching_reverse;
                TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_NOCOLS];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_CONS;
    tr_shared_spectral_books_fermion_matching_reverse;
      TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_SKIP;
    TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_PAIR_AT]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_REVERSE_SKIP = prove
 (`!(l:B list) (r:B list) (x:B) (p:(num option)list).
        p IN tr_shared_spectral_books_fermion_matching l r
        ==> tr_shared_spectral_books_fermion_matching_reverse l (CONS x r)
              (MAP tr_shared_spectral_books_fermion_opt_suc p) =
            CONS NONE (tr_shared_spectral_books_fermion_matching_reverse l r p)`,
  LIST_INDUCT_TAC THENL
   [SIMP_TAC[tr_shared_spectral_books_fermion_matching_reverse; LENGTH; REPLICATE];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`r:B list`; `x:B`; `p:(num option)list`] THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_CONS] THEN STRIP_TAC THEN
  ASM_SMT_TAC[MAP; tr_shared_spectral_books_fermion_opt_suc;
    tr_shared_spectral_books_fermion_matching_reverse; HD; TL; option_DISTINCT;
    TR_SHARED_SPECTRAL_BOOKS_FERMION_SELECT_SOME; tr_shared_spectral_books_fermion_erase_idx;
    NOT_SUC; SUC_SUB1; tr_shared_spectral_books_fermion_pair_at]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_REVERSE_PAIR_AT = prove
 (`!(l:B list) (r:B list) (x:B) (j:num) (p:(num option)list).
        j < LENGTH l /\
        p IN tr_shared_spectral_books_fermion_matching
               (tr_shared_spectral_books_fermion_erase_idx j l) r
        ==> tr_shared_spectral_books_fermion_matching_reverse l (CONS x r)
              (tr_shared_spectral_books_fermion_pair_at j p) =
            CONS (SOME j)
              (tr_shared_spectral_books_fermion_matching_reverse
                 (tr_shared_spectral_books_fermion_erase_idx j l) r p)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[LENGTH; CONJUNCT1 LT]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`r:B list`; `x:B`; `j:num`; `p:(num option)list`] THEN
  STRUCT_CASES_TAC(SPEC `j:num` num_CASES) THEN
  REWRITE_TAC[tr_shared_spectral_books_fermion_erase_idx; NOT_SUC; SUC_SUB1; LENGTH;
              LT_SUC; LT_0; tr_shared_spectral_books_fermion_pair_at] THENL
   [STRIP_TAC THEN
    REWRITE_TAC[tr_shared_spectral_books_fermion_matching_reverse; HD; TL;
                option_DISTINCT; TR_SHARED_SPECTRAL_BOOKS_FERMION_SELECT_SOME;
                tr_shared_spectral_books_fermion_erase_idx;
                tr_shared_spectral_books_fermion_pair_at];
    ALL_TAC] THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_CONS] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[HD; TL; tr_shared_spectral_books_fermion_opt_suc;
                  tr_shared_spectral_books_fermion_matching_reverse;
                  option_DISTINCT; TR_SHARED_SPECTRAL_BOOKS_FERMION_SELECT_SOME] THENL
   [ASM_SIMP_TAC[MAP; tr_shared_spectral_books_fermion_opt_suc];
    ASM_SMT_TAC[tr_shared_spectral_books_fermion_erase_idx;
      tr_shared_spectral_books_fermion_pair_at; tr_shared_spectral_books_fermion_opt_suc]]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_REVERSE_NOCOLS = prove
 (`!l:B list. tr_shared_spectral_books_fermion_matching_reverse l []
                (REPLICATE (LENGTH l) NONE) = []`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[tr_shared_spectral_books_fermion_matching_reverse; LENGTH; REPLICATE;
                  HD; TL; MAP]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_REVERSE_REVERSE = prove
 (`!(l:B list) (r:B list) (m:(num option)list).
        m IN tr_shared_spectral_books_fermion_matching l r
        ==> tr_shared_spectral_books_fermion_matching_reverse r l
              (tr_shared_spectral_books_fermion_matching_reverse l r m) = m`,
  LIST_INDUCT_TAC THENL
   [SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_NIL;
             tr_shared_spectral_books_fermion_matching_reverse;
             TR_SHARED_SPECTRAL_BOOKS_FERMION_REVERSE_NOCOLS];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_CONS;
    tr_shared_spectral_books_fermion_matching_reverse;
      TR_SHARED_SPECTRAL_BOOKS_FERMION_REVERSE_SKIP;
    TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_REVERSE_MEM;
    TR_SHARED_SPECTRAL_BOOKS_FERMION_REVERSE_PAIR_AT]);;

let tr_shared_spectral_books_fermion_matching_edges = new_recursive_definition list_RECURSION
 `(tr_shared_spectral_books_fermion_matching_edges [] = 0) /\
  (tr_shared_spectral_books_fermion_matching_edges (CONS (q:num option) m) =
     (if q = NONE then 0 else 1) + tr_shared_spectral_books_fermion_matching_edges m)`;;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_OPT_SUC_EQ_NONE = prove
 (`!q. tr_shared_spectral_books_fermion_opt_suc q = NONE <=> q = NONE`,
  MATCH_MP_TAC option_INDUCT THEN
  REWRITE_TAC[tr_shared_spectral_books_fermion_opt_suc; option_DISTINCT]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_EDGES_SKIP = prove
 (`!p. tr_shared_spectral_books_fermion_matching_edges
         (MAP tr_shared_spectral_books_fermion_opt_suc p) =
       tr_shared_spectral_books_fermion_matching_edges p`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[MAP; tr_shared_spectral_books_fermion_matching_edges;
                  TR_SHARED_SPECTRAL_BOOKS_FERMION_OPT_SUC_EQ_NONE]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_EDGES_PAIR_AT = prove
 (`!j p. j <= LENGTH p
         ==> tr_shared_spectral_books_fermion_matching_edges
               (tr_shared_spectral_books_fermion_pair_at j p) =
             tr_shared_spectral_books_fermion_matching_edges p + 1`,
  INDUCT_TAC THENL
   [ASM_SMT_TAC[tr_shared_spectral_books_fermion_pair_at;
     tr_shared_spectral_books_fermion_matching_edges];
    ALL_TAC] THEN
  ASM_SMT_TAC[LENGTH; tr_shared_spectral_books_fermion_pair_at;
    tr_shared_spectral_books_fermion_matching_edges;
    TR_SHARED_SPECTRAL_BOOKS_FERMION_OPT_SUC_EQ_NONE]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_EDGES_NOCOLS = prove
 (`!n. tr_shared_spectral_books_fermion_matching_edges (REPLICATE n NONE) = 0`,
  INDUCT_TAC THEN
  ASM_REWRITE_TAC[REPLICATE; tr_shared_spectral_books_fermion_matching_edges] THEN
  ARITH_TAC);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_LENGTH = prove
 (`!(l:B list) (r:B list) (m:(num option)list).
        m IN tr_shared_spectral_books_fermion_matching l r ==> LENGTH m = LENGTH l`,
  LIST_INDUCT_TAC THENL
   [SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_NIL; LENGTH]; ALL_TAC] THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_CONS] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[LENGTH; SUC_INJ] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_EDGES_REVERSE = prove
 (`!(l:B list) (r:B list) (m:(num option)list).
        m IN tr_shared_spectral_books_fermion_matching l r
        ==> tr_shared_spectral_books_fermion_matching_edges
              (tr_shared_spectral_books_fermion_matching_reverse l r m) =
            tr_shared_spectral_books_fermion_matching_edges m`,
  LIST_INDUCT_TAC THENL
   [SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_NIL;
             tr_shared_spectral_books_fermion_matching_reverse;
             TR_SHARED_SPECTRAL_BOOKS_FERMION_EDGES_NOCOLS;
             tr_shared_spectral_books_fermion_matching_edges];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_CONS;
    tr_shared_spectral_books_fermion_matching_reverse; TR_SHARED_SPECTRAL_BOOKS_FERMION_SELECT_SOME;
    tr_shared_spectral_books_fermion_matching_edges; TR_SHARED_SPECTRAL_BOOKS_FERMION_EDGES_SKIP;
    TR_SHARED_SPECTRAL_BOOKS_FERMION_EDGES_PAIR_AT;
    TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_LENGTH;
    TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_REVERSE_MEM;
    TR_SHARED_SPECTRAL_BOOKS_FERMION_LENGTH_ERASE_IDX]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_EDGES_LE = prove
 (`!(l:B list) (r:B list) (m:(num option)list).
        m IN tr_shared_spectral_books_fermion_matching l r
        ==> tr_shared_spectral_books_fermion_matching_edges m <= LENGTH l /\
            tr_shared_spectral_books_fermion_matching_edges m <= LENGTH r`,
  LIST_INDUCT_TAC THENL
   [SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_NIL;
             tr_shared_spectral_books_fermion_matching_edges; LE_0];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_CONS;
    tr_shared_spectral_books_fermion_matching_edges; LENGTH;
    TR_SHARED_SPECTRAL_BOOKS_FERMION_LENGTH_ERASE_IDX]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_SCALAR_RING_TAC : tactic =
  W(fun (asl,w) -> let th = RING_RULE w in MATCH_ACCEPT_TAC th ORELSE (fun g -> MATCH_MP_TAC th g)) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  TR_SHARED_SPECTRAL_BOOKS_FERMION_MEMB_SIMP_TAC
    [TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_WEIGHT_CARRIER];;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_WEIGHT_SKIP = prove
 (`!(rg:A ring) (kappa:B->B->A) (l:B list) (r:B list) (x:B) (p:(num option)list).
        (!x y. kappa x y IN ring_carrier rg) /\
        p IN tr_shared_spectral_books_fermion_matching l r
        ==> tr_shared_spectral_books_fermion_matching_weight rg kappa l (CONS x r)
              (MAP tr_shared_spectral_books_fermion_opt_suc p) =
            ring_mul rg (ring_pow rg (ring_neg rg (ring_1 rg))
                           (tr_shared_spectral_books_fermion_matching_edges p))
                        (tr_shared_spectral_books_fermion_matching_weight rg kappa l r p)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THENL
   [SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_NIL;
     tr_shared_spectral_books_fermion_matching_weight;
             tr_shared_spectral_books_fermion_matching_edges; ring_pow;
             RING_MUL_LID; RING_1];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`r:B list`; `x:B`; `p:(num option)list`] THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_CONS] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[MAP; tr_shared_spectral_books_fermion_opt_suc;
                  tr_shared_spectral_books_fermion_matching_weight; HD; TL;
                  option_DISTINCT; TR_SHARED_SPECTRAL_BOOKS_FERMION_SELECT_SOME;
                  LET_DEF; LET_END_DEF; tr_shared_spectral_books_fermion_matching_edges] THENL
   [ASM_SIMP_TAC[ADD_CLAUSES]; ALL_TAC] THEN
  REWRITE_TAC[tr_shared_spectral_books_fermion_erase_idx; NOT_SUC; SUC_SUB1; EL; TL] THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[ARITH_RULE `1 + e = SUC e`; TR_SHARED_SPECTRAL_BOOKS_FERMION_SIGN_SUC] THEN
  TR_SHARED_SPECTRAL_BOOKS_FERMION_SCALAR_RING_TAC);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_WEIGHT_PAIR_AT = prove
 (`!(rg:A ring) (kappa:B->B->A) (l:B list) (r:B list) (x:B) (j:num) (p:(num option)list).
        (!x y. kappa x y IN ring_carrier rg) /\ j < LENGTH l /\
        p IN tr_shared_spectral_books_fermion_matching
               (tr_shared_spectral_books_fermion_erase_idx j l) r
        ==> tr_shared_spectral_books_fermion_matching_weight rg kappa l (CONS x r)
              (tr_shared_spectral_books_fermion_pair_at j p) =
            ring_mul rg
              (ring_mul rg (ring_pow rg (ring_neg rg (ring_1 rg)) (LENGTH l - (j + 1)))
                           (kappa (EL j l) x))
              (tr_shared_spectral_books_fermion_matching_weight rg kappa
                 (tr_shared_spectral_books_fermion_erase_idx j l) r p)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[LENGTH; CONJUNCT1 LT]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`r:B list`; `x:B`; `j:num`; `p:(num option)list`] THEN
  STRUCT_CASES_TAC(SPEC `j:num` num_CASES) THEN
  REWRITE_TAC[tr_shared_spectral_books_fermion_erase_idx; NOT_SUC; SUC_SUB1; LENGTH;
              LT_SUC; LT_0; tr_shared_spectral_books_fermion_pair_at] THENL
   [STRIP_TAC THEN
    REWRITE_TAC[tr_shared_spectral_books_fermion_matching_weight; HD; TL;
                option_DISTINCT; TR_SHARED_SPECTRAL_BOOKS_FERMION_SELECT_SOME;
                LET_DEF; LET_END_DEF; EL; tr_shared_spectral_books_fermion_erase_idx;
                ring_pow; ARITH_RULE `SUC n - (0 + 1) = n`] THEN
    TR_SHARED_SPECTRAL_BOOKS_FERMION_SCALAR_RING_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_CONS] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[HD; tr_shared_spectral_books_fermion_opt_suc;
                  tr_shared_spectral_books_fermion_matching_weight;
                  option_DISTINCT; TR_SHARED_SPECTRAL_BOOKS_FERMION_SELECT_SOME;
                  LET_DEF; LET_END_DEF; EL; TL;
                  ARITH_RULE `SUC m - (SUC n + 1) = m - (n + 1)`] THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[tr_shared_spectral_books_fermion_erase_idx; NOT_SUC; SUC_SUB1] THEN
  ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_LENGTH_ERASE_IDX] THEN
  SUBGOAL_THEN `ring_pow (rg:A ring) (ring_neg rg (ring_1 rg)) (LENGTH (t:B list)) =
                ring_neg rg (ring_pow rg (ring_neg rg (ring_1 rg)) (LENGTH t - 1))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_SIGN_SUC];
    ALL_TAC] THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_SIGN_SUC] THEN
  TR_SHARED_SPECTRAL_BOOKS_FERMION_SCALAR_RING_TAC);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_WEIGHT_NOCOLS = prove
 (`!(rg:A ring) (kappa:B->B->A) (l:B list).
        tr_shared_spectral_books_fermion_matching_weight rg kappa l []
          (REPLICATE (LENGTH l) NONE) = ring_1 rg`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[tr_shared_spectral_books_fermion_matching_weight; LENGTH; REPLICATE;
                  HD; TL]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_SIGN_SKIP_LEMMA = prove
 (`!(rg:A ring) e l rr.
        e <= l /\ e <= rr
        ==> ring_mul rg (ring_pow rg (ring_neg rg (ring_1 rg)) e)
              (ring_pow rg (ring_neg rg (ring_1 rg)) (l * rr + (l - e) * (rr - e))) =
            ring_pow rg (ring_neg rg (ring_1 rg)) (SUC l * rr + (SUC l - e) * (rr - e))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM TR_SHARED_SPECTRAL_BOOKS_FERMION_SIGN_ADD] THEN
  SUBGOAL_THEN `SUC l * rr + (SUC l - e) * (rr - e) =
                (e + l * rr + (l - e) * (rr - e)) + 2 * (rr - e)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `e <= l:num` THEN UNDISCH_TAC `e <= rr:num` THEN
    REWRITE_TAC[LE_EXISTS] THEN
    DISCH_THEN(X_CHOOSE_THEN `d1:num` SUBST1_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `d2:num` SUBST1_TAC) THEN
    REWRITE_TAC[ARITH_RULE `(e + d:num) - e = d`; ARITH_RULE `SUC(e + d) - e = SUC d`] THEN
    REWRITE_TAC[ADD1] THEN CONV_TAC NUM_RING;
    REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_SIGN_EVEN]]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_SIGN_PAIR_LEMMA = prove
 (`!(rg:A ring) l tt j xx.
        j <= tt
        ==> ring_mul rg (ring_pow rg (ring_neg rg (ring_1 rg)) (SUC l * SUC tt + xx))
              (ring_mul rg (ring_pow rg (ring_neg rg (ring_1 rg)) l)
                           (ring_pow rg (ring_neg rg (ring_1 rg)) j)) =
            ring_neg rg (ring_mul rg (ring_pow rg (ring_neg rg (ring_1 rg)) (tt - j))
                           (ring_pow rg (ring_neg rg (ring_1 rg)) (l * tt + xx)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM TR_SHARED_SPECTRAL_BOOKS_FERMION_SIGN_ADD] THEN
  REWRITE_TAC[GSYM TR_SHARED_SPECTRAL_BOOKS_FERMION_SIGN_SUC] THEN
  ASM_SMT_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_SIGN_EVEN]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_WEIGHT_REVERSE = prove
 (`!(rg:A ring) (kappa:B->B->A) (l:B list) (r:B list) (m:(num option)list).
     (!x y. kappa x y IN ring_carrier rg) /\
     m IN tr_shared_spectral_books_fermion_matching l r
     ==> tr_shared_spectral_books_fermion_matching_weight rg
           (\x y. ring_neg rg (kappa y x)) r l
           (tr_shared_spectral_books_fermion_matching_reverse l r m) =
         ring_mul rg
           (ring_pow rg (ring_neg rg (ring_1 rg))
              (LENGTH l * LENGTH r +
               (LENGTH l - tr_shared_spectral_books_fermion_matching_edges m) *
               (LENGTH r - tr_shared_spectral_books_fermion_matching_edges m)))
           (tr_shared_spectral_books_fermion_matching_weight rg kappa l r m)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THENL
   [SIMP_TAC[tr_shared_spectral_books_fermion_matching_reverse;
             TR_SHARED_SPECTRAL_BOOKS_FERMION_WEIGHT_NOCOLS;
             tr_shared_spectral_books_fermion_matching_weight;
             LENGTH; MULT_CLAUSES;
             SUB_0; ADD_CLAUSES; ring_pow; RING_MUL_LID; RING_1];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`r:B list`; `m:(num option)list`] THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_CONS] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[tr_shared_spectral_books_fermion_matching_reverse; HD; TL;
                  option_DISTINCT; TR_SHARED_SPECTRAL_BOOKS_FERMION_SELECT_SOME;
                  tr_shared_spectral_books_fermion_matching_weight; LET_DEF; LET_END_DEF;
                  tr_shared_spectral_books_fermion_matching_edges; LENGTH; ADD_CLAUSES] THENL
   [ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_WEIGHT_SKIP; RING_NEG;
     TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_REVERSE_MEM] THEN
  ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_EDGES_REVERSE] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TR_SHARED_SPECTRAL_BOOKS_FERMION_EDGES_LE) THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM TR_SHARED_SPECTRAL_BOOKS_FERMION_SIGN_SKIP_LEMMA] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC(GSYM RING_MUL_ASSOC) THEN
  TR_SHARED_SPECTRAL_BOOKS_FERMION_MEMB_SIMP_TAC
   [TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_WEIGHT_CARRIER];
    (ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_WEIGHT_PAIR_AT; RING_NEG;
      TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_REVERSE_MEM] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`tr_shared_spectral_books_fermion_erase_idx j (r:B list)`;
                                `m':(num option)list`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_LENGTH_ERASE_IDX] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TR_SHARED_SPECTRAL_BOOKS_FERMION_EDGES_LE) THEN
  ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_LENGTH_ERASE_IDX] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?tt. LENGTH (r:B list) = SUC tt` (X_CHOOSE_THEN `tt:num` SUBST_ALL_TAC) THENL
   [EXISTS_TAC `LENGTH (r:B list) - 1` THEN UNDISCH_TAC `j < LENGTH (r:B list)` THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[SUC_SUB1; ARITH_RULE `SUC a - (b + 1) = a - b`;
              ARITH_RULE `SUC a - (1 + b) = a - b`]) THEN
    (MP_TAC(ISPECL [`rg:A ring`; `LENGTH (t:B list)`; `tt:num`; `j:num`;
                 `(LENGTH (t:B list) - tr_shared_spectral_books_fermion_matching_edges m') *
                  (tt - tr_shared_spectral_books_fermion_matching_edges m')`]
    TR_SHARED_SPECTRAL_BOOKS_FERMION_SIGN_PAIR_LEMMA) THEN
  ANTS_TAC THENL [UNDISCH_TAC `j < SUC tt` THEN ARITH_TAC; ALL_TAC] THEN
  TR_SHARED_SPECTRAL_BOOKS_FERMION_SCALAR_RING_TAC)]);;

let tr_shared_spectral_books_fermion_left_rest = new_recursive_definition list_RECURSION
 `(tr_shared_spectral_books_fermion_left_rest ([]:B list) (r:B list) (m:(num option)list) = []) /\
  (tr_shared_spectral_books_fermion_left_rest (CONS (x:B) l) r m =
     if HD m = NONE then CONS x (tr_shared_spectral_books_fermion_left_rest l r (TL m))
     else tr_shared_spectral_books_fermion_left_rest l
            (tr_shared_spectral_books_fermion_erase_idx (@j. HD m = SOME j) r) (TL m))`;;

let tr_shared_spectral_books_fermion_right_rest = new_recursive_definition list_RECURSION
 `(tr_shared_spectral_books_fermion_right_rest ([]:B list) (r:B list) (m:(num option)list) = r) /\
  (tr_shared_spectral_books_fermion_right_rest (CONS (x:B) l) r m =
     if HD m = NONE then tr_shared_spectral_books_fermion_right_rest l r (TL m)
     else tr_shared_spectral_books_fermion_right_rest l
            (tr_shared_spectral_books_fermion_erase_idx (@j. HD m = SOME j) r) (TL m))`;;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_RESIDUAL_APPEND = prove
 (`!(l:B list) (r:B list) (m:(num option)list).
        tr_shared_spectral_books_fermion_matching_residual l r m =
        APPEND (tr_shared_spectral_books_fermion_left_rest l r m)
               (tr_shared_spectral_books_fermion_right_rest l r m)`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[tr_shared_spectral_books_fermion_matching_residual;
                  tr_shared_spectral_books_fermion_left_rest;
                  tr_shared_spectral_books_fermion_right_rest; APPEND] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[APPEND]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_REST_SKIP = prove
 (`!(l:B list) (r:B list) (x:B) (p:(num option)list).
        p IN tr_shared_spectral_books_fermion_matching l r
        ==> tr_shared_spectral_books_fermion_left_rest l (CONS x r)
              (MAP tr_shared_spectral_books_fermion_opt_suc p) =
            tr_shared_spectral_books_fermion_left_rest l r p /\
            tr_shared_spectral_books_fermion_right_rest l (CONS x r)
              (MAP tr_shared_spectral_books_fermion_opt_suc p) =
            CONS x (tr_shared_spectral_books_fermion_right_rest l r p)`,
  LIST_INDUCT_TAC THENL
   [SIMP_TAC[tr_shared_spectral_books_fermion_left_rest;
             tr_shared_spectral_books_fermion_right_rest];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`r:B list`; `x:B`; `p:(num option)list`] THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_CONS] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[MAP; tr_shared_spectral_books_fermion_opt_suc; HD; TL;
                  tr_shared_spectral_books_fermion_left_rest;
                  tr_shared_spectral_books_fermion_right_rest;
                  option_DISTINCT; TR_SHARED_SPECTRAL_BOOKS_FERMION_SELECT_SOME] THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[tr_shared_spectral_books_fermion_erase_idx; NOT_SUC; SUC_SUB1] THEN
  ASM_SIMP_TAC[]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_REST_PAIR_AT = prove
 (`!(l:B list) (r:B list) (x:B) (j:num) (p:(num option)list).
        j < LENGTH l /\
        p IN tr_shared_spectral_books_fermion_matching
               (tr_shared_spectral_books_fermion_erase_idx j l) r
        ==> tr_shared_spectral_books_fermion_left_rest l (CONS x r)
              (tr_shared_spectral_books_fermion_pair_at j p) =
            tr_shared_spectral_books_fermion_left_rest
              (tr_shared_spectral_books_fermion_erase_idx j l) r p /\
            tr_shared_spectral_books_fermion_right_rest l (CONS x r)
              (tr_shared_spectral_books_fermion_pair_at j p) =
            tr_shared_spectral_books_fermion_right_rest
              (tr_shared_spectral_books_fermion_erase_idx j l) r p`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[LENGTH; CONJUNCT1 LT]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`r:B list`; `x:B`; `j:num`; `p:(num option)list`] THEN
  STRUCT_CASES_TAC(SPEC `j:num` num_CASES) THEN
  REWRITE_TAC[tr_shared_spectral_books_fermion_erase_idx; NOT_SUC; SUC_SUB1; LENGTH;
              LT_SUC; LT_0; tr_shared_spectral_books_fermion_pair_at] THENL
   [ASM_SMT_TAC[tr_shared_spectral_books_fermion_left_rest;
     tr_shared_spectral_books_fermion_right_rest; tr_shared_spectral_books_fermion_erase_idx];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_CONS;
    tr_shared_spectral_books_fermion_opt_suc; tr_shared_spectral_books_fermion_left_rest;
    tr_shared_spectral_books_fermion_right_rest; tr_shared_spectral_books_fermion_erase_idx]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_REST_NOCOLS = prove
 (`!l:B list.
        tr_shared_spectral_books_fermion_left_rest l [] (REPLICATE (LENGTH l) NONE) = l /\
        tr_shared_spectral_books_fermion_right_rest l [] (REPLICATE (LENGTH l) NONE) = []`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[tr_shared_spectral_books_fermion_left_rest;
                  tr_shared_spectral_books_fermion_right_rest; LENGTH; REPLICATE; HD; TL]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_REST_REVERSE = prove
 (`!(l:B list) (r:B list) (m:(num option)list).
        m IN tr_shared_spectral_books_fermion_matching l r
        ==> tr_shared_spectral_books_fermion_left_rest r l
              (tr_shared_spectral_books_fermion_matching_reverse l r m) =
            tr_shared_spectral_books_fermion_right_rest l r m /\
            tr_shared_spectral_books_fermion_right_rest r l
              (tr_shared_spectral_books_fermion_matching_reverse l r m) =
            tr_shared_spectral_books_fermion_left_rest l r m`,
  LIST_INDUCT_TAC THENL
   [SIMP_TAC[tr_shared_spectral_books_fermion_matching_reverse;
             tr_shared_spectral_books_fermion_left_rest;
             tr_shared_spectral_books_fermion_right_rest;
             TR_SHARED_SPECTRAL_BOOKS_FERMION_REST_NOCOLS];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_CONS;
    tr_shared_spectral_books_fermion_matching_reverse; tr_shared_spectral_books_fermion_left_rest;
    tr_shared_spectral_books_fermion_right_rest; TR_SHARED_SPECTRAL_BOOKS_FERMION_REST_SKIP;
    TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_REVERSE_MEM;
    TR_SHARED_SPECTRAL_BOOKS_FERMION_REST_PAIR_AT]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_LENGTH_RESTS = prove
 (`!(l:B list) (r:B list) (m:(num option)list).
        m IN tr_shared_spectral_books_fermion_matching l r
        ==> LENGTH (tr_shared_spectral_books_fermion_left_rest l r m) +
            tr_shared_spectral_books_fermion_matching_edges m = LENGTH l /\
            LENGTH (tr_shared_spectral_books_fermion_right_rest l r m) +
            tr_shared_spectral_books_fermion_matching_edges m = LENGTH r`,
  LIST_INDUCT_TAC THENL
   [SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_NIL;
     tr_shared_spectral_books_fermion_left_rest;
             tr_shared_spectral_books_fermion_right_rest;
             tr_shared_spectral_books_fermion_matching_edges; ADD_CLAUSES];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_CONS;
    TR_SHARED_SPECTRAL_BOOKS_FERMION_SELECT_SOME; tr_shared_spectral_books_fermion_left_rest;
    tr_shared_spectral_books_fermion_right_rest; tr_shared_spectral_books_fermion_matching_edges;
    LENGTH; TR_SHARED_SPECTRAL_BOOKS_FERMION_LENGTH_ERASE_IDX]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_ALG_SWAP_STEP = prove
 (`!(rg:A ring) (k:K->bool) cx cy ax ay n s.
  FINITE (k:K->bool) /\ (cx:K->K->A) IN rmatrix (rg:A ring) k k /\ (cy:K->K->A) IN rmatrix (rg:A ring) k k /\ (ax:K->K->A) IN rmatrix (rg:A ring) k k /\ (ay:K->K->A) IN rmatrix (rg:A ring) k k /\ (n:K->K->A) IN rmatrix (rg:A ring) k k /\ (s:A) IN ring_carrier (rg:A ring) /\
  (rmatrix_add (rg:A ring) (k:K->bool) k (rmatrix_mul (rg:A ring) (k:K->bool) k k ((cx:K->K->A)) ((cy:K->K->A))) (rmatrix_mul (rg:A ring) (k:K->bool) k k ((cy:K->K->A)) ((cx:K->K->A))) = rmatrix_0 (rg:A ring) (k:K->bool) k) /\ (rmatrix_add (rg:A ring) (k:K->bool) k (rmatrix_mul (rg:A ring) (k:K->bool) k k ((ay:K->K->A)) ((ax:K->K->A))) (rmatrix_mul (rg:A ring) (k:K->bool) k k ((ax:K->K->A)) ((ay:K->K->A))) = rmatrix_0 (rg:A ring) (k:K->bool) k)
  ==> rmatrix_add (rg:A ring) (k:K->bool) k (rmatrix_mul (rg:A ring) (k:K->bool) k k ((cx:K->K->A)) (rmatrix_add (rg:A ring) (k:K->bool) k (rmatrix_mul (rg:A ring) (k:K->bool) k k ((cy:K->K->A)) ((n:K->K->A))) (rmatrix_cmul (rg:A ring) (k:K->bool) k ((s:A)) (rmatrix_mul (rg:A ring) (k:K->bool) k k ((n:K->K->A)) ((ay:K->K->A)))))) (rmatrix_cmul (rg:A ring) (k:K->bool) k (ring_neg (rg:A ring) (s:A)) (rmatrix_mul (rg:A ring) (k:K->bool) k k (rmatrix_add (rg:A ring) (k:K->bool) k (rmatrix_mul (rg:A ring) (k:K->bool) k k ((cy:K->K->A)) ((n:K->K->A))) (rmatrix_cmul (rg:A ring) (k:K->bool) k ((s:A)) (rmatrix_mul (rg:A ring) (k:K->bool) k k ((n:K->K->A)) ((ay:K->K->A))))) ((ax:K->K->A)))) =
      rmatrix_cmul (rg:A ring) (k:K->bool) k (ring_neg (rg:A ring) (ring_1 rg)) (rmatrix_add (rg:A ring) (k:K->bool) k (rmatrix_mul (rg:A ring) (k:K->bool) k k ((cy:K->K->A)) (rmatrix_add (rg:A ring) (k:K->bool) k (rmatrix_mul (rg:A ring) (k:K->bool) k k ((cx:K->K->A)) ((n:K->K->A))) (rmatrix_cmul (rg:A ring) (k:K->bool) k ((s:A)) (rmatrix_mul (rg:A ring) (k:K->bool) k k ((n:K->K->A)) ((ax:K->K->A)))))) (rmatrix_cmul (rg:A ring) (k:K->bool) k (ring_neg (rg:A ring) (s:A)) (rmatrix_mul (rg:A ring) (k:K->bool) k k (rmatrix_add (rg:A ring) (k:K->bool) k (rmatrix_mul (rg:A ring) (k:K->bool) k k ((cx:K->K->A)) ((n:K->K->A))) (rmatrix_cmul (rg:A ring) (k:K->bool) k ((s:A)) (rmatrix_mul (rg:A ring) (k:K->bool) k k ((n:K->K->A)) ((ax:K->K->A))))) ((ay:K->K->A)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rg:A ring`; `k:K->bool`; `rmatrix_mul rg k k k (cx:K->K->A) cy`;
                 `rmatrix_mul rg k k k (cy:K->K->A) cx`; `rmatrix_0 (rg:A ring) (k:K->bool) k`]
    TR_SHARED_SPECTRAL_BOOKS_FERMION_RMATRIX_ADD_EQ_IMP) THEN
  MP_TAC(ISPECL [`rg:A ring`; `k:K->bool`; `rmatrix_mul rg k k k (ay:K->K->A) ax`;
                 `rmatrix_mul rg k k k (ax:K->K->A) ay`; `rmatrix_0 (rg:A ring) (k:K->bool) k`]
    TR_SHARED_SPECTRAL_BOOKS_FERMION_RMATRIX_ADD_EQ_IMP) THEN
  ASM_SIMP_TAC[RMATRIX_MUL; RMATRIX_0] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP TR_SHARED_SPECTRAL_BOOKS_FERMION_RMATRIX_MUL_MOVE) THEN
  DISCH_TAC THEN
  ASSUM_LIST(fun ths -> TR_SHARED_SPECTRAL_BOOKS_FERMION_DEEP_SIMP_TAC
    (TR_SHARED_SPECTRAL_BOOKS_FERMION_MDIST @ ths)) THEN
  TR_SHARED_SPECTRAL_BOOKS_FERMION_MATRIX_ENTRY_RING_TAC);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_NORMAL_PREFIX_SMUL = prove
 (`!(rg:A ring) (k:K->bool) (c:B->K->K->A) (an:B->K->K->A) (p:B list) (ll:B list)
    (rr:B list) (a:A).
     FINITE k /\ (!x. c x IN rmatrix rg k k) /\ (!x. an x IN rmatrix rg k k) /\
     a IN ring_carrier rg /\ LENGTH ll = LENGTH rr /\
     tr_shared_spectral_books_fermion_normal rg k c an ll =
     rmatrix_cmul rg k k a (tr_shared_spectral_books_fermion_normal rg k c an rr)
     ==> tr_shared_spectral_books_fermion_normal rg k c an (APPEND p ll) =
         rmatrix_cmul rg k k a
           (tr_shared_spectral_books_fermion_normal rg k c an (APPEND p rr))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`p:B list`, `p:B list`) THEN
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND] THEN
  REWRITE_TAC[CONJUNCT2 tr_shared_spectral_books_fermion_normal] THEN
  ASM_REWRITE_TAC[LENGTH_APPEND] THEN
  MP_TAC(ISPECL [`rg:A ring`; `k:K->bool`; `c:B->K->K->A`; `an:B->K->K->A`]
    TR_SHARED_SPECTRAL_BOOKS_FERMION_NORMAL_RMATRIX_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN TR_SHARED_SPECTRAL_BOOKS_FERMION_MATRIX_ENTRY_RING_TAC);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_NORMAL_SWAP_BASE = prove
 (`!(rg:A ring) (k:K->bool) (c:B->K->K->A) (an:B->K->K->A) (x:B) (y:B) (s:B list).
     FINITE k /\ (!x. c x IN rmatrix rg k k) /\ (!x. an x IN rmatrix rg k k) /\
     (!x y. rmatrix_add rg k k (rmatrix_mul rg k k k (c x) (c y))
                               (rmatrix_mul rg k k k (c y) (c x)) =
            rmatrix_0 rg k k) /\
     (!x y. rmatrix_add rg k k (rmatrix_mul rg k k k (an x) (an y))
                               (rmatrix_mul rg k k k (an y) (an x)) =
            rmatrix_0 rg k k)
     ==> tr_shared_spectral_books_fermion_normal rg k c an (CONS x (CONS y s)) =
         rmatrix_cmul rg k k (ring_neg rg (ring_1 rg))
           (tr_shared_spectral_books_fermion_normal rg k c an (CONS y (CONS x s)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[CONJUNCT2 tr_shared_spectral_books_fermion_normal; LENGTH;
              TR_SHARED_SPECTRAL_BOOKS_FERMION_SIGN_SUC] THEN
  MATCH_MP_TAC TR_SHARED_SPECTRAL_BOOKS_FERMION_ALG_SWAP_STEP THEN
  ASM_REWRITE_TAC[] THEN
  TR_SHARED_SPECTRAL_BOOKS_FERMION_MEMB_SIMP_TAC
   [TR_SHARED_SPECTRAL_BOOKS_FERMION_NORMAL_RMATRIX]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_NORMAL_SWAP_ADJACENT = prove
 (`!(rg:A ring) (k:K->bool) (c:B->K->K->A) (an:B->K->K->A) (p:B list) (x:B) (y:B)
    (s:B list).
     FINITE k /\ (!x. c x IN rmatrix rg k k) /\ (!x. an x IN rmatrix rg k k) /\
     (!x y. rmatrix_add rg k k (rmatrix_mul rg k k k (c x) (c y))
                               (rmatrix_mul rg k k k (c y) (c x)) =
            rmatrix_0 rg k k) /\
     (!x y. rmatrix_add rg k k (rmatrix_mul rg k k k (an x) (an y))
                               (rmatrix_mul rg k k k (an y) (an x)) =
            rmatrix_0 rg k k)
     ==> tr_shared_spectral_books_fermion_normal rg k c an (APPEND p (CONS x (CONS y s))) =
         rmatrix_cmul rg k k (ring_neg rg (ring_1 rg))
           (tr_shared_spectral_books_fermion_normal rg k c an (APPEND p (CONS y (CONS x s))))`,
  ASM_SMT_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_NORMAL_PREFIX_SMUL; LENGTH; RING_NEG; RING_1;
    TR_SHARED_SPECTRAL_BOOKS_FERMION_NORMAL_SWAP_BASE]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_APPEND_CONS_SNOC = prove
 (`!(p:B list) (y:B) z. APPEND p (CONS y z) = APPEND (APPEND p [y]) z`,
  REWRITE_TAC[GSYM APPEND_ASSOC; APPEND]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_NORMAL_MOVE_ONE = prove
 (`!(rg:A ring) (k:K->bool) (c:B->K->K->A) (an:B->K->K->A).
     FINITE k /\ (!x. c x IN rmatrix rg k k) /\ (!x. an x IN rmatrix rg k k) /\
     (!x y. rmatrix_add rg k k (rmatrix_mul rg k k k (c x) (c y))
                               (rmatrix_mul rg k k k (c y) (c x)) =
            rmatrix_0 rg k k) /\
     (!x y. rmatrix_add rg k k (rmatrix_mul rg k k k (an x) (an y))
                               (rmatrix_mul rg k k k (an y) (an x)) =
            rmatrix_0 rg k k)
     ==> !(r:B list) (p:B list) (x:B) (s:B list).
           tr_shared_spectral_books_fermion_normal rg k c an
             (APPEND p (CONS x (APPEND r s))) =
           rmatrix_cmul rg k k (ring_pow rg (ring_neg rg (ring_1 rg)) (LENGTH r))
             (tr_shared_spectral_books_fermion_normal rg k c an
                (APPEND (APPEND p r) (CONS x s)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LIST_INDUCT_TAC THENL
   [ASM_SMT_TAC[APPEND; APPEND_NIL; LENGTH; ring_pow; RMATRIX_CMUL_LID;
     TR_SHARED_SPECTRAL_BOOKS_FERMION_NORMAL_RMATRIX];
    ALL_TAC] THEN
  ASM_SMT_TAC[APPEND; TR_SHARED_SPECTRAL_BOOKS_FERMION_NORMAL_SWAP_ADJACENT;
    TR_SHARED_SPECTRAL_BOOKS_FERMION_APPEND_CONS_SNOC; LENGTH;
    TR_SHARED_SPECTRAL_BOOKS_FERMION_SIGN_SUC; RMATRIX_CMUL_ASSOC;
    TR_SHARED_SPECTRAL_BOOKS_FERMION_NORMAL_RMATRIX; RING_MUL_LNEG; RING_MUL_LID; RING_NEG; RING_1;
    RING_POW]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_NORMAL_SWAP_BLOCKS = prove
 (`!(rg:A ring) (k:K->bool) (c:B->K->K->A) (an:B->K->K->A).
     FINITE k /\ (!x. c x IN rmatrix rg k k) /\ (!x. an x IN rmatrix rg k k) /\
     (!x y. rmatrix_add rg k k (rmatrix_mul rg k k k (c x) (c y))
                               (rmatrix_mul rg k k k (c y) (c x)) =
            rmatrix_0 rg k k) /\
     (!x y. rmatrix_add rg k k (rmatrix_mul rg k k k (an x) (an y))
                               (rmatrix_mul rg k k k (an y) (an x)) =
            rmatrix_0 rg k k)
     ==> !(l:B list) (p:B list) (r:B list) (s:B list).
           tr_shared_spectral_books_fermion_normal rg k c an
             (APPEND p (APPEND l (APPEND r s))) =
           rmatrix_cmul rg k k
             (ring_pow rg (ring_neg rg (ring_1 rg)) (LENGTH l * LENGTH r))
             (tr_shared_spectral_books_fermion_normal rg k c an
                (APPEND p (APPEND r (APPEND l s))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LIST_INDUCT_TAC THENL
   [ASM_SMT_TAC[APPEND; LENGTH; MULT_CLAUSES; ring_pow; RMATRIX_CMUL_LID;
     TR_SHARED_SPECTRAL_BOOKS_FERMION_NORMAL_RMATRIX];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:B list`; `r:B list`; `s:B list`] THEN REWRITE_TAC[APPEND] THEN
  SUBST1_TAC(ISPECL [`p:B list`; `h:B`; `APPEND (t:B list) (APPEND r s)`]
    TR_SHARED_SPECTRAL_BOOKS_FERMION_APPEND_CONS_SNOC) THEN
  FIRST_X_ASSUM(fun th -> REWRITE_TAC[SPECL [`APPEND (p:B list) [h:B]`; `r:B list`;
                                             `s:B list`] th]) THEN
  REWRITE_TAC[GSYM TR_SHARED_SPECTRAL_BOOKS_FERMION_APPEND_CONS_SNOC] THEN
  MP_TAC(SPEC_ALL TR_SHARED_SPECTRAL_BOOKS_FERMION_NORMAL_MOVE_ONE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[SPECL [`r:B list`; `p:B list`; `h:B`;
                                          `APPEND (t:B list) s`] th]) THEN
  REWRITE_TAC[GSYM APPEND_ASSOC; LENGTH; MULT_CLAUSES] THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_SIGN_ADD] THEN
  MATCH_MP_TAC RMATRIX_CMUL_ASSOC THEN
  TR_SHARED_SPECTRAL_BOOKS_FERMION_MEMB_SIMP_TAC
   [TR_SHARED_SPECTRAL_BOOKS_FERMION_NORMAL_RMATRIX]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_NORMAL_APPEND_SWAP = prove
 (`!(rg:A ring) (k:K->bool) (c:B->K->K->A) (an:B->K->K->A) (l:B list) (r:B list).
     FINITE k /\ (!x. c x IN rmatrix rg k k) /\ (!x. an x IN rmatrix rg k k) /\
     (!x y. rmatrix_add rg k k (rmatrix_mul rg k k k (c x) (c y))
                               (rmatrix_mul rg k k k (c y) (c x)) =
            rmatrix_0 rg k k) /\
     (!x y. rmatrix_add rg k k (rmatrix_mul rg k k k (an x) (an y))
                               (rmatrix_mul rg k k k (an y) (an x)) =
            rmatrix_0 rg k k)
     ==> tr_shared_spectral_books_fermion_normal rg k c an (APPEND l r) =
         rmatrix_cmul rg k k
           (ring_pow rg (ring_neg rg (ring_1 rg)) (LENGTH l * LENGTH r))
           (tr_shared_spectral_books_fermion_normal rg k c an (APPEND r l))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP TR_SHARED_SPECTRAL_BOOKS_FERMION_NORMAL_SWAP_BLOCKS) THEN
  DISCH_THEN(MP_TAC o SPECL [`l:B list`; `[]:B list`; `r:B list`; `[]:B list`]) THEN
  REWRITE_TAC[APPEND; APPEND_NIL]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_IMAGE = prove
 (`!(rg:A ring) (k:K->bool) (f:B->C) (g:C->K->K->A) s.
        (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y)
        ==> tr_shared_spectral_books_fermion_msum rg k (IMAGE f s) g =
            tr_shared_spectral_books_fermion_msum rg k s (g o f)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`rg:A ring`; `k:K->bool`; `k:K->bool`] RMATRIX_EQ) THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_RMATRIX] THEN
  SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_COMPONENT] THEN
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_REVERSE_IMAGE = prove
 (`!(l:B list) (r:B list).
        IMAGE (tr_shared_spectral_books_fermion_matching_reverse l r)
              (tr_shared_spectral_books_fermion_matching l r) =
        tr_shared_spectral_books_fermion_matching r l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
  X_GEN_TAC `m:(num option)list` THEN EQ_TAC THENL
   [MESON_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_REVERSE_MEM];
    DISCH_TAC THEN
    EXISTS_TAC `tr_shared_spectral_books_fermion_matching_reverse (r:B list) (l:B list) m` THEN
    ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_REVERSE_REVERSE;
                 TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_REVERSE_MEM]]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_WICK_SUM_REVERSE = prove
 (`!(rg:A ring) (k:K->bool) (c:B->K->K->A) (an:B->K->K->A) (kappa:B->B->A)
    (l:B list) (r:B list).
        FINITE k /\
        (!x. c x IN rmatrix rg k k) /\ (!x. an x IN rmatrix rg k k) /\
        (!x y. kappa x y IN ring_carrier rg) /\
        (!x y. rmatrix_add rg k k (rmatrix_mul rg k k k (c x) (c y))
                                  (rmatrix_mul rg k k k (c y) (c x)) =
               rmatrix_0 rg k k) /\
        (!x y. rmatrix_add rg k k (rmatrix_mul rg k k k (an x) (an y))
                                  (rmatrix_mul rg k k k (an y) (an x)) =
               rmatrix_0 rg k k)
        ==> tr_shared_spectral_books_fermion_wick_sum rg k
              (\x y. ring_neg rg (kappa y x))
              (tr_shared_spectral_books_fermion_normal rg k c an) r l =
            rmatrix_cmul rg k k
              (ring_pow rg (ring_neg rg (ring_1 rg)) (LENGTH l * LENGTH r))
              (tr_shared_spectral_books_fermion_wick_sum rg k kappa
                 (tr_shared_spectral_books_fermion_normal rg k c an) l r)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_WICK_SUM_MSUM] THEN
  GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV)
   [GSYM TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_REVERSE_IMAGE] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_IMAGE o
    lhand o snd) THEN
  ANTS_TAC THENL
   [MESON_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_REVERSE_REVERSE]; DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_CMUL o
    rand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_FINITE_MATCHING] THEN
    TR_SHARED_SPECTRAL_BOOKS_FERMION_MEMB_SIMP_TAC
     [TR_SHARED_SPECTRAL_BOOKS_FERMION_NORMAL_RMATRIX;
      TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_WEIGHT_CARRIER];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_EQ THEN
  X_GEN_TAC `m:(num option)list` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
  ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_WEIGHT_REVERSE] THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_RESIDUAL_APPEND] THEN
  ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_REST_REVERSE] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SHARED_SPECTRAL_BOOKS_FERMION_LENGTH_RESTS) THEN
  ABBREV_TAC `lr = tr_shared_spectral_books_fermion_left_rest (l:B list) (r:B list) m` THEN
  ABBREV_TAC `rr = tr_shared_spectral_books_fermion_right_rest (l:B list) (r:B list) m` THEN
  SUBGOAL_THEN
   `LENGTH (l:B list) - tr_shared_spectral_books_fermion_matching_edges m =
    LENGTH (lr:B list) /\
    LENGTH (r:B list) - tr_shared_spectral_books_fermion_matching_edges m =
    LENGTH (rr:B list)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`rg:A ring`; `k:K->bool`; `c:B->K->K->A`; `an:B->K->K->A`;
                 `rr:B list`; `lr:B list`]
    TR_SHARED_SPECTRAL_BOOKS_FERMION_NORMAL_APPEND_SWAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_SIGN_ADD] THEN
  SUBST1_TAC(ISPECL [`LENGTH (rr:B list)`; `LENGTH (lr:B list)`] MULT_SYM) THEN
  TR_SHARED_SPECTRAL_BOOKS_FERMION_MEMB_SIMP_TAC
   [TR_SHARED_SPECTRAL_BOOKS_FERMION_NORMAL_RMATRIX;
    TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_WEIGHT_CARRIER] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`rg:A ring`; `LENGTH (lr:B list) * LENGTH (rr:B list)`]
    TR_SHARED_SPECTRAL_BOOKS_FERMION_SIGN_SQUARE) THEN
  TR_SHARED_SPECTRAL_BOOKS_FERMION_SCALAR_RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Finite fermion creation and annihilation matrices.                        *)
(* ------------------------------------------------------------------------- *)

let tr_shared_spectral_books_fermion_fock_state = new_definition
 `tr_shared_spectral_books_fermion_fock_state (n:num) =
        {s:num->bool | s SUBSET {r:num | r < n}}`;;

let tr_shared_spectral_books_fermion_creation = new_definition
 `tr_shared_spectral_books_fermion_creation (rg:A ring) (n:num) (q:num) =
        RESTRICTION (tr_shared_spectral_books_fermion_fock_state n) (\x.
          RESTRICTION (tr_shared_spectral_books_fermion_fock_state n) (\y.
            if q IN x /\ x DELETE q = y
            then ring_of_int rg (tr_shared_spectral_books_fermion_wedge_sign q x)
            else ring_0 rg))`;;

let tr_shared_spectral_books_fermion_annihilation = new_definition
 `tr_shared_spectral_books_fermion_annihilation (rg:A ring) (n:num) (q:num) =
        rmatrix_transp (tr_shared_spectral_books_fermion_fock_state n)
                       (tr_shared_spectral_books_fermion_fock_state n)
                       (tr_shared_spectral_books_fermion_creation rg n q)`;;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_FOCK_STATE_DELETE = prove
 (`!(n:num) (x:num->bool) (q:num).
        x IN tr_shared_spectral_books_fermion_fock_state n
        ==> x DELETE q IN tr_shared_spectral_books_fermion_fock_state n`,
  REWRITE_TAC[tr_shared_spectral_books_fermion_fock_state; IN_ELIM_THM] THEN SET_TAC[]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_FOCK_STATE_FINITE = prove
 (`!(n:num) (x:num->bool).
        x IN tr_shared_spectral_books_fermion_fock_state n ==> FINITE x`,
  REWRITE_TAC[tr_shared_spectral_books_fermion_fock_state; IN_ELIM_THM] THEN
  MESON_TAC[FINITE_SUBSET; FINITE_NUMSEG_LT]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_FINITE_FOCK_STATE = prove
 (`!n:num. FINITE(tr_shared_spectral_books_fermion_fock_state n)`,
  GEN_TAC THEN REWRITE_TAC[tr_shared_spectral_books_fermion_fock_state] THEN
  SIMP_TAC[FINITE_POWERSET; FINITE_NUMSEG_LT]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_CREATION_APPLY = prove
 (`!(rg:A ring) (n:num) (q:num) (x:num->bool) (y:num->bool).
        x IN tr_shared_spectral_books_fermion_fock_state n /\
        y IN tr_shared_spectral_books_fermion_fock_state n
        ==> tr_shared_spectral_books_fermion_creation rg n q x y =
            if q IN x /\ x DELETE q = y
            then ring_of_int rg (tr_shared_spectral_books_fermion_wedge_sign q x)
            else ring_0 rg`,
  SIMP_TAC[tr_shared_spectral_books_fermion_creation; RESTRICTION]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_CREATION_RMATRIX = prove
 (`!(rg:A ring) (n:num) (q:num).
        tr_shared_spectral_books_fermion_creation rg n q IN
        rmatrix rg (tr_shared_spectral_books_fermion_fock_state n)
                   (tr_shared_spectral_books_fermion_fock_state n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_shared_spectral_books_fermion_creation] THEN
  REWRITE_TAC[RMATRIX_RESTRICTION] THEN REPEAT STRIP_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[RING_OF_INT; RING_0]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_ANNIHILATION_APPLY = prove
 (`!(rg:A ring) (n:num) (q:num) (x:num->bool) (y:num->bool).
        x IN tr_shared_spectral_books_fermion_fock_state n /\
        y IN tr_shared_spectral_books_fermion_fock_state n
        ==> tr_shared_spectral_books_fermion_annihilation rg n q x y =
            if q IN y /\ y DELETE q = x
            then ring_of_int rg (tr_shared_spectral_books_fermion_wedge_sign q y)
            else ring_0 rg`,
  SIMP_TAC[tr_shared_spectral_books_fermion_annihilation; RMATRIX_TRANSP_COMPONENT;
           TR_SHARED_SPECTRAL_BOOKS_FERMION_CREATION_APPLY]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_ANNIHILATION_RMATRIX = prove
 (`!(rg:A ring) (n:num) (q:num).
        tr_shared_spectral_books_fermion_annihilation rg n q IN
        rmatrix rg (tr_shared_spectral_books_fermion_fock_state n)
                   (tr_shared_spectral_books_fermion_fock_state n)`,
  SIMP_TAC[tr_shared_spectral_books_fermion_annihilation; RMATRIX_TRANSP;
           TR_SHARED_SPECTRAL_BOOKS_FERMION_CREATION_RMATRIX]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_RING_SUM_SINGLE = prove
 (`!(rg:A ring) (s:K->bool) f a v.
        a IN s /\ f a = v /\ v IN ring_carrier rg /\
        (!k. k IN s /\ ~(k = a) ==> f k = ring_0 rg)
        ==> ring_sum rg s f = v`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `ring_sum rg s (\k:K. if k = a then v else ring_0 rg:A)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN ASM_MESON_TAC[];
    ASM_REWRITE_TAC[RING_SUM_DELTA]]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_CREATION_MUL_APPLY = prove
 (`!(rg:A ring) n q (b:(num->bool)->(num->bool)->A) x y.
        b IN rmatrix rg (tr_shared_spectral_books_fermion_fock_state n)
                        (tr_shared_spectral_books_fermion_fock_state n) /\
        x IN tr_shared_spectral_books_fermion_fock_state n /\
        y IN tr_shared_spectral_books_fermion_fock_state n
        ==> rmatrix_mul rg (tr_shared_spectral_books_fermion_fock_state n)
              (tr_shared_spectral_books_fermion_fock_state n)
              (tr_shared_spectral_books_fermion_fock_state n)
              (tr_shared_spectral_books_fermion_creation rg n q) b x y =
            (if q IN x
             then ring_mul rg
                    (ring_of_int rg (tr_shared_spectral_books_fermion_wedge_sign q x))
                    (b (x DELETE q) y)
             else ring_0 rg)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RMATRIX_MUL_COMPONENT] THEN
  MATCH_MP_TAC TR_SHARED_SPECTRAL_BOOKS_FERMION_RING_SUM_SINGLE THEN
  EXISTS_TAC `(x:num->bool) DELETE q` THEN REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  ASM_SMT_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_CREATION_APPLY; RING_MUL_LZERO; RMATRIX_ENTRY;
    TR_SHARED_SPECTRAL_BOOKS_FERMION_FOCK_STATE_DELETE; RING_MUL; RING_OF_INT; RING_0]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_MUL_ANNIHILATION_APPLY = prove
 (`!(rg:A ring) n q (b:(num->bool)->(num->bool)->A) x y.
        b IN rmatrix rg (tr_shared_spectral_books_fermion_fock_state n)
                        (tr_shared_spectral_books_fermion_fock_state n) /\
        x IN tr_shared_spectral_books_fermion_fock_state n /\
        y IN tr_shared_spectral_books_fermion_fock_state n
        ==> rmatrix_mul rg (tr_shared_spectral_books_fermion_fock_state n)
              (tr_shared_spectral_books_fermion_fock_state n)
              (tr_shared_spectral_books_fermion_fock_state n)
              b (tr_shared_spectral_books_fermion_annihilation rg n q) x y =
            (if q IN y
             then ring_mul rg (b x (y DELETE q))
                    (ring_of_int rg (tr_shared_spectral_books_fermion_wedge_sign q y))
             else ring_0 rg)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RMATRIX_MUL_COMPONENT] THEN
  MATCH_MP_TAC TR_SHARED_SPECTRAL_BOOKS_FERMION_RING_SUM_SINGLE THEN
  EXISTS_TAC `(y:num->bool) DELETE q` THEN REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  ASM_SMT_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_ANNIHILATION_APPLY; RING_MUL_RZERO; RMATRIX_ENTRY;
    TR_SHARED_SPECTRAL_BOOKS_FERMION_FOCK_STATE_DELETE; RING_MUL; RING_OF_INT; RING_0]);;

(* ------------------------------------------------------------------------- *)
(* The Laurent fields with modes below n.                                    *)
(* ------------------------------------------------------------------------- *)

let TR_SHARED_SPECTRAL_BOOKS_FERMION_WEDGE_SIGN_DELETE = prove
 (`!(i:num) (x:num->bool) (j:num).
        FINITE x /\ j IN x
        ==> tr_shared_spectral_books_fermion_wedge_sign i (x DELETE j) =
            (if j < i then --(&1) else &1) *
            tr_shared_spectral_books_fermion_wedge_sign i x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_shared_spectral_books_fermion_wedge_sign] THEN
  COND_CASES_TAC THENL
   [SUBGOAL_THEN
     `{y:num | y IN x DELETE j /\ y < i} = {y | y IN x /\ y < i} DELETE j /\
      j IN {y:num | y IN x /\ y < i} /\ FINITE {y:num | y IN x /\ y < i}`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[FINITE_RESTRICT; IN_ELIM_THM] THEN SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[CARD_DELETE] THEN
    ASM_SMT_TAC[CARD_EQ_0; SUC_SUB1; INT_POW];
    REWRITE_TAC[INT_MUL_LID] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_DELETE] THEN ASM_MESON_TAC[]]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_CREATION_ANTICOMMUTE = prove
 (`!(rg:A ring) (n:num) (i:num) (j:num).
        rmatrix_add rg (tr_shared_spectral_books_fermion_fock_state n)
          (tr_shared_spectral_books_fermion_fock_state n)
          (rmatrix_mul rg (tr_shared_spectral_books_fermion_fock_state n)
             (tr_shared_spectral_books_fermion_fock_state n)
             (tr_shared_spectral_books_fermion_fock_state n)
             (tr_shared_spectral_books_fermion_creation rg n i)
             (tr_shared_spectral_books_fermion_creation rg n j))
          (rmatrix_mul rg (tr_shared_spectral_books_fermion_fock_state n)
             (tr_shared_spectral_books_fermion_fock_state n)
             (tr_shared_spectral_books_fermion_fock_state n)
             (tr_shared_spectral_books_fermion_creation rg n j)
             (tr_shared_spectral_books_fermion_creation rg n i)) =
        rmatrix_0 rg (tr_shared_spectral_books_fermion_fock_state n)
          (tr_shared_spectral_books_fermion_fock_state n)`,
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC(ISPECL [`rg:A ring`; `tr_shared_spectral_books_fermion_fock_state n`;
                       `tr_shared_spectral_books_fermion_fock_state n`] RMATRIX_EQ) THEN
  SIMP_TAC[RMATRIX_ADD; RMATRIX_MUL; RMATRIX_0] THEN
  MAP_EVERY X_GEN_TAC [`x:num->bool`; `y:num->bool`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RMATRIX_ADD_COMPONENT; RMATRIX_0_COMPONENT;
               TR_SHARED_SPECTRAL_BOOKS_FERMION_CREATION_MUL_APPLY;
               TR_SHARED_SPECTRAL_BOOKS_FERMION_CREATION_RMATRIX] THEN
  ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_CREATION_APPLY;
               TR_SHARED_SPECTRAL_BOOKS_FERMION_FOCK_STATE_DELETE] THEN
  ASM_CASES_TAC `i:num = j` THENL
   [ASM_SMT_TAC[RING_MUL_RZERO; RING_OF_INT; RING_ADD_LZERO; RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(j:num = i)` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[IN_DELETE] THEN
  SUBST1_TAC(SET_RULE `((x:num->bool) DELETE j) DELETE i = (x DELETE i) DELETE j`) THEN
  ASM_SMT_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_FOCK_STATE_FINITE;
    TR_SHARED_SPECTRAL_BOOKS_FERMION_WEDGE_SIGN_DELETE; RING_OF_INT_CLAUSES]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_WEDGE_SIGN_SQUARE = prove
 (`!(i:num) (x:num->bool).
        tr_shared_spectral_books_fermion_wedge_sign i x *
        tr_shared_spectral_books_fermion_wedge_sign i x = &1`,
  REWRITE_TAC[tr_shared_spectral_books_fermion_wedge_sign; GSYM INT_POW_MUL] THEN
  REWRITE_TAC[INT_ARITH `--(&1) * --(&1):int = &1`; INT_POW_ONE]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_WEDGE_SIGN_INSERT_SELF = prove
 (`!(i:num) (x:num->bool).
        tr_shared_spectral_books_fermion_wedge_sign i (i INSERT x) =
        tr_shared_spectral_books_fermion_wedge_sign i x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_shared_spectral_books_fermion_wedge_sign] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT] THEN MESON_TAC[LT_REFL]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_WEDGE_SIGN_INSERT = prove
 (`!(i:num) (x:num->bool) (j:num).
        FINITE x /\ ~(j IN x)
        ==> tr_shared_spectral_books_fermion_wedge_sign i (j INSERT x) =
            (if j < i then --(&1) else &1) *
            tr_shared_spectral_books_fermion_wedge_sign i x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`i:num`; `(j:num) INSERT x`; `j:num`]
    TR_SHARED_SPECTRAL_BOOKS_FERMION_WEDGE_SIGN_DELETE) THEN
  ASM_REWRITE_TAC[FINITE_INSERT; IN_INSERT] THEN
  ASM_SIMP_TAC[SET_RULE `~((j:num) IN x) ==> (j INSERT x) DELETE j = x`] THEN
  DISCH_THEN SUBST1_TAC THEN COND_CASES_TAC THEN INT_ARITH_TAC);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_FOCK_STATE_INSERT = prove
 (`!(n:num) (x:num->bool) (r:num).
        x IN tr_shared_spectral_books_fermion_fock_state n /\ r < n
        ==> r INSERT x IN tr_shared_spectral_books_fermion_fock_state n`,
  REWRITE_TAC[tr_shared_spectral_books_fermion_fock_state; IN_ELIM_THM] THEN SET_TAC[]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_ANNIHILATION_MUL_APPLY = prove
 (`!(rg:A ring) n q (b:(num->bool)->(num->bool)->A) x y.
        q < n /\
        b IN rmatrix rg (tr_shared_spectral_books_fermion_fock_state n)
                        (tr_shared_spectral_books_fermion_fock_state n) /\
        x IN tr_shared_spectral_books_fermion_fock_state n /\
        y IN tr_shared_spectral_books_fermion_fock_state n
        ==> rmatrix_mul rg (tr_shared_spectral_books_fermion_fock_state n)
              (tr_shared_spectral_books_fermion_fock_state n)
              (tr_shared_spectral_books_fermion_fock_state n)
              (tr_shared_spectral_books_fermion_annihilation rg n q) b x y =
            (if q IN x then ring_0 rg
             else ring_mul rg
                    (ring_of_int rg (tr_shared_spectral_books_fermion_wedge_sign q x))
                    (b (q INSERT x) y))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RMATRIX_MUL_COMPONENT] THEN
  MATCH_MP_TAC TR_SHARED_SPECTRAL_BOOKS_FERMION_RING_SUM_SINGLE THEN
  EXISTS_TAC `(q:num) INSERT x` THEN
  ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_ANNIHILATION_APPLY; IN_INSERT;
               TR_SHARED_SPECTRAL_BOOKS_FERMION_FOCK_STATE_INSERT;
               TR_SHARED_SPECTRAL_BOOKS_FERMION_WEDGE_SIGN_INSERT_SELF;
               SET_RULE `(q INSERT x) DELETE q = x <=> ~((q:num) IN x)`] THEN
  REPEAT CONJ_TAC THENL
   [COND_CASES_TAC THEN ASM_SMT_TAC[RING_MUL_LZERO; RMATRIX_ENTRY;
      TR_SHARED_SPECTRAL_BOOKS_FERMION_FOCK_STATE_INSERT];
    COND_CASES_TAC THEN ASM_SMT_TAC[RING_0; RING_MUL; RING_OF_INT; RMATRIX_ENTRY;
      TR_SHARED_SPECTRAL_BOOKS_FERMION_FOCK_STATE_INSERT];
    ASM_SMT_TAC[RING_MUL_LZERO; RMATRIX_ENTRY;
      SET_RULE `(q:num) IN k /\ k DELETE q = x ==> k = q INSERT x`]]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_ANNIHILATION_CREATION_CAR = prove
 (`!(rg:A ring) (n:num) (r:num) (s:num).
        r < n /\ s < n
        ==> rmatrix_add rg (tr_shared_spectral_books_fermion_fock_state n)
              (tr_shared_spectral_books_fermion_fock_state n)
              (rmatrix_mul rg (tr_shared_spectral_books_fermion_fock_state n)
                 (tr_shared_spectral_books_fermion_fock_state n)
                 (tr_shared_spectral_books_fermion_fock_state n)
                 (tr_shared_spectral_books_fermion_annihilation rg n r)
                 (tr_shared_spectral_books_fermion_creation rg n s))
              (rmatrix_mul rg (tr_shared_spectral_books_fermion_fock_state n)
                 (tr_shared_spectral_books_fermion_fock_state n)
                 (tr_shared_spectral_books_fermion_fock_state n)
                 (tr_shared_spectral_books_fermion_creation rg n s)
                 (tr_shared_spectral_books_fermion_annihilation rg n r)) =
            (if r = s then rmatrix_1 rg (tr_shared_spectral_books_fermion_fock_state n)
             else rmatrix_0 rg (tr_shared_spectral_books_fermion_fock_state n)
                    (tr_shared_spectral_books_fermion_fock_state n))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`rg:A ring`; `tr_shared_spectral_books_fermion_fock_state n`;
                       `tr_shared_spectral_books_fermion_fock_state n`] RMATRIX_EQ) THEN
  SIMP_TAC[RMATRIX_ADD; RMATRIX_MUL] THEN CONJ_TAC THENL
   [COND_CASES_TAC THEN REWRITE_TAC[RMATRIX_1; RMATRIX_0]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:num->bool`; `y:num->bool`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RMATRIX_ADD_COMPONENT;
               TR_SHARED_SPECTRAL_BOOKS_FERMION_ANNIHILATION_MUL_APPLY;
               TR_SHARED_SPECTRAL_BOOKS_FERMION_CREATION_MUL_APPLY;
               TR_SHARED_SPECTRAL_BOOKS_FERMION_CREATION_RMATRIX;
               TR_SHARED_SPECTRAL_BOOKS_FERMION_ANNIHILATION_RMATRIX] THEN
  ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_CREATION_APPLY;
               TR_SHARED_SPECTRAL_BOOKS_FERMION_ANNIHILATION_APPLY;
               TR_SHARED_SPECTRAL_BOOKS_FERMION_FOCK_STATE_INSERT;
               TR_SHARED_SPECTRAL_BOOKS_FERMION_FOCK_STATE_DELETE] THEN
  MP_TAC(SPECL [`n:num`; `x:num->bool`] TR_SHARED_SPECTRAL_BOOKS_FERMION_FOCK_STATE_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_CASES_TAC `r:num = s` THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    ASM_SIMP_TAC[RMATRIX_1_COMPONENT; IN_INSERT] THEN
    ASM_CASES_TAC `(r:num) IN x` THEN ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN `(r IN y /\ y DELETE r = x DELETE r) <=> (x:num->bool) = y`
       SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      COND_CASES_TAC THEN
      ASM_SIMP_TAC[RING_ADD_LZERO; RING_0; RING_1; RING_MUL_RZERO; RING_OF_INT] THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
      REWRITE_TAC[GSYM RING_OF_INT_MUL; TR_SHARED_SPECTRAL_BOOKS_FERMION_WEDGE_SIGN_SQUARE;
                  RING_OF_INT_1] THEN
      SIMP_TAC[RING_ADD_LZERO; RING_1];
      ASM_SIMP_TAC[SET_RULE `~((r:num) IN x) ==> (r INSERT x) DELETE r = x`] THEN
      COND_CASES_TAC THEN
      ASM_SIMP_TAC[RING_ADD_RZERO; RING_0; RING_1; RING_MUL_RZERO; RING_OF_INT; RING_MUL] THEN
      REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_WEDGE_SIGN_INSERT_SELF] THEN
      REWRITE_TAC[GSYM RING_OF_INT_MUL; TR_SHARED_SPECTRAL_BOOKS_FERMION_WEDGE_SIGN_SQUARE;
                  RING_OF_INT_1] THEN
      SIMP_TAC[RING_ADD_RZERO; RING_1]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RMATRIX_0_COMPONENT] THEN
  SUBGOAL_THEN
   `(~((r:num) IN x) /\ s IN r INSERT x /\ (r INSERT x) DELETE s = y <=>
     s IN x /\ ~(r IN x) /\ y = r INSERT (x DELETE s)) /\
    (s IN x /\ r IN y /\ y DELETE r = x DELETE s <=>
     s IN x /\ ~(r IN x) /\ y = r INSERT (x DELETE s))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(r:num = s)` THEN SET_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `s IN x /\ ~((r:num) IN x) /\ y = r INSERT (x DELETE s)` THENL
   [FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(r:num) IN r INSERT (x DELETE s) /\
                  (r INSERT x) DELETE s = r INSERT (x DELETE s) /\
                  (r INSERT (x DELETE s)) DELETE r = x DELETE s`
     (fun th -> REWRITE_TAC[th]) THENL [ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_INSERT] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_WEDGE_SIGN_INSERT_SELF] THEN
    ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_WEDGE_SIGN_INSERT;
                 TR_SHARED_SPECTRAL_BOOKS_FERMION_WEDGE_SIGN_DELETE] THEN
    REWRITE_TAC[GSYM RING_OF_INT_MUL; GSYM RING_OF_INT_ADD; RING_OF_INT_CLAUSES] THEN
    AP_TERM_TAC THEN
    DISJ_CASES_TAC(ARITH_RULE `r < s \/ s < r \/ r = s:num`) THENL
     [ASM_SIMP_TAC[ARITH_RULE `r < s ==> ~(s < r:num)`] THEN INT_ARITH_TAC;
      POP_ASSUM DISJ_CASES_TAC THENL
       [ASM_SIMP_TAC[ARITH_RULE `s < r ==> ~(r < s:num)`] THEN INT_ARITH_TAC;
        ASM_SMT_TAC[]]];
    SUBGOAL_THEN
     `~(~((r:num) IN x) /\ s IN r INSERT x /\ (r INSERT x) DELETE s = y) /\
      ~(s IN x /\ r IN y /\ y DELETE r = x DELETE s)`
    STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `(r:num) IN x` THEN ASM_CASES_TAC `(s:num) IN x` THEN
    ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[DE_MORGAN_THM]) THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_OF_INT; RING_ADD_LZERO; RING_ADD_RZERO; RING_0;
                 COND_ID] THEN
    REPEAT COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_OF_INT; RING_ADD_LZERO; RING_ADD_RZERO; RING_0] THEN
    ASM_SMT_TAC[]]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_ANNIHILATION_ANTICOMMUTE = prove
 (`!(rg:A ring) (n:num) (i:num) (j:num).
        rmatrix_add rg (tr_shared_spectral_books_fermion_fock_state n)
          (tr_shared_spectral_books_fermion_fock_state n)
          (rmatrix_mul rg (tr_shared_spectral_books_fermion_fock_state n)
             (tr_shared_spectral_books_fermion_fock_state n)
             (tr_shared_spectral_books_fermion_fock_state n)
             (tr_shared_spectral_books_fermion_annihilation rg n i)
             (tr_shared_spectral_books_fermion_annihilation rg n j))
          (rmatrix_mul rg (tr_shared_spectral_books_fermion_fock_state n)
             (tr_shared_spectral_books_fermion_fock_state n)
             (tr_shared_spectral_books_fermion_fock_state n)
             (tr_shared_spectral_books_fermion_annihilation rg n j)
             (tr_shared_spectral_books_fermion_annihilation rg n i)) =
        rmatrix_0 rg (tr_shared_spectral_books_fermion_fock_state n)
          (tr_shared_spectral_books_fermion_fock_state n)`,
  ASM_SMT_TAC[tr_shared_spectral_books_fermion_annihilation; RMATRIX_TRANSP_MUL;
    TR_SHARED_SPECTRAL_BOOKS_FERMION_CREATION_RMATRIX; RMATRIX_TRANSP_ADD;
      TR_SHARED_SPECTRAL_BOOKS_FERMION_CREATION_ANTICOMMUTE; RMATRIX_TRANSP_0]);;

let tr_shared_spectral_books_fermion_contraction_polynomial = new_definition
 `tr_shared_spectral_books_fermion_contraction_polynomial
     (n:num) (f:bool#num) (g:bool#num) =
  ring_sum tr_shared_spectral_books_laurent_ring {r:num | r < n}
    (\r. ring_mul tr_shared_spectral_books_laurent_ring
           (tr_shared_spectral_books_fermion_annihilation_coeff f r)
           (tr_shared_spectral_books_fermion_creation_coeff g r))`;;

let tr_shared_spectral_books_fermion_creation_field = new_definition
 `tr_shared_spectral_books_fermion_creation_field (n:num) (f:bool#num) =
        RESTRICTION (tr_shared_spectral_books_fermion_fock_state n) (\x.
          RESTRICTION (tr_shared_spectral_books_fermion_fock_state n) (\y.
            ring_sum tr_shared_spectral_books_laurent_ring {r:num | r < n}
              (\r. ring_mul tr_shared_spectral_books_laurent_ring
                     (tr_shared_spectral_books_fermion_creation_coeff f r)
                     (tr_shared_spectral_books_fermion_creation
                        tr_shared_spectral_books_laurent_ring n r x y))))`;;

let tr_shared_spectral_books_fermion_annihilation_field = new_definition
 `tr_shared_spectral_books_fermion_annihilation_field (n:num) (f:bool#num) =
        RESTRICTION (tr_shared_spectral_books_fermion_fock_state n) (\x.
          RESTRICTION (tr_shared_spectral_books_fermion_fock_state n) (\y.
            ring_sum tr_shared_spectral_books_laurent_ring {r:num | r < n}
              (\r. ring_mul tr_shared_spectral_books_laurent_ring
                     (tr_shared_spectral_books_fermion_annihilation_coeff f r)
                     (tr_shared_spectral_books_fermion_annihilation
                        tr_shared_spectral_books_laurent_ring n r x y))))`;;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_CREATION_FIELD_MSUM = prove
 (`!(n:num) (f:bool#num).
        tr_shared_spectral_books_fermion_creation_field n f =
        tr_shared_spectral_books_fermion_msum tr_shared_spectral_books_laurent_ring
          (tr_shared_spectral_books_fermion_fock_state n) {r:num | r < n}
          (\r. rmatrix_cmul tr_shared_spectral_books_laurent_ring
                 (tr_shared_spectral_books_fermion_fock_state n)
                 (tr_shared_spectral_books_fermion_fock_state n)
                 (tr_shared_spectral_books_fermion_creation_coeff f r)
                 (tr_shared_spectral_books_fermion_creation
                    tr_shared_spectral_books_laurent_ring n r))`,
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC(ISPECL [`tr_shared_spectral_books_laurent_ring`;
                       `tr_shared_spectral_books_fermion_fock_state n`;
                       `tr_shared_spectral_books_fermion_fock_state n`] RMATRIX_EQ) THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_RMATRIX] THEN CONJ_TAC THENL
   [REWRITE_TAC[tr_shared_spectral_books_fermion_creation_field; RMATRIX_RESTRICTION;
                RING_SUM];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:num->bool`; `y:num->bool`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_COMPONENT; RMATRIX_CMUL_COMPONENT;
               tr_shared_spectral_books_fermion_creation_field;
               RMATRIX_RESTRICTION_COMPONENT]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_ANNIHILATION_FIELD_MSUM = prove
 (`!(n:num) (f:bool#num).
        tr_shared_spectral_books_fermion_annihilation_field n f =
        tr_shared_spectral_books_fermion_msum tr_shared_spectral_books_laurent_ring
          (tr_shared_spectral_books_fermion_fock_state n) {r:num | r < n}
          (\r. rmatrix_cmul tr_shared_spectral_books_laurent_ring
                 (tr_shared_spectral_books_fermion_fock_state n)
                 (tr_shared_spectral_books_fermion_fock_state n)
                 (tr_shared_spectral_books_fermion_annihilation_coeff f r)
                 (tr_shared_spectral_books_fermion_annihilation
                    tr_shared_spectral_books_laurent_ring n r))`,
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC(ISPECL [`tr_shared_spectral_books_laurent_ring`;
                       `tr_shared_spectral_books_fermion_fock_state n`;
                       `tr_shared_spectral_books_fermion_fock_state n`] RMATRIX_EQ) THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_RMATRIX] THEN CONJ_TAC THENL
   [REWRITE_TAC[tr_shared_spectral_books_fermion_annihilation_field; RMATRIX_RESTRICTION;
                RING_SUM];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:num->bool`; `y:num->bool`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_COMPONENT; RMATRIX_CMUL_COMPONENT;
               tr_shared_spectral_books_fermion_annihilation_field;
               RMATRIX_RESTRICTION_COMPONENT]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_CONTRACTION_CARRIER = prove
 (`!(nn:num) (f:bool#num) (g:bool#num).
        tr_shared_spectral_books_fermion_contraction_polynomial nn f g IN
        ring_carrier tr_shared_spectral_books_laurent_ring`,
  REWRITE_TAC[tr_shared_spectral_books_fermion_contraction_polynomial; RING_SUM]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_DIAGONAL = prove
 (`!(rg:A ring) (k:K->bool) (s:B->bool) (c:B->B->A) (d:B->A) (m:B->B->K->K->A) e.
        FINITE s /\ e IN rmatrix rg k k /\
        (!x y. x IN s /\ y IN s
               ==> c x y IN ring_carrier rg /\
                   m x y = if x = y then e else rmatrix_0 rg k k) /\
        (!x. x IN s ==> d x = c x x)
        ==> tr_shared_spectral_books_fermion_msum rg k s
              (\x. tr_shared_spectral_books_fermion_msum rg k s
                     (\y. rmatrix_cmul rg k k (c x y) (m x y))) =
            rmatrix_cmul rg k k (ring_sum rg s d) e`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `tr_shared_spectral_books_fermion_msum rg k s
      (\x:B. rmatrix_cmul rg k k ((d:B->A) x) (e:K->K->A))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_EQ THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `tr_shared_spectral_books_fermion_msum rg k s
        (\y:B. if x = y then rmatrix_cmul rg k k ((c:B->B->A) x y) (e:K->K->A)
               else rmatrix_0 rg k k)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_EQ THEN
      X_GEN_TAC `y:B` THEN DISCH_TAC THEN REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[RMATRIX_CMUL_RZERO];
      W(MP_TAC o PART_MATCH (lhand o rand) TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_DELTA o
        lhand o snd) THEN
      ASM_SIMP_TAC[RMATRIX_CMUL]];
    MATCH_MP_TAC TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_SCALAR THEN ASM_SIMP_TAC[]]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_FIELD_MIXED_CAR = prove
 (`!(n:num) (f:bool#num) (g:bool#num).
        rmatrix_add tr_shared_spectral_books_laurent_ring
          (tr_shared_spectral_books_fermion_fock_state n)
          (tr_shared_spectral_books_fermion_fock_state n)
          (rmatrix_mul tr_shared_spectral_books_laurent_ring
             (tr_shared_spectral_books_fermion_fock_state n)
             (tr_shared_spectral_books_fermion_fock_state n)
             (tr_shared_spectral_books_fermion_fock_state n)
             (tr_shared_spectral_books_fermion_annihilation_field n f)
             (tr_shared_spectral_books_fermion_creation_field n g))
          (rmatrix_mul tr_shared_spectral_books_laurent_ring
             (tr_shared_spectral_books_fermion_fock_state n)
             (tr_shared_spectral_books_fermion_fock_state n)
             (tr_shared_spectral_books_fermion_fock_state n)
             (tr_shared_spectral_books_fermion_creation_field n g)
             (tr_shared_spectral_books_fermion_annihilation_field n f)) =
        rmatrix_cmul tr_shared_spectral_books_laurent_ring
          (tr_shared_spectral_books_fermion_fock_state n)
          (tr_shared_spectral_books_fermion_fock_state n)
          (tr_shared_spectral_books_fermion_contraction_polynomial n f g)
          (rmatrix_1 tr_shared_spectral_books_laurent_ring
             (tr_shared_spectral_books_fermion_fock_state n))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_ANNIHILATION_FIELD_MSUM;
              TR_SHARED_SPECTRAL_BOOKS_FERMION_CREATION_FIELD_MSUM] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_ANTICOMMUTATOR o
    lhand o snd) THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_FINITE_FOCK_STATE; FINITE_NUMSEG_LT;
              tr_shared_spectral_books_fermion_creation_coeff;
              tr_shared_spectral_books_fermion_annihilation_coeff;
              TR_SHARED_SPECTRAL_BOOKS_LAURENT_MONO;
              TR_SHARED_SPECTRAL_BOOKS_FERMION_CREATION_RMATRIX;
              TR_SHARED_SPECTRAL_BOOKS_FERMION_ANNIHILATION_RMATRIX] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM tr_shared_spectral_books_fermion_creation_coeff;
              GSYM tr_shared_spectral_books_fermion_annihilation_coeff;
              tr_shared_spectral_books_fermion_contraction_polynomial] THEN
  MATCH_MP_TAC TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_DIAGONAL THEN
  SIMP_TAC[FINITE_NUMSEG_LT; RMATRIX_1; IN_ELIM_THM; RING_MUL;
           tr_shared_spectral_books_fermion_creation_coeff;
           tr_shared_spectral_books_fermion_annihilation_coeff;
           TR_SHARED_SPECTRAL_BOOKS_LAURENT_MONO;
           TR_SHARED_SPECTRAL_BOOKS_FERMION_ANNIHILATION_CREATION_CAR]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_CREATION_FIELD_RMATRIX = prove
 (`!(n:num) (f:bool#num).
        tr_shared_spectral_books_fermion_creation_field n f IN
        rmatrix tr_shared_spectral_books_laurent_ring
          (tr_shared_spectral_books_fermion_fock_state n)
          (tr_shared_spectral_books_fermion_fock_state n)`,
  REWRITE_TAC[tr_shared_spectral_books_fermion_creation_field; RMATRIX_RESTRICTION; RING_SUM]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_ANNIHILATION_FIELD_RMATRIX = prove
 (`!(n:num) (f:bool#num).
        tr_shared_spectral_books_fermion_annihilation_field n f IN
        rmatrix tr_shared_spectral_books_laurent_ring
          (tr_shared_spectral_books_fermion_fock_state n)
          (tr_shared_spectral_books_fermion_fock_state n)`,
  REWRITE_TAC[tr_shared_spectral_books_fermion_annihilation_field; RMATRIX_RESTRICTION;
              RING_SUM]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_CREATION_FIELD_ANTICOMMUTE = prove
 (`!(n:num) (f:bool#num) (g:bool#num).
        rmatrix_add tr_shared_spectral_books_laurent_ring
          (tr_shared_spectral_books_fermion_fock_state n)
          (tr_shared_spectral_books_fermion_fock_state n)
          (rmatrix_mul tr_shared_spectral_books_laurent_ring
             (tr_shared_spectral_books_fermion_fock_state n)
             (tr_shared_spectral_books_fermion_fock_state n)
             (tr_shared_spectral_books_fermion_fock_state n)
             (tr_shared_spectral_books_fermion_creation_field n f)
             (tr_shared_spectral_books_fermion_creation_field n g))
          (rmatrix_mul tr_shared_spectral_books_laurent_ring
             (tr_shared_spectral_books_fermion_fock_state n)
             (tr_shared_spectral_books_fermion_fock_state n)
             (tr_shared_spectral_books_fermion_fock_state n)
             (tr_shared_spectral_books_fermion_creation_field n g)
             (tr_shared_spectral_books_fermion_creation_field n f)) =
        rmatrix_0 tr_shared_spectral_books_laurent_ring
          (tr_shared_spectral_books_fermion_fock_state n)
          (tr_shared_spectral_books_fermion_fock_state n)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_CREATION_FIELD_MSUM] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_ANTICOMMUTATOR o
    lhand o snd) THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_FINITE_FOCK_STATE; FINITE_NUMSEG_LT;
              tr_shared_spectral_books_fermion_creation_coeff;
              TR_SHARED_SPECTRAL_BOOKS_LAURENT_MONO;
              TR_SHARED_SPECTRAL_BOOKS_FERMION_CREATION_RMATRIX] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_CREATION_ANTICOMMUTE] THEN
  SIMP_TAC[RMATRIX_CMUL_RZERO; RING_MUL; TR_SHARED_SPECTRAL_BOOKS_LAURENT_MONO] THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_0]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_ANNIHILATION_FIELD_ANTICOMMUTE = prove
 (`!(n:num) (f:bool#num) (g:bool#num).
        rmatrix_add tr_shared_spectral_books_laurent_ring
          (tr_shared_spectral_books_fermion_fock_state n)
          (tr_shared_spectral_books_fermion_fock_state n)
          (rmatrix_mul tr_shared_spectral_books_laurent_ring
             (tr_shared_spectral_books_fermion_fock_state n)
             (tr_shared_spectral_books_fermion_fock_state n)
             (tr_shared_spectral_books_fermion_fock_state n)
             (tr_shared_spectral_books_fermion_annihilation_field n f)
             (tr_shared_spectral_books_fermion_annihilation_field n g))
          (rmatrix_mul tr_shared_spectral_books_laurent_ring
             (tr_shared_spectral_books_fermion_fock_state n)
             (tr_shared_spectral_books_fermion_fock_state n)
             (tr_shared_spectral_books_fermion_fock_state n)
             (tr_shared_spectral_books_fermion_annihilation_field n g)
             (tr_shared_spectral_books_fermion_annihilation_field n f)) =
        rmatrix_0 tr_shared_spectral_books_laurent_ring
          (tr_shared_spectral_books_fermion_fock_state n)
          (tr_shared_spectral_books_fermion_fock_state n)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_ANNIHILATION_FIELD_MSUM] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_ANTICOMMUTATOR o
    lhand o snd) THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_FINITE_FOCK_STATE; FINITE_NUMSEG_LT;
              tr_shared_spectral_books_fermion_annihilation_coeff;
              TR_SHARED_SPECTRAL_BOOKS_LAURENT_MONO;
              TR_SHARED_SPECTRAL_BOOKS_FERMION_ANNIHILATION_RMATRIX] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_ANNIHILATION_ANTICOMMUTE] THEN
  SIMP_TAC[RMATRIX_CMUL_RZERO; RING_MUL; TR_SHARED_SPECTRAL_BOOKS_LAURENT_MONO] THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_0]);;

(* ------------------------------------------------------------------------- *)
(* The Wick expansion for the actual exterior-algebra operators at a finite  *)
(* cutoff.                                                                   *)
(* ------------------------------------------------------------------------- *)

let TR_SHARED_SPECTRAL_BOOKS_FERMION_FINITE_NORMAL_MUL_NORMAL = prove
 (`!(n:num) (l:(bool#num)list) (r:(bool#num)list).
        rmatrix_mul tr_shared_spectral_books_laurent_ring
          (tr_shared_spectral_books_fermion_fock_state n)
          (tr_shared_spectral_books_fermion_fock_state n)
          (tr_shared_spectral_books_fermion_fock_state n)
          (tr_shared_spectral_books_fermion_normal
             tr_shared_spectral_books_laurent_ring
             (tr_shared_spectral_books_fermion_fock_state n)
             (tr_shared_spectral_books_fermion_creation_field n)
             (tr_shared_spectral_books_fermion_annihilation_field n) l)
          (tr_shared_spectral_books_fermion_normal
             tr_shared_spectral_books_laurent_ring
             (tr_shared_spectral_books_fermion_fock_state n)
             (tr_shared_spectral_books_fermion_creation_field n)
             (tr_shared_spectral_books_fermion_annihilation_field n) r) =
        tr_shared_spectral_books_fermion_wick_sum
          tr_shared_spectral_books_laurent_ring
          (tr_shared_spectral_books_fermion_fock_state n)
          (tr_shared_spectral_books_fermion_contraction_polynomial n)
          (tr_shared_spectral_books_fermion_normal
             tr_shared_spectral_books_laurent_ring
             (tr_shared_spectral_books_fermion_fock_state n)
             (tr_shared_spectral_books_fermion_creation_field n)
             (tr_shared_spectral_books_fermion_annihilation_field n))
          l r`,
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC TR_SHARED_SPECTRAL_BOOKS_FERMION_WICK_NORMAL_MUL_NORMAL THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_FINITE_FOCK_STATE;
              TR_SHARED_SPECTRAL_BOOKS_FERMION_CREATION_FIELD_RMATRIX;
              TR_SHARED_SPECTRAL_BOOKS_FERMION_ANNIHILATION_FIELD_RMATRIX;
              TR_SHARED_SPECTRAL_BOOKS_FERMION_CONTRACTION_CARRIER;
              TR_SHARED_SPECTRAL_BOOKS_FERMION_FIELD_MIXED_CAR;
              TR_SHARED_SPECTRAL_BOOKS_FERMION_ANNIHILATION_FIELD_ANTICOMMUTE]);;
