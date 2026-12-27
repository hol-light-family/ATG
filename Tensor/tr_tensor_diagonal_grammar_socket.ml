(* ------------------------------------------------------------------------- *)
(* Soup calculus: multisets of local records with sockets. A multiset of     *)
(* sockets balances when it is invariant under swap; a soup can be replayed  *)
(* by arranging its records on a port map respecting matches. Presentation   *)
(* calculus via tr_tensor_diagonal_multiset_tab (multisets as families up to *)
(* reindexing), the equivalence of balance and realizability                 *)
(* (TR_TENSOR_DIAGONAL_BAL_TAB), local environments as sockets.              *)
(*                                                                           *)
(* Encoding:                                                                 *)
(* - Multisets. A finite multiset over a set X of a type A is a count        *)
(*   function m : A->num with finite support inside X                        *)
(*   (tr_tensor_diagonal_multiset X m). This file also provides the basic    *)
(*   operations on multisets that the later files                            *)
(*   Tensor/tr_tensor_diagonal_*.ml use: tr_tensor_diagonal_mempty (the      *)
(*   empty multiset), tr_tensor_diagonal_madd (sum),                         *)
(*   tr_tensor_diagonal_msingle (singleton), tr_tensor_diagonal_msupp        *)
(*   (support), tr_tensor_diagonal_mcard (cardinality),                      *)
(*   tr_tensor_diagonal_mmap (image), tr_tensor_diagonal_mfilter (filter),   *)
(*   tr_tensor_diagonal_mbind (bind), tr_tensor_diagonal_mnodup (no element  *)
(*   twice), and sums and products of values over a multiset:                *)
(*   tr_tensor_diagonal_misum m f, tr_tensor_diagonal_mnsum m f,             *)
(*   tr_tensor_diagonal_miproduct m f (for integer or number values).        *)
(*   Membership in m is x IN tr_tensor_diagonal_msupp m; the count of x in m *)
(*   is m x.                                                                 *)
(* - The multiset of the values of f on a finite index set Ix is             *)
(*   tr_tensor_diagonal_multiset_tab Ix f (the count over the index set      *)
(*   Ix). Sums over the index set are nsum over Ix.                          *)
(* - The index sets of presentations                                         *)
(*   (TR_TENSOR_DIAGONAL_MULTISET_EXISTS_TAB) are finite sets of numbers.    *)
(* - A socket over K is a pair in K#K; the swap is tr_tensor_diagonal_swap   *)
(*   (Tensor/tr_tensor_diagonal_map.ml). tr_tensor_diagonal_in_bal is stated *)
(*   by counts. tr_tensor_diagonal_map_match takes the vertex set.           *)
(* - The sockets of an environment are tr_tensor_diagonal_env_sock;          *)
(*   TR_TENSOR_DIAGONAL_MAP_MATCH_ENV assumes that the environments are in   *)
(*   canonical form (members of tr_tensor_diagonal_env).                     *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)
(* Pruned for this repository: 66 of the 69 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Library/isum.ml";;
needs "Tensor/tr_tensor_diagonal_map.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Finite multisets as count functions.                                      *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_msupp = new_definition
 `tr_tensor_diagonal_msupp (m:A->num) = {x | ~(m x = 0)}`;;

let tr_tensor_diagonal_multiset = new_definition
 `tr_tensor_diagonal_multiset (X:A->bool) (m:A->num) <=>
    FINITE (tr_tensor_diagonal_msupp m) /\ tr_tensor_diagonal_msupp m SUBSET X`;;

let tr_tensor_diagonal_mempty = new_definition
 `tr_tensor_diagonal_mempty = \x:A. 0`;;

let tr_tensor_diagonal_madd = new_definition
 `tr_tensor_diagonal_madd (m:A->num) n = \x. m x + n x`;;

let tr_tensor_diagonal_msingle = new_definition
 `tr_tensor_diagonal_msingle (a:A) = \x. if x = a then 1 else 0`;;

let tr_tensor_diagonal_mcard = new_definition
 `tr_tensor_diagonal_mcard (m:A->num) = nsum (tr_tensor_diagonal_msupp m) m`;;

let tr_tensor_diagonal_mmap = new_definition
 `tr_tensor_diagonal_mmap (f:A->B) (m:A->num) =
    \y. nsum {x | ~(m x = 0) /\ f x = y} m`;;

let tr_tensor_diagonal_mfilter = new_definition
 `tr_tensor_diagonal_mfilter (p:A->bool) (m:A->num) = \x. if p x then m x else 0`;;

let tr_tensor_diagonal_mbind = new_definition
 `tr_tensor_diagonal_mbind (m:A->num) (g:A->B->num) =
    \y. nsum (tr_tensor_diagonal_msupp m) (\x. m x * g x y)`;;

let tr_tensor_diagonal_mnodup = new_definition
 `tr_tensor_diagonal_mnodup (m:A->num) <=> !x. m x <= 1`;;

let tr_tensor_diagonal_misum = new_definition
 `tr_tensor_diagonal_misum (m:A->num) (f:A->int) = isum (tr_tensor_diagonal_msupp m) (\x. &(m x) * f x)`;;

let tr_tensor_diagonal_mnsum = new_definition
 `tr_tensor_diagonal_mnsum (m:A->num) (f:A->num) = nsum (tr_tensor_diagonal_msupp m) (\x. m x * f x)`;;

let tr_tensor_diagonal_miproduct = new_definition
 `tr_tensor_diagonal_miproduct (m:A->num) (f:A->int) = iproduct (tr_tensor_diagonal_msupp m) (\x. f x pow m x)`;;

(* ------------------------------------------------------------------------- *)
(* Tabulation.                                                               *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_multiset_tab = new_definition
 `tr_tensor_diagonal_multiset_tab (Ix:K->bool) (f:K->A) = \x. CARD {i | i IN Ix /\ f i = x}`;;

let TR_TENSOR_DIAGONAL_GSOCK_TAB_SUPP = prove
 (`!(Ix:K->bool) (f:K->A).
     FINITE Ix ==> tr_tensor_diagonal_msupp (tr_tensor_diagonal_multiset_tab Ix f) = IMAGE f Ix`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_msupp; tr_tensor_diagonal_multiset_tab; EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN
  X_GEN_TAC `x:A` THEN
  ASM_SIMP_TAC[CARD_EQ_0; FINITE_RESTRICT] THEN SET_TAC[]);;

let TR_TENSOR_DIAGONAL_MULTISET_TAB_MULTISET = prove
 (`!(Ix:K->bool) (f:K->A) X.
     FINITE Ix /\ (!i. i IN Ix ==> f i IN X)
     ==> tr_tensor_diagonal_multiset X (tr_tensor_diagonal_multiset_tab Ix f)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_multiset; TR_TENSOR_DIAGONAL_GSOCK_TAB_SUPP; FINITE_IMAGE] THEN
  ASM SET_TAC[]);;

let TR_TENSOR_DIAGONAL_MULTISET_TAB_EQ_SUM = prove
 (`!(Ix:K->bool) (f:K->A).
     FINITE Ix
     ==> tr_tensor_diagonal_multiset_tab Ix f = (\x. nsum Ix (\i. tr_tensor_diagonal_msingle (f i) x))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; tr_tensor_diagonal_multiset_tab; tr_tensor_diagonal_msingle] THEN
  X_GEN_TAC `x:A` THEN ASM_SIMP_TAC[CARD_EQ_NSUM; FINITE_RESTRICT; NSUM_RESTRICT_SET] THEN
  MATCH_MP_TAC NSUM_EQ THEN REPEAT STRIP_TAC THEN BETA_TAC THEN REWRITE_TAC[EQ_SYM_EQ]);;

let TR_TENSOR_DIAGONAL_MULTISET_PROD_TAB = prove
 (`!(Ix:K->bool) (f:K->A) g.
     FINITE Ix
     ==> tr_tensor_diagonal_miproduct (tr_tensor_diagonal_multiset_tab Ix f) g = iproduct Ix (\i. g (f i))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_miproduct; TR_TENSOR_DIAGONAL_GSOCK_TAB_SUPP] THEN
  MP_TAC(ISPECL [`f:K->A`; `\i:K. (g:A->int) (f i)`; `Ix:K->bool`]
    (MATCH_MP ITERATE_IMAGE_GEN MONOIDAL_INT_MUL)) THEN
  ASM_REWRITE_TAC[GSYM iproduct] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC IPRODUCT_EQ THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_multiset_tab; GSYM IPRODUCT_CONST; FINITE_RESTRICT] THEN
  MATCH_MP_TAC IPRODUCT_EQ THEN
  SIMP_TAC[IN_ELIM_THM]);;

let TR_TENSOR_DIAGONAL_MULTISET_SUM_TAB = prove
 (`!(Ix:K->bool) (f:K->A) g.
     FINITE Ix ==> tr_tensor_diagonal_misum (tr_tensor_diagonal_multiset_tab Ix f) g = isum Ix (\i. g (f i))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_misum; TR_TENSOR_DIAGONAL_GSOCK_TAB_SUPP] THEN
  MP_TAC(ISPECL [`f:K->A`; `\i:K. (g:A->int) (f i)`; `Ix:K->bool`] ISUM_IMAGE_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_multiset_tab; GSYM ISUM_CONST; FINITE_RESTRICT] THEN
  MATCH_MP_TAC ISUM_EQ THEN
    SIMP_TAC[IN_ELIM_THM]);;

let TR_TENSOR_DIAGONAL_MULTISET_NSUM_TAB = prove
 (`!(Ix:K->bool) (f:K->A) g.
     FINITE Ix ==> tr_tensor_diagonal_mnsum (tr_tensor_diagonal_multiset_tab Ix f) g = nsum Ix (\i. g (f i))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_mnsum; TR_TENSOR_DIAGONAL_GSOCK_TAB_SUPP] THEN
  MP_TAC(ISPECL [`f:K->A`; `\i:K. (g:A->num) (f i)`; `Ix:K->bool`] NSUM_IMAGE_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_multiset_tab; GSYM NSUM_CONST; FINITE_RESTRICT] THEN
  MATCH_MP_TAC NSUM_EQ THEN
    SIMP_TAC[IN_ELIM_THM]);;

let TR_TENSOR_DIAGONAL_MULTISET_BIND_TAB = prove
 (`!(Ix:K->bool) (f:K->A) (g:A->B->num).
     FINITE Ix
     ==> tr_tensor_diagonal_mbind (tr_tensor_diagonal_multiset_tab Ix f) g = (\y. nsum Ix (\i. g (f i) y))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; tr_tensor_diagonal_mbind] THEN
  X_GEN_TAC `y:B` THEN
  MP_TAC(ISPECL [`Ix:K->bool`; `f:K->A`; `\x:A. (g:A->B->num) x y`] TR_TENSOR_DIAGONAL_MULTISET_NSUM_TAB) THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_mnsum]);;

let TR_TENSOR_DIAGONAL_MULTISET_MAP_TAB = prove
 (`!(Ix:K->bool) (f:K->A) (g:A->B).
     FINITE Ix
     ==> tr_tensor_diagonal_mmap g (tr_tensor_diagonal_multiset_tab Ix f) = tr_tensor_diagonal_multiset_tab Ix (\i. g (f i))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:B` THEN
  MP_TAC(ISPECL [`Ix:K->bool`; `f:K->A`; `\x:A. if (g:A->B) x = y then 1 else 0`]
    TR_TENSOR_DIAGONAL_MULTISET_NSUM_TAB) THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_mnsum; tr_tensor_diagonal_mmap; COND_RAND; MULT_CLAUSES;
    GSYM NSUM_RESTRICT_SET; tr_tensor_diagonal_msupp; IN_ELIM_THM; tr_tensor_diagonal_multiset_tab;
      CARD_EQ_NSUM; FINITE_RESTRICT]);;

let TR_TENSOR_DIAGONAL_GZIP_MMAP_SUPP = prove
 (`!(f:Y->X) (m:Y->num).
     FINITE (tr_tensor_diagonal_msupp m)
     ==> tr_tensor_diagonal_msupp (tr_tensor_diagonal_mmap f m) = IMAGE f (tr_tensor_diagonal_msupp
       m)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `x:X` THEN
  REWRITE_TAC[tr_tensor_diagonal_msupp; IN_ELIM_THM; tr_tensor_diagonal_mmap] THEN
  SUBGOAL_THEN `FINITE {y | ~((m:Y->num) y = 0) /\ (f:Y->X) y = x}`
   (fun th -> SIMP_TAC[NSUM_EQ_0_IFF; th]) THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `tr_tensor_diagonal_msupp (m:Y->num)` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM; tr_tensor_diagonal_msupp] THEN MESON_TAC[];
    REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]]);;

let TR_TENSOR_DIAGONAL_MULTISET_MEM_TAB = prove
 (`!(Ix:K->bool) (f:K->A) x.
     FINITE Ix
     ==> (x IN tr_tensor_diagonal_msupp (tr_tensor_diagonal_multiset_tab Ix f) <=> ?i. i IN Ix /\ f i = x)`,
  SIMP_TAC[TR_TENSOR_DIAGONAL_GSOCK_TAB_SUPP; IN_IMAGE] THEN MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_MULTISET_CARD_TAB = prove
 (`!(Ix:K->bool) (f:K->A).
     FINITE Ix ==> tr_tensor_diagonal_mcard (tr_tensor_diagonal_multiset_tab Ix f) = CARD Ix`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`Ix:K->bool`; `f:K->A`; `\x:A. 1`] TR_TENSOR_DIAGONAL_MULTISET_NSUM_TAB) THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_mnsum; tr_tensor_diagonal_mcard; MULT_CLAUSES; ETA_AX; CARD_EQ_NSUM]);;

let TR_TENSOR_DIAGONAL_GSOCK_CARD_LE_1 = prove
 (`!s:A->bool. FINITE s ==> (CARD s <= 1 <=> !x y. x IN s /\ y IN s ==> x = y)`,
  ASM_SMT_TAC[CARD_LE_1]);;

let TR_TENSOR_DIAGONAL_MULTISET_NODUP_TAB = prove
 (`!(Ix:K->bool) (f:K->A).
     FINITE Ix
     ==> (tr_tensor_diagonal_mnodup (tr_tensor_diagonal_multiset_tab Ix f) <=>
          !i j. i IN Ix /\ j IN Ix /\ f i = f j ==> i = j)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_mnodup; tr_tensor_diagonal_multiset_tab;
    TR_TENSOR_DIAGONAL_GSOCK_CARD_LE_1; FINITE_RESTRICT; IN_ELIM_THM] THEN MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_MULTISET_COUNT_TAB = prove
 (`!(Ix:K->bool) (f:K->A) x.
     tr_tensor_diagonal_multiset_tab Ix f x = CARD {i | i IN Ix /\ f i = x}`,
  REWRITE_TAC[tr_tensor_diagonal_multiset_tab]);;

let TR_TENSOR_DIAGONAL_GSOCK_TAB_CONG = prove
 (`!(Ix:K->bool) (f:K->A) g.
     (!i. i IN Ix ==> f i = g i)
     ==> tr_tensor_diagonal_multiset_tab Ix f = tr_tensor_diagonal_multiset_tab Ix g`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_multiset_tab; FUN_EQ_THM] THEN
  GEN_TAC THEN AP_TERM_TAC THEN ASM SET_TAC[]);;

let TR_TENSOR_DIAGONAL_MULTISET_TAB_REINDEX = prove
 (`!(Ix:K->bool) (Jx:L->bool) e e' (g:L->A).
     FINITE Ix /\ tr_tensor_diagonal_equiv Ix Jx e e'
     ==> tr_tensor_diagonal_multiset_tab Ix (\i. g (e i)) = tr_tensor_diagonal_multiset_tab Jx g`,
  REWRITE_TAC[tr_tensor_diagonal_equiv; tr_tensor_diagonal_multiset_tab; FUN_EQ_THM] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BIJECTIONS_CARD_EQ THEN MAP_EVERY EXISTS_TAC [`e:K->L`; `e':L->K`] THEN
  ASM_SIMP_TAC[FINITE_RESTRICT; IN_ELIM_THM]);;

let TR_TENSOR_DIAGONAL_MULTISET_TAB_EQ_IFF = prove
 (`!(Ix:K->bool) (Jx:L->bool) (f:K->A) g.
     FINITE Ix /\ FINITE Jx
     ==> (tr_tensor_diagonal_multiset_tab Ix f = tr_tensor_diagonal_multiset_tab Jx g <=>
          ?e e'. tr_tensor_diagonal_equiv Ix Jx e e' /\ !i. i IN Ix ==> f i = g (e i))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN
     `!x:A. ?E E'. (!i. i IN {i | i IN Ix /\ (f:K->A) i = x}
                        ==> E i IN {j | j IN Jx /\ (g:L->A) j = x} /\ E' (E i) = i) /\
                   (!j. j IN {j | j IN Jx /\ g j = x}
                        ==> E' j IN {i | i IN Ix /\ f i = x} /\ E (E' j) = j)`
    MP_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC CARD_EQ_BIJECTIONS THEN ASM_SIMP_TAC[FINITE_RESTRICT] THEN
      FIRST_X_ASSUM(MP_TAC o C AP_THM `x:A`) THEN REWRITE_TAC[tr_tensor_diagonal_multiset_tab];
      ALL_TAC] THEN
    REWRITE_TAC[SKOLEM_THM; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `E:A->K->L` (X_CHOOSE_TAC `E':A->L->K`)) THEN
    EXISTS_TAC `\i. (E:A->K->L) ((f:K->A) i) i` THEN
    EXISTS_TAC `\j. (E':A->L->K) ((g:L->A) j) j` THEN
    ASM_SMT_TAC[tr_tensor_diagonal_equiv];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GSOCK_TAB_CONG;
      TR_TENSOR_DIAGONAL_MULTISET_TAB_REINDEX]]);;

let TR_TENSOR_DIAGONAL_MULTISET_EXISTS_TAB = prove
 (`!X (m:A->num).
     tr_tensor_diagonal_multiset X m
     ==> ?Ix:num->bool f. FINITE Ix /\ (!i. i IN Ix ==> f i IN X) /\
                          tr_tensor_diagonal_multiset_tab Ix f = m`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE {(x,k) | x IN tr_tensor_diagonal_msupp (m:A->num) /\ k IN {k:num | k < m x}}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[tr_tensor_diagonal_multiset]) THEN SIMP_TAC[FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  ABBREV_TAC `Ts = {(x,k) | x IN tr_tensor_diagonal_msupp (m:A->num) /\ k IN {k:num | k < m x}}` THEN
  SUBGOAL_THEN `!p:A#num. p IN Ts <=> SND p < (m:A->num) (FST p)` ASSUME_TAC THENL
   [EXPAND_TAC "Ts" THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_ELIM_THM; tr_tensor_diagonal_msupp] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Ts:A#num->bool`; `CARD(Ts:A#num->bool)`] HAS_SIZE_INDEX) THEN
  ASM_REWRITE_TAC[HAS_SIZE; EXISTS_UNIQUE] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:num->A#num` (CONJUNCTS_THEN2 (LABEL_TAC "idx")
    (X_CHOOSE_THEN `hi:A#num->num` (LABEL_TAC "inv"))) o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  SUBGOAL_THEN `!i. i < CARD(Ts:A#num->bool) ==> (hi:A#num->num) ((h:num->A#num) i) = i`
  (LABEL_TAC "hih") THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "inv" (fun th -> LABEL_TAC "inv" (GEN `p:A#num`
    (DISCH `SND (p:A#num) < (m:A->num) (FST p)`
     (CONJUNCT1 (MP (SPEC `p:A#num` th) (ASSUME `SND (p:A#num) < (m:A->num) (FST p)`)))))) THEN
  EXISTS_TAC `{i:num | i < CARD(Ts:A#num->bool)}` THEN EXISTS_TAC `\i:num. FST((h:num->A#num) i)` THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    UNDISCH_TAC `tr_tensor_diagonal_multiset X (m:A->num)` THEN
    REWRITE_TAC[tr_tensor_diagonal_multiset; SUBSET; tr_tensor_diagonal_msupp; IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM; tr_tensor_diagonal_multiset_tab; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM CARD_NUMSEG_LT] THEN
  MATCH_MP_TAC BIJECTIONS_CARD_EQ THEN
  EXISTS_TAC `\i. SND((h:num->A#num) i)` THEN EXISTS_TAC `\k:num. (hi:A#num->num) (x,k)` THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ASM_SMT_TAC[]);;

let TR_TENSOR_DIAGONAL_MULTISET_EXISTS_TAB_OF_MAP_EQ = prove
 (`!X (p:B->A) m (Ix:K->bool) f.
     FINITE Ix /\ tr_tensor_diagonal_multiset X m /\ tr_tensor_diagonal_mmap p m = tr_tensor_diagonal_multiset_tab Ix f
     ==> ?g. (!i. i IN Ix ==> g i IN X) /\ tr_tensor_diagonal_multiset_tab Ix g = m /\
             !i. i IN Ix ==> p (g i) = f i`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_MULTISET_EXISTS_TAB) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`Jx:num->bool`; `g0:num->B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `tr_tensor_diagonal_multiset_tab Ix (f:K->A) =
                tr_tensor_diagonal_multiset_tab Jx (\j. (p:B->A) ((g0:num->B) j))` MP_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MULTISET_MAP_TAB]; ALL_TAC] THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MULTISET_TAB_EQ_IFF; LEFT_IMP_EXISTS_THM] THEN
  ASM_SMT_TAC[tr_tensor_diagonal_equiv; TR_TENSOR_DIAGONAL_MULTISET_TAB_REINDEX]);;

let TR_TENSOR_DIAGONAL_MULTISET_TAB_EXT = prove
 (`!(Ix:K->bool) (f:K->A) (p:B->A) g k.
     FINITE Ix /\ (!i j. i IN Ix /\ j IN Ix /\ f i = f j ==> i = j) /\
     (!i. i IN Ix ==> p (g i) = f i) /\ (!i. i IN Ix ==> p (k i) = f i) /\
     tr_tensor_diagonal_multiset_tab Ix g = tr_tensor_diagonal_multiset_tab Ix k
     ==> !i. i IN Ix ==> g i = k i`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MULTISET_TAB_EQ_IFF; tr_tensor_diagonal_equiv]);;

let TR_TENSOR_DIAGONAL_MULTISET_TAB_SIGMA = prove
 (`!(Ix:K->bool) (Kx:K->L->bool) (f:K#L->A).
     FINITE Ix /\ (!i. i IN Ix ==> FINITE (Kx i))
     ==> tr_tensor_diagonal_multiset_tab (tr_tensor_diagonal_sigma Ix Kx) f =
         (\x. nsum Ix (\i. tr_tensor_diagonal_multiset_tab (Kx i) (\j. f (i,j)) x))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MULTISET_TAB_EQ_SUM; tr_tensor_diagonal_sigma;
    FINITE_PRODUCT_DEPENDENT; FUN_EQ_THM] THEN X_GEN_TAC `x:A` THEN
  ASM_SIMP_TAC[NSUM_NSUM_PRODUCT] THEN MATCH_MP_TAC NSUM_EQ THEN
  REWRITE_TAC[FORALL_PAIR_THM]);;

let TR_TENSOR_DIAGONAL_MULTISET_TAB_PROD = prove
 (`!(Ix:K->bool) (Jx:L->bool) (f:K#L->A).
     FINITE Ix /\ FINITE Jx
     ==> tr_tensor_diagonal_multiset_tab (Ix CROSS Jx) f =
         (\x. nsum Ix (\i. tr_tensor_diagonal_multiset_tab Jx (\j. f (i,j)) x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(Ix:K->bool) CROSS (Jx:L->bool) = tr_tensor_diagonal_sigma Ix (\i. Jx)` SUBST1_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_sigma; EXTENSION; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_PAIR_THM];
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_MULTISET_TAB_SIGMA THEN ASM_REWRITE_TAC[]]);;

let TR_TENSOR_DIAGONAL_MULTISET_FILTER_TAB = prove
 (`!(Ix:K->bool) (f:K->A) p.
     tr_tensor_diagonal_mfilter p (tr_tensor_diagonal_multiset_tab Ix f) =
     tr_tensor_diagonal_multiset_tab {i | i IN Ix /\ p (f i)} f`,
  REWRITE_TAC[FUN_EQ_THM; tr_tensor_diagonal_mfilter; tr_tensor_diagonal_multiset_tab; IN_ELIM_THM] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THENL
   [AP_TERM_TAC THEN ASM SET_TAC[];
    SUBGOAL_THEN `{i | (i IN Ix /\ (p:A->bool) ((f:K->A) i)) /\ f i = x} = {}` SUBST1_TAC THENL
     [ASM SET_TAC[]; REWRITE_TAC[CARD_CLAUSES]]]);;

let TR_TENSOR_DIAGONAL_MULTISET_TAB_INVOLUTIVE = prove
 (`!(Ix:K->bool) (f:K->A) s.
     FINITE Ix /\ (!x. s (s x) = x) /\
     tr_tensor_diagonal_multiset_tab Ix f = tr_tensor_diagonal_multiset_tab Ix (s o f)
     ==> ?g. (!i. i IN Ix ==> g i IN Ix /\ g (g i) = i) /\
             !i. i IN Ix ==> f (g i) = s (f i)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!x:A. CARD {i | i IN Ix /\ (f:K->A) i = s x} = CARD {i | i IN Ix /\ f i = x}`
  (LABEL_TAC "card") THENL
   [X_GEN_TAC `x:A` THEN FIRST_X_ASSUM(MP_TAC o C AP_THM `(s:A->A) x`) THEN
    REWRITE_TAC[tr_tensor_diagonal_multiset_tab; o_THM] THEN
    DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. ?r h. (!i. i IN {i | i IN Ix /\ (f:K->A) i = x}
                     ==> r i IN {m | m < CARD {i | i IN Ix /\ f i = x}} /\ h (r i) = i) /\
                (!m. m IN {m | m < CARD {i | i IN Ix /\ f i = x}}
                     ==> h m IN {i | i IN Ix /\ f i = x} /\ r (h m) = m)`
  MP_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_BIJECTIONS; FINITE_RESTRICT; FINITE_NUMSEG_LT; CARD_NUMSEG_LT];
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM; IN_ELIM_THM; LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "rh") THEN
  EXISTS_TAC `\i. (h:A->num->K) ((s:A->A) ((f:K->A) i)) ((r:A->K->num) (f i) i)` THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Sockets and balance.                                                      *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_in_bal = new_definition
 `tr_tensor_diagonal_in_bal (s:K#K->num) <=> !k. s (tr_tensor_diagonal_swap k) = s k`;;

let tr_tensor_diagonal_sockets = new_definition
 `tr_tensor_diagonal_sockets (sock:X->num->K#K) (m:X->num) =
    tr_tensor_diagonal_mbind m (\x. tr_tensor_diagonal_multiset_tab tr_tensor_diagonal_port (sock x))`;;

let tr_tensor_diagonal_bal = new_definition
 `tr_tensor_diagonal_bal (sock:X->num->K#K) (m:X->num) <=> tr_tensor_diagonal_in_bal (tr_tensor_diagonal_sockets sock m)`;;

let tr_tensor_diagonal_on_ports = new_definition
 `tr_tensor_diagonal_on_ports (sock:X->num->K) (f:A->X) (d:A#num) = sock (f (FST d)) (SND d)`;;

let tr_tensor_diagonal_map_match = new_definition
 `tr_tensor_diagonal_map_match (V:A->bool) (G:A#num->A#num) (s:A#num->K#K) <=>
    !d. d IN tr_tensor_diagonal_dart V ==> s (G d) = tr_tensor_diagonal_swap (s d)`;;

let TR_TENSOR_DIAGONAL_GSOCK_SWAP_SWAP = prove
 (`!k:A#B. tr_tensor_diagonal_swap (tr_tensor_diagonal_swap k) = k`,
  REWRITE_TAC[FORALL_PAIR_THM; tr_tensor_diagonal_swap]);;

let TR_TENSOR_DIAGONAL_GSOCK_SWAP_INJ = prove
 (`!k l:A#B. tr_tensor_diagonal_swap k = tr_tensor_diagonal_swap l <=> k = l`,
  REWRITE_TAC[FORALL_PAIR_THM; tr_tensor_diagonal_swap; PAIR_EQ] THEN MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_IN_BAL_MAP = prove
 (`!(s:K#K->num) (f:K#K->L#L).
     tr_tensor_diagonal_multiset (:K#K) s /\ tr_tensor_diagonal_in_bal s /\
     (!k. f (tr_tensor_diagonal_swap k) = tr_tensor_diagonal_swap (f k))
     ==> tr_tensor_diagonal_in_bal (tr_tensor_diagonal_mmap f s)`,
  REWRITE_TAC[tr_tensor_diagonal_in_bal; tr_tensor_diagonal_mmap] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{x | ~((s:K#K->num) x = 0) /\ (f:K#K->L#L) x = tr_tensor_diagonal_swap k} =
                IMAGE tr_tensor_diagonal_swap {x | ~(s x = 0) /\ f x = k}` SUBST1_TAC THENL
   [ASM_SMT_TAC[IN_IMAGE; TR_TENSOR_DIAGONAL_GSOCK_SWAP_SWAP]; ALL_TAC] THEN
  ASM_SMT_TAC[NSUM_IMAGE; TR_TENSOR_DIAGONAL_GSOCK_SWAP_INJ; NSUM_EQ; o_THM]);;

let TR_TENSOR_DIAGONAL_GSOCK_MMAP_INJ_APPLY = prove
 (`!(f:A->B) m x. (!x y. f x = f y ==> x = y) ==> tr_tensor_diagonal_mmap f m (f x) = m x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_mmap] THEN
  ASM_CASES_TAC `(m:A->num) x = 0` THENL
   [SUBGOAL_THEN `{y | ~((m:A->num) y = 0) /\ (f:A->B) y = f x} = {}` SUBST1_TAC THENL
     [ASM SET_TAC[]; ASM_REWRITE_TAC[NSUM_CLAUSES]];
    SUBGOAL_THEN `{y | ~((m:A->num) y = 0) /\ (f:A->B) y = f x} = {x}` SUBST1_TAC THENL
     [ASM SET_TAC[]; REWRITE_TAC[NSUM_SING]]]);;

let TR_TENSOR_DIAGONAL_IN_BAL_MAP_IFF = prove
 (`!(s:K#K->num) (f:K#K->L#L).
     tr_tensor_diagonal_multiset (:K#K) s /\
     (!k. f (tr_tensor_diagonal_swap k) = tr_tensor_diagonal_swap (f k)) /\
     (!x y. f x = f y ==> x = y)
     ==> (tr_tensor_diagonal_in_bal (tr_tensor_diagonal_mmap f s) <=> tr_tensor_diagonal_in_bal s)`,
  ASM_SMT_TAC[tr_tensor_diagonal_in_bal; TR_TENSOR_DIAGONAL_GSOCK_MMAP_INJ_APPLY;
    TR_TENSOR_DIAGONAL_IN_BAL_MAP]);;

let TR_TENSOR_DIAGONAL_IN_BAL_FILTER = prove
 (`!(s:K#K->num) p.
     tr_tensor_diagonal_in_bal s /\ (!k. p (tr_tensor_diagonal_swap k) <=> p k)
     ==> tr_tensor_diagonal_in_bal (tr_tensor_diagonal_mfilter p s)`,
  ASM_SIMP_TAC[tr_tensor_diagonal_in_bal; tr_tensor_diagonal_mfilter]);;

let TR_TENSOR_DIAGONAL_IN_BAL_TAB = prove
 (`!(Ix:L->bool) (p:L->K#K).
     FINITE Ix
     ==> (tr_tensor_diagonal_in_bal (tr_tensor_diagonal_multiset_tab Ix p) <=>
          ?g. (!i. i IN Ix ==> g i IN Ix /\ g (g i) = i) /\
              !i. i IN Ix ==> p (g i) = tr_tensor_diagonal_swap (p i))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!k. tr_tensor_diagonal_multiset_tab Ix (tr_tensor_diagonal_swap o (p:L->K#K)) k =
                    tr_tensor_diagonal_multiset_tab Ix p (tr_tensor_diagonal_swap k)`
  (LABEL_TAC "sw") THENL
   [GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_multiset_tab; o_THM] THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN MESON_TAC[TR_TENSOR_DIAGONAL_GSOCK_SWAP_SWAP];
    ALL_TAC] THEN
  EQ_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_in_bal; TR_TENSOR_DIAGONAL_MULTISET_TAB_INVOLUTIVE;
     TR_TENSOR_DIAGONAL_GSOCK_SWAP_SWAP; FUN_EQ_THM];
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN X_GEN_TAC `g:L->L` THEN STRIP_TAC THEN
    REWRITE_TAC[tr_tensor_diagonal_in_bal] THEN X_GEN_TAC `k:K#K` THEN
    REMOVE_THEN "sw" (SUBST1_TAC o SYM o SPEC `k:K#K`) THEN
    SUBGOAL_THEN `tr_tensor_diagonal_multiset_tab Ix (tr_tensor_diagonal_swap o (p:L->K#K)) =
                  tr_tensor_diagonal_multiset_tab Ix (\i. p ((g:L->L) i))` SUBST1_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_DIAGONAL_GSOCK_TAB_CONG THEN ASM_SIMP_TAC[o_THM];
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MULTISET_TAB_REINDEX; tr_tensor_diagonal_equiv]]]);;

let TR_TENSOR_DIAGONAL_SOCKETS_TAB = prove
 (`!(V:A->bool) (sock:X->num->K#K) f.
     FINITE V
     ==> tr_tensor_diagonal_sockets sock (tr_tensor_diagonal_multiset_tab V f) =
         tr_tensor_diagonal_multiset_tab (tr_tensor_diagonal_dart V) (tr_tensor_diagonal_on_ports sock f)`,
  ASM_SIMP_TAC[tr_tensor_diagonal_sockets; TR_TENSOR_DIAGONAL_MULTISET_BIND_TAB;
    tr_tensor_diagonal_dart; TR_TENSOR_DIAGONAL_MULTISET_TAB_PROD; tr_tensor_diagonal_port;
    FINITE_NUMSEG_LT; tr_tensor_diagonal_on_ports; ETA_AX]);;

let TR_TENSOR_DIAGONAL_GSOCK_FINITE_DART = prove
 (`!V:A->bool. FINITE V ==> FINITE (tr_tensor_diagonal_dart V)`,
  SIMP_TAC[tr_tensor_diagonal_dart; FINITE_CROSS; tr_tensor_diagonal_port; FINITE_NUMSEG_LT]);;

let TR_TENSOR_DIAGONAL_BAL_TAB = prove
 (`!(V:A->bool) (sock:X->num->K#K) f.
     FINITE V
     ==> (tr_tensor_diagonal_bal sock (tr_tensor_diagonal_multiset_tab V f) <=>
          ?G. tr_tensor_diagonal_map V G /\ tr_tensor_diagonal_map_match V G (tr_tensor_diagonal_on_ports sock f))`,
  ASM_SIMP_TAC[tr_tensor_diagonal_bal; TR_TENSOR_DIAGONAL_SOCKETS_TAB;
    TR_TENSOR_DIAGONAL_GSOCK_FINITE_DART; TR_TENSOR_DIAGONAL_IN_BAL_TAB; tr_tensor_diagonal_map;
    tr_tensor_diagonal_map_match]);;

let TR_TENSOR_DIAGONAL_MAP_MATCH_UNIQUE = prove
 (`!(V:A->bool) G H (s:A#num->K#K).
     tr_tensor_diagonal_map V G /\ tr_tensor_diagonal_map V H /\ tr_tensor_diagonal_map_match V G s /\ tr_tensor_diagonal_map_match V H s /\
     (!d e. d IN tr_tensor_diagonal_dart V /\ e IN tr_tensor_diagonal_dart V /\ s d = s e ==> d = e)
     ==> !d. d IN tr_tensor_diagonal_dart V ==> G d = H d`,
  ASM_SMT_TAC[tr_tensor_diagonal_map; tr_tensor_diagonal_map_match]);;

let TR_TENSOR_DIAGONAL_MAP_MATCH_RENAME = prove
 (`!(V:A->bool) (W:B->bool) G e e' (s:A#num->K#K).
     tr_tensor_diagonal_map V G /\ tr_tensor_diagonal_equiv V W e e' /\ tr_tensor_diagonal_map_match V G s
     ==> tr_tensor_diagonal_map_match W (tr_tensor_diagonal_map_rename G e e') (s o tr_tensor_diagonal_on_dart e')`,
  ASM_SMT_TAC[tr_tensor_diagonal_map; tr_tensor_diagonal_map_match; tr_tensor_diagonal_equiv;
    tr_tensor_diagonal_map_rename; o_THM; tr_tensor_diagonal_on_dart;
    TR_TENSOR_DIAGONAL_MAP_IN_DART]);;

(* ------------------------------------------------------------------------- *)
(* Environments as sockets.                                                  *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_env_sock = new_definition
 `tr_tensor_diagonal_env_sock (e:A#(num->A#num)) i = ((FST e,i),SND e i)`;;

let TR_TENSOR_DIAGONAL_MAP_MATCH_ENV = prove
 (`!(V:A->bool) G (e:A->B#(num->B#num)).
     tr_tensor_diagonal_map V G /\ (!v. v IN V ==> e v IN tr_tensor_diagonal_env (:B))
     ==> (tr_tensor_diagonal_map_match V G (tr_tensor_diagonal_on_ports tr_tensor_diagonal_env_sock e) <=>
          !v. v IN V ==> e v = tr_tensor_diagonal_map_env G (\u. FST (e u)) v)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_map; tr_tensor_diagonal_map_match;
              TR_TENSOR_DIAGONAL_MAP_IN_DART] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "map") (LABEL_TAC "env")) THEN
  REWRITE_TAC[FORALL_PAIR_THM; tr_tensor_diagonal_on_ports; tr_tensor_diagonal_env_sock;
              tr_tensor_diagonal_swap; PAIR_EQ] THEN
  EQ_TAC THENL
   [DISCH_THEN(LABEL_TAC "m") THEN X_GEN_TAC `v:A` THEN DISCH_TAC THEN
    REWRITE_TAC[tr_tensor_diagonal_map_env] THEN
    MATCH_MP_TAC(MESON[PAIR] `SND (x:B#(num->B#num)) = y ==> x = (FST x, y)`) THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION; tr_tensor_diagonal_port; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN COND_CASES_TAC THENL
     [ASM_SMT_TAC[tr_tensor_diagonal_on_dart];
      USE_THEN "env" (MP_TAC o C MATCH_MP (ASSUME `(v:A) IN V`)) THEN
      REWRITE_TAC[TR_TENSOR_DIAGONAL_ENV_EQUIV; IN_CARTESIAN_PRODUCT; EXTENSIONAL;
                  tr_tensor_diagonal_port; IN_ELIM_THM] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN ASM_REWRITE_TAC[]];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_ENV_NBR]]);;

let TR_TENSOR_DIAGONAL_MAP_MATCH_ENV_OF = prove
 (`!(V:A->bool) G (f:A->B).
     tr_tensor_diagonal_map V G ==> tr_tensor_diagonal_map_match V G (tr_tensor_diagonal_on_ports tr_tensor_diagonal_env_sock (tr_tensor_diagonal_map_env G f))`,
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MAP_MATCH_ENV; TR_TENSOR_DIAGONAL_MAP_ENV_IN; IN_UNIV;
    TR_TENSOR_DIAGONAL_MAP_ENV_SELF; ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* Auxiliary lemmas used by later files Tensor/tr_tensor_diagonal_*.ml:      *)
(* extensional functions, products and sums over cartesian products.         *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_GSOCK_EXTENSIONAL = prove
 (`!(s:A->bool) (f:A->B). EXTENSIONAL s f <=> !x. ~(x IN s) ==> f x = ARB`,
  REWRITE_TAC[GSYM IN_EXTENSIONAL] THEN REWRITE_TAC[IN]);;

let TR_TENSOR_DIAGONAL_GSOCK_CP_INSERT = prove
 (`!(k:K->bool) (s:K->A->bool) a.
     ~(a IN k)
     ==> cartesian_product (a INSERT k) s =
         IMAGE (\p. \i. if i = a then FST p else SND p i) (s a CROSS cartesian_product k s) /\
         (!p q. p IN s a CROSS cartesian_product k s /\ q IN s a CROSS cartesian_product k s /\
                (\i. if i = a then FST p else SND p i) = (\i. if i = a then FST q else SND q i)
                ==> p = q)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`a:K`; `k:K->bool`; `s:K->A->bool`] TR_TENSOR_DIAGONAL_MAP_CP_INSERT) THEN
  SUBGOAL_THEN `(\(x:A,g:K->A). \i:K. if i = a then x else g i) =
                (\p. \i. if i = a then FST p else SND p i)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM]; REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC]);;

let TR_TENSOR_DIAGONAL_GSOCK_SUM_CROSS = prove
 (`!(s:A->bool) (t:B->bool) g.
     FINITE s /\ FINITE t ==> sum (s CROSS t) g = sum s (\x. sum t (\y. g (x,y)))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[SUM_SUM_PRODUCT; CROSS] THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM]);;

let TR_TENSOR_DIAGONAL_HOST_ISUM_CROSS = prove
 (`!(s:A->bool) (t:B->bool) g.
     FINITE s /\ FINITE t ==> isum (s CROSS t) g = isum s (\x. isum t (\y. g (x,y)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:A->bool`; `\x:A. (t:B->bool)`; `\x:A y:B. (g:A#B->int) (x,y)`]
    ISUM_ISUM_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[CROSS] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM]);;

let TR_TENSOR_DIAGONAL_GSOCK_PRODUCT_SUM = prove
 (`!(k:K->bool) (s:K->A->bool) f.
     FINITE k /\ (!i. i IN k ==> FINITE (s i))
     ==> product k (\i. sum (s i) (f i)) =
         sum (cartesian_product k s) (\c. product k (\i. f i (c i)))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`k:K->bool`,`k:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[PRODUCT_CLAUSES; CARTESIAN_PRODUCT_EMPTY; SUM_SING]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:K`; `k:K->bool`] THEN
  REWRITE_TAC[IN_INSERT] THEN STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ANTS_TAC THENL
   [ASM_MESON_TAC[]; DISCH_TAC] THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GSOCK_CP_INSERT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
  ASM_SIMP_TAC[PRODUCT_CLAUSES; REAL_MUL_SUM; FINITE_CARTESIAN_PRODUCT_FINITE] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_IMAGE o rand o snd) THEN
  ANTS_TAC THENL [REWRITE_TAC[] THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GSOCK_SUM_CROSS; o_THM; FINITE_CARTESIAN_PRODUCT_FINITE] THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC SUM_EQ THEN ASM_SMT_TAC[PRODUCT_EQ]);;

let TR_TENSOR_DIAGONAL_GSOCK_REAL_IPRODUCT = prove
 (`!(s:A->bool) f. FINITE s ==> real_of_int (iproduct s f) = product s (\x. real_of_int (f x))`,
  GEN_TAC THEN GEN_TAC THEN SPEC_TAC(`s:A->bool`,`s:A->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[IPRODUCT_CLAUSES; PRODUCT_CLAUSES; int_of_num_th; int_mul_th]);;

let TR_TENSOR_DIAGONAL_GSOCK_IPRODUCT_ISUM = prove
 (`!(k:K->bool) (s:K->A->bool) f.
     FINITE k /\ (!i. i IN k ==> FINITE (s i))
     ==> iproduct k (\i. isum (s i) (f i)) =
         isum (cartesian_product k s) (\c. iproduct k (\i. f i (c i)))`,
  ASM_SIMP_TAC[int_eq; TR_TENSOR_DIAGONAL_GSOCK_REAL_IPRODUCT; int_isum;
    TR_TENSOR_DIAGONAL_GSOCK_PRODUCT_SUM]);;

let TR_TENSOR_DIAGONAL_GSOCK_ITERATE_SIGMA = prove
 (`!op. monoidal op
        ==> !(Ix:K->bool) (V:K->A->bool) (f:K#A->C).
              FINITE Ix /\ (!i. i IN Ix ==> FINITE (V i))
              ==> iterate op (tr_tensor_diagonal_sigma Ix V) f =
                  iterate op Ix (\i. iterate op (V i) (\a. f (i,a)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`Ix:K->bool`; `V:K->A->bool`; `\i:K a:A. (f:K#A->C) (i,a)`]
    (MATCH_MP ITERATE_ITERATE_PRODUCT (ASSUME `monoidal(op:C->C->C)`))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_sigma] THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM]);;
