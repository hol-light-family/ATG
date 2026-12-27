(* ------------------------------------------------------------------------- *)
(* Programming assemblies of windows. Each window type of a family becomes   *)
(* records (one per vertex) whose sockets force every window to appear as a  *)
(* unit: packing and flattening of balanced multisets of records, matching   *)
(* of the glued map, transfer of socket injectivity and of panels across     *)
(* presentations; the factorization of a configuration weight over glued     *)
(* windows by boundary messages; terminal observations of multisets of       *)
(* records; counting of soups and tuples of soups.                           *)
(*                                                                           *)
(* Encoding (as in Tensor/tr_tensor_diagonal_grammar_socket.ml,              *)
(* Tensor/tr_tensor_diagonal_grammar_knit.ml and                             *)
(* Tensor/tr_tensor_diagonal_disk_window.ml):                                *)
(* - Multisets are count functions; the count of x in m is m x, membership   *)
(*   is x IN tr_tensor_diagonal_msupp m, the sum of f over m is              *)
(*   tr_tensor_diagonal_mnsum m f (numbers) or tr_tensor_diagonal_misum m f  *)
(*   (integers). Identities on bind, map and observations assume finite      *)
(*   supports (tr_tensor_diagonal_multiset over UNIV).                       *)
(* - A family of windows is W : T->(A)tr_tensor_diagonal_window on a tag     *)
(*   set Tx with arities k : T->num; all windows share the vertex type A     *)
(*   (Tensor/tr_tensor_diagonal_disk_window.ml). Theorems assume the windows *)
(*   of the relevant tags valid. The vertices of the family are              *)
(*   tr_tensor_diagonal_window_vert, its stubs                               *)
(*   tr_tensor_diagonal_window_stubs, the inclusion of the darts of the      *)
(*   window i is tr_tensor_diagonal_map_embed_dart i, an involution of the   *)
(*   stubs is a wiring wir.                                                  *)
(* - The keys have the sum type ((T#A)#num)+K; the set                       *)
(*   tr_tensor_diagonal_grammar_zipper_key Tx W Ks collects them (darts of   *)
(*   the records and a key set Ks of the outer sockets), with                *)
(*   TR_TENSOR_DIAGONAL_GRAMMAR_ZIPPER_SOCK_KEY for building knits from the  *)
(*   sockets. tr_tensor_diagonal_grammar_zipper_external                     *)
(*   does not take the windows; tr_tensor_diagonal_grammar_zipper_socket     *)
(*   and tr_tensor_diagonal_grammar_zipper_sock take the arities k and       *)
(*   choose the stub index of a stub dart with Hilbert choice;               *)
(*   tr_tensor_diagonal_grammar_zipper_leader chooses a vertex of the        *)
(*   window (nonempty windows).                                              *)
(* - TR_TENSOR_DIAGONAL_BAL_COUNT_EQ and TR_TENSOR_DIAGONAL_SOCKETS_COUNT    *)
(*   ask the uniqueness of the given sockets only among the records in the   *)
(*   support of m.                                                           *)
(* - tr_tensor_diagonal_grammar_zipper_windows W f is the family i to        *)
(*   W (f i) with arities i to k (f i);                                      *)
(*   tr_tensor_diagonal_grammar_zipper_present f does not take the windows;  *)
(*   tr_tensor_diagonal_grammar_zipper_stubs edge f s is                     *)
(*   edge (f (FST s)) (SND s). TR_TENSOR_DIAGONAL_GRAMMAR_ZIPPER_PACK_FLAT   *)
(*   only assumes the windows of the tags nonempty and                       *)
(*   TR_TENSOR_DIAGONAL_GRAMMAR_ZIPPER_TAB_PRESENT only finite.              *)
(* - tr_tensor_diagonal_window_boundary Ix k wir l is the set of message     *)
(*   functions on the stubs, EXTENSIONAL on the stubs, fitting the wiring    *)
(*   and with components below 2 EXP l;                                      *)
(*   tr_tensor_diagonal_window_boundary_get y i is the function s to         *)
(*   y (i,s). FINITE is part of TR_TENSOR_DIAGONAL_WINDOW_BOUNDARY_CARD.     *)
(* - tr_tensor_diagonal_window_part takes the arity n. In                    *)
(*   TR_TENSOR_DIAGONAL_WINDOW_FACTOR and                                    *)
(*   TR_TENSOR_DIAGONAL_WINDOW_DECK_FACTOR all local rules share one state   *)
(*   type S and the families of states are the members of                    *)
(*   tr_tensor_diagonal_local_rule_states.                                   *)
(* - tr_tensor_diagonal_observations is the count function of the pairs      *)
(*   (terminal index, bit), defined directly by its counts.                  *)
(*   TR_TENSOR_DIAGONAL_KNIT_ROOTS_OBS, _KNIT_VALID_OBS and                  *)
(*   _KNIT_TERMS_ZERO assume the multiset over the records of the knit       *)
(*   (tr_tensor_diagonal_knit_valid includes this typing).                   *)
(* - Counting lemmas (TR_TENSOR_DIAGONAL_GRAMMAR_FINITE_CARD_SOUP,           *)
(*   _CARD_SOUPS): the sets counted and their alphabets are finite sets Ys,  *)
(*   Xs, Zs i (one type for the family Zs); FINITE Ys is concluded.          *)
(* - TR_TENSOR_DIAGONAL_GRAMMAR_ZIPPER_COUNT_PACK is an internal lemma.      *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)
(* Pruned for this repository: 98 of the 108 theorems of this file are kept. *)

type_invention_error := false;;
needs "Tensor/tr_tensor_diagonal_disk_window.ml";;
needs "Tensor/tr_tensor_diagonal_grammar_project.ml";;
needs "Tensor/tr_tensor_diagonal_soup.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Transfer of soundness across presentations; counting sockets.             *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_GZIP_INT_NSUM = prove
 (`!(s:A->bool) f. FINITE s ==> &(nsum s f):int = isum s (\x. &(f x))`,
  MATCH_ACCEPT_TAC REAL_OF_NUM_ISUM);;

let TR_TENSOR_DIAGONAL_GZIP_MBIND_MNSUM = prove
 (`!(m:Y->num) (g:Y->X->num).
     tr_tensor_diagonal_mbind m g = \z. tr_tensor_diagonal_mnsum m (\x. g x z)`,
  REWRITE_TAC[tr_tensor_diagonal_mbind; tr_tensor_diagonal_mnsum]);;

let TR_TENSOR_DIAGONAL_GZIP_MBIND_SUPP = prove
 (`!(m:Y->num) (g:Y->X->num).
     tr_tensor_diagonal_msupp (tr_tensor_diagonal_mbind m g) SUBSET
     UNIONS (IMAGE (\y. tr_tensor_diagonal_msupp (g y)) (tr_tensor_diagonal_msupp m))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SUBSET; IN_UNIONS; EXISTS_IN_IMAGE] THEN
  X_GEN_TAC `x:X` THEN REWRITE_TAC[tr_tensor_diagonal_msupp; IN_ELIM_THM; tr_tensor_diagonal_mbind] THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN ASM_SIMP_TAC[NOT_EXISTS_THM; DE_MORGAN_THM; NSUM_EQ_0;
    MULT_EQ_0]);;

let TR_TENSOR_DIAGONAL_GZIP_UNIONS_FINITE = prove
 (`!(m:Y->num) (g:Y->X->num).
     FINITE (tr_tensor_diagonal_msupp m) /\ (!y. y IN tr_tensor_diagonal_msupp m ==> FINITE (tr_tensor_diagonal_msupp (g y)))
     ==> FINITE (UNIONS (IMAGE (\y. tr_tensor_diagonal_msupp (g y)) (tr_tensor_diagonal_msupp m)))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[FINITE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE]);;

let TR_TENSOR_DIAGONAL_GZIP_MNSUM_SUPERSET = prove
 (`!(m:X->num) h U.
     FINITE U /\ tr_tensor_diagonal_msupp m SUBSET U
     ==> tr_tensor_diagonal_mnsum m h = nsum U (\x. m x * h x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_mnsum] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC NSUM_SUPERSET THEN ASM_SIMP_TAC[tr_tensor_diagonal_msupp; IN_ELIM_THM; MULT_EQ_0]);;

let TR_TENSOR_DIAGONAL_GZIP_MNSUM_MBIND = prove
 (`!(m:Y->num) (g:Y->X->num) h.
     FINITE (tr_tensor_diagonal_msupp m) /\
     (!y. y IN tr_tensor_diagonal_msupp m ==> FINITE (tr_tensor_diagonal_msupp (g y)))
     ==> tr_tensor_diagonal_mnsum (tr_tensor_diagonal_mbind m g) h =
         tr_tensor_diagonal_mnsum m (\y. tr_tensor_diagonal_mnsum (g y) h)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `U = UNIONS (IMAGE (\y. tr_tensor_diagonal_msupp ((g:Y->X->num) y)) (tr_tensor_diagonal_msupp (m:Y->num)))` THEN
  SUBGOAL_THEN `FINITE (U:X->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "U" THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_GZIP_UNIONS_FINITE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_mbind (m:Y->num) (g:Y->X->num)`; `h:X->num`; `U:X->bool`]
    TR_TENSOR_DIAGONAL_GZIP_MNSUM_SUPERSET) THEN
  ANTS_TAC THENL [EXPAND_TAC "U" THEN ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_GZIP_MBIND_SUPP]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_mbind; GSYM NSUM_RMUL] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) NSUM_SWAP o lhand o snd) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_mnsum] THEN MATCH_MP_TAC NSUM_EQ THEN
  X_GEN_TAC `y:Y` THEN DISCH_TAC THEN BETA_TAC THEN
  REWRITE_TAC[GSYM MULT_ASSOC; NSUM_LMUL] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC NSUM_SUPERSET THEN CONJ_TAC THENL
   [EXPAND_TAC "U" THEN REWRITE_TAC[SUBSET; IN_UNIONS; EXISTS_IN_IMAGE] THEN ASM_MESON_TAC[];
    REWRITE_TAC[tr_tensor_diagonal_msupp; IN_ELIM_THM; MULT_EQ_0] THEN MESON_TAC[]]);;

let TR_TENSOR_DIAGONAL_GZIP_MBIND_ASSOC = prove
 (`!(m:Y->num) (f:Y->X->num) (g:X->Z->num).
     FINITE (tr_tensor_diagonal_msupp m) /\
     (!y. y IN tr_tensor_diagonal_msupp m ==> FINITE (tr_tensor_diagonal_msupp (f y)))
     ==> tr_tensor_diagonal_mbind (tr_tensor_diagonal_mbind m f) g =
         tr_tensor_diagonal_mbind m (\y. tr_tensor_diagonal_mbind (f y) g)`,
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GZIP_MBIND_MNSUM; TR_TENSOR_DIAGONAL_GZIP_MNSUM_MBIND]);;

let TR_TENSOR_DIAGONAL_GZIP_MCARD_MNSUM = prove
 (`!m:X->num. tr_tensor_diagonal_mcard m = tr_tensor_diagonal_mnsum m (\x. 1)`,
  REWRITE_TAC[tr_tensor_diagonal_mcard; tr_tensor_diagonal_mnsum; MULT_CLAUSES; ETA_AX]);;

let TR_TENSOR_DIAGONAL_GZIP_MCARD_MBIND = prove
 (`!(m:Y->num) (g:Y->X->num).
     FINITE (tr_tensor_diagonal_msupp m) /\
     (!y. y IN tr_tensor_diagonal_msupp m ==> FINITE (tr_tensor_diagonal_msupp (g y)))
     ==> tr_tensor_diagonal_mcard (tr_tensor_diagonal_mbind m g) =
         tr_tensor_diagonal_mnsum m (\y. tr_tensor_diagonal_mcard (g y))`,
  SIMP_TAC[TR_TENSOR_DIAGONAL_GZIP_MCARD_MNSUM; TR_TENSOR_DIAGONAL_GZIP_MNSUM_MBIND]);;

let TR_TENSOR_DIAGONAL_GZIP_MISUM_SUPERSET = prove
 (`!(m:X->num) h U.
     FINITE U /\ tr_tensor_diagonal_msupp m SUBSET U
     ==> tr_tensor_diagonal_misum m h = isum U (\x. &(m x) * h x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_misum] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC ISUM_SUPERSET THEN ASM_SIMP_TAC[tr_tensor_diagonal_msupp; IN_ELIM_THM;
    INT_MUL_LZERO]);;

let TR_TENSOR_DIAGONAL_GZIP_MISUM_MBIND = prove
 (`!(m:Y->num) (g:Y->X->num) h.
     FINITE (tr_tensor_diagonal_msupp m) /\
     (!y. y IN tr_tensor_diagonal_msupp m ==> FINITE (tr_tensor_diagonal_msupp (g y)))
     ==> tr_tensor_diagonal_misum (tr_tensor_diagonal_mbind m g) h =
         tr_tensor_diagonal_misum m (\y. tr_tensor_diagonal_misum (g y) h)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `U = UNIONS (IMAGE (\y. tr_tensor_diagonal_msupp ((g:Y->X->num) y)) (tr_tensor_diagonal_msupp (m:Y->num)))` THEN
  SUBGOAL_THEN `FINITE (U:X->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "U" THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_GZIP_UNIONS_FINITE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_mbind (m:Y->num) (g:Y->X->num)`; `h:X->int`; `U:X->bool`]
    TR_TENSOR_DIAGONAL_GZIP_MISUM_SUPERSET) THEN
  ANTS_TAC THENL [EXPAND_TAC "U" THEN ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_GZIP_MBIND_SUPP]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_mbind; TR_TENSOR_DIAGONAL_GZIP_INT_NSUM; GSYM ISUM_RMUL] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ISUM_SWAP o lhand o snd) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_misum] THEN MATCH_MP_TAC ISUM_EQ THEN
  X_GEN_TAC `y:Y` THEN DISCH_TAC THEN BETA_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL; GSYM INT_MUL_ASSOC; ISUM_LMUL] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC ISUM_SUPERSET THEN CONJ_TAC THENL
   [EXPAND_TAC "U" THEN REWRITE_TAC[SUBSET; IN_UNIONS; EXISTS_IN_IMAGE] THEN ASM_MESON_TAC[];
    SIMP_TAC[tr_tensor_diagonal_msupp; IN_ELIM_THM; INT_MUL_LZERO]]);;

let TR_TENSOR_DIAGONAL_GZIP_MBIND_MMAP = prove
 (`!(f:Y->X) (m:Y->num) (g:X->Z->num).
     FINITE (tr_tensor_diagonal_msupp m)
     ==> tr_tensor_diagonal_mbind (tr_tensor_diagonal_mmap f m) g =
         tr_tensor_diagonal_mbind m (\y. g (f y))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:Z` THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_mbind; TR_TENSOR_DIAGONAL_GZIP_MMAP_SUPP] THEN
  MP_TAC(ISPECL [`f:Y->X`; `\y. (m:Y->num) y * (g:X->Z->num) (f y) z`; `tr_tensor_diagonal_msupp (m:Y->num)`]
    NSUM_IMAGE_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `x:X` THEN REWRITE_TAC[IN_IMAGE] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_mmap; GSYM NSUM_RMUL; IN_ELIM_THM; tr_tensor_diagonal_msupp] THEN
  MATCH_MP_TAC NSUM_EQ THEN SIMP_TAC[IN_ELIM_THM]);;

let TR_TENSOR_DIAGONAL_GZIP_COND10 = prove
 (`!P. ((if P then 1 else 0) = 0) <=> ~P`,
  GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let TR_TENSOR_DIAGONAL_GZIP_MULTISET_UNIV = prove
 (`!(X:A->bool) m. tr_tensor_diagonal_multiset X m ==> tr_tensor_diagonal_multiset (:A) m`,
  SIMP_TAC[tr_tensor_diagonal_multiset; SUBSET_UNIV]);;

let TR_TENSOR_DIAGONAL_GZIP_MCARD_EQ_0 = prove
 (`!m:A->num. FINITE (tr_tensor_diagonal_msupp m)
              ==> (tr_tensor_diagonal_mcard m = 0 <=> m = tr_tensor_diagonal_mempty)`,
  ASM_SIMP_TAC[tr_tensor_diagonal_mcard; NSUM_EQ_0_IFF; tr_tensor_diagonal_mempty; FUN_EQ_THM;
    tr_tensor_diagonal_msupp; IN_ELIM_THM]);;

let TR_TENSOR_DIAGONAL_GZIP_GEOM = prove
 (`!a n. nsum (0..n) (\c. a EXP c * (a + 1) EXP (n - c)) + a EXP (n + 1) = (a + 1) EXP (n + 1)`,
  GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[NSUM_SING_NUMSEG; SUB_REFL; EXP; MULT_CLAUSES; ADD_CLAUSES; EXP_1] THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[NSUM_CLAUSES_NUMSEG; LE_0; SUB_REFL; EXP; MULT_CLAUSES] THEN
  SUBGOAL_THEN `nsum (0..n) (\c. a EXP c * (a + 1) EXP (SUC n - c)) =
                (a + 1) * nsum (0..n) (\c. a EXP c * (a + 1) EXP (n - c))` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM NSUM_LMUL] THEN MATCH_MP_TAC NSUM_EQ_NUMSEG THEN
    ASM_SMT_TAC[EXP];
    ALL_TAC] THEN
  ASM_SMT_TAC[EXP_ADD; RIGHT_ADD_DISTRIB]);;

let TR_TENSOR_DIAGONAL_GZIP_MEMPTY = prove
 (`!X:A->bool. tr_tensor_diagonal_msupp (tr_tensor_diagonal_mempty:A->num) = {} /\
               tr_tensor_diagonal_mcard (tr_tensor_diagonal_mempty:A->num) = 0 /\
               tr_tensor_diagonal_multiset X (tr_tensor_diagonal_mempty:A->num)`,
  GEN_TAC THEN
  SUBGOAL_THEN `tr_tensor_diagonal_msupp (tr_tensor_diagonal_mempty:A->num) = {}` ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; tr_tensor_diagonal_msupp; tr_tensor_diagonal_mempty; IN_ELIM_THM; NOT_IN_EMPTY];
    ASM_REWRITE_TAC[tr_tensor_diagonal_mcard; tr_tensor_diagonal_multiset; NSUM_CLAUSES;
                    FINITE_EMPTY; EMPTY_SUBSET]]);;

let TR_TENSOR_DIAGONAL_GZIP_MSETS_LE = prove
 (`!(Xs:A->bool) n.
     FINITE Xs
     ==> FINITE {m | tr_tensor_diagonal_multiset Xs m /\ tr_tensor_diagonal_mcard m <= n} /\
         CARD {m | tr_tensor_diagonal_multiset Xs m /\ tr_tensor_diagonal_mcard m <= n} <= (CARD Xs + 1) EXP n`,
  MATCH_ACCEPT_TAC TR_TENSOR_DIAGONAL_SOUPL_MSET_BOUND);;

let TR_TENSOR_DIAGONAL_GZIP_INJ_BOUND = prove
 (`!(f:Y->Z) Ys Ts N.
     IMAGE f Ys SUBSET Ts /\ FINITE Ts /\ CARD Ts <= N /\
     (!y z. y IN Ys /\ z IN Ys /\ f y = f z ==> y = z)
     ==> FINITE Ys /\ CARD Ys <= N`,
  ASM_SMT_TAC[FINITE_IMAGE_INJ_EQ; FINITE_SUBSET; CARD_IMAGE_INJ; CARD_SUBSET]);;

let TR_TENSOR_DIAGONAL_GZIP_TUPLE_ARITH = prove
 (`!m J n (Zs:Z->bool) (sz:Z->num).
     FINITE Zs /\ (!z. z IN Zs ==> sz z <= n) /\
     (!c. CARD {z | z IN Zs /\ sz z = c} <= (m + 1) EXP c)
     ==> nsum Zs (\z. (m + 2) EXP ((n - sz z) + J)) <= (m + 2) EXP (n + SUC J)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`sz:Z->num`; `\z:Z. (m + 2) EXP ((n - sz z) + J)`; `Zs:Z->bool`; `0..n`] NSUM_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_NUMSEG; LE_0]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  TRANS_TAC LE_TRANS `nsum (0..n) (\c. (m + 1) EXP c * (m + 2) EXP ((n - c) + J))` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[NSUM_LE_NUMSEG; NSUM_CONST; FINITE_RESTRICT;
      LE_MULT_RCANCEL];
    ALL_TAC] THEN
  SUBGOAL_THEN `!c. (m + 1) EXP c * (m + 2) EXP ((n - c) + J) =
                    ((m + 1) EXP c * (m + 2) EXP (n - c)) * (m + 2) EXP J`
   (fun th -> REWRITE_TAC[th]) THENL [REWRITE_TAC[EXP_ADD; MULT_ASSOC]; ALL_TAC] THEN
  REWRITE_TAC[NSUM_RMUL] THEN
  SUBGOAL_THEN `(m + 2) EXP (n + SUC J) = (m + 2) EXP (n + 1) * (m + 2) EXP J` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[LE_MULT_RCANCEL] THEN DISJ1_TAC THEN
  MP_TAC(ISPECL [`m + 1`; `n:num`] TR_TENSOR_DIAGONAL_GZIP_GEOM) THEN
  REWRITE_TAC[ARITH_RULE `(m + 1) + 1 = m + 2`] THEN ARITH_TAC);;

let TR_TENSOR_DIAGONAL_GZIP_COUNT_TUPLES = prove
 (`!(Ix:I->bool). FINITE Ix ==>
     !(U:I->Z->bool) (sz:I->Z->num) m (Ys:Y->bool) (f:Y->I->Z) n.
       (!i c. i IN Ix ==> FINITE {z | z IN U i /\ sz i z = c} /\
                          CARD {z | z IN U i /\ sz i z = c} <= (m + 1) EXP c) /\
       (!y i. y IN Ys /\ i IN Ix ==> f y i IN U i) /\
       (!y. y IN Ys ==> nsum Ix (\i. sz i (f y i)) <= n) /\
       (!y z. y IN Ys /\ z IN Ys /\ (!i. i IN Ix ==> f y i = f z i) ==> y = z)
       ==> FINITE Ys /\ CARD Ys <= (m + 2) EXP (n + CARD Ix)`,
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY; CARD_CLAUSES; ADD_CLAUSES] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC FINITE_CARD_LE_SUBSET THEN
    ASM_CASES_TAC `Ys:Y->bool = {}` THENL
     [EXISTS_TAC `{}:Y->bool` THEN ASM_REWRITE_TAC[SUBSET_REFL; FINITE_EMPTY; CARD_CLAUSES; LE_0];
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
      ASM_SMT_TAC[FINITE_SING; CARD_SING; EXP_EQ_0]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:I`; `J:I->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "comp")
    (CONJUNCTS_THEN2 (LABEL_TAC "val") (CONJUNCTS_THEN2 (LABEL_TAC "sum") (LABEL_TAC "inj")))) THEN
  SUBGOAL_THEN `!y:Y. y IN Ys ==> (f:Y->I->Z) y a IN U a /\
                      (sz:I->Z->num) a (f y a) + nsum J (\i. sz i (f y i)) <= n`
   (LABEL_TAC "ya") THENL
   [ASM_SMT_TAC[NSUM_CLAUSES]; ALL_TAC] THEN
  ABBREV_TAC `Zs = {z:Z | z IN U (a:I) /\ (sz:I->Z->num) a z <= n}` THEN
  SUBGOAL_THEN `!y:Y. y IN Ys ==> (f:Y->I->Z) y a IN Zs` (LABEL_TAC "inZ") THENL
   [X_GEN_TAC `y:Y` THEN DISCH_TAC THEN EXPAND_TAC "Zs" THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (Zs:Z->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "Zs" THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `UNIONS (IMAGE (\c. {z:Z | z IN U (a:I) /\ (sz:I->Z->num) a z = c}) (0..n))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[FINITE_UNIONS; FORALL_IN_IMAGE] THEN ASM_SMT_TAC[FINITE_IMAGE; FINITE_NUMSEG];
      REWRITE_TAC[SUBSET; IN_UNIONS; EXISTS_IN_IMAGE; IN_ELIM_THM; IN_NUMSEG; LE_0] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:Z. z IN Zs
          ==> FINITE {y:Y | y IN Ys /\ (f:Y->I->Z) y a = z} /\
              CARD {y:Y | y IN Ys /\ f y a = z} <= (m + 2) EXP ((n - (sz:I->Z->num) a z) + CARD (J:I->bool))`
   (LABEL_TAC "fib") THENL
   [X_GEN_TAC `z:Z` THEN EXPAND_TAC "Zs" THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    USE_THEN "ih" (MP_TAC o SPECL [`U:I->Z->bool`; `sz:I->Z->num`; `m:num`;
       `{y:Y | y IN Ys /\ (f:Y->I->Z) y a = z}`; `f:Y->I->Z`; `n - (sz:I->Z->num) a z`]) THEN
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [REPEAT GEN_TAC THEN DISCH_TAC THEN USE_THEN "comp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_INSERT];
      REPEAT STRIP_TAC THEN USE_THEN "val" MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_INSERT];
      ASM_SMT_TAC[];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (Ys:Y->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `UNIONS (IMAGE (\z:Z. {y:Y | y IN Ys /\ (f:Y->I->Z) y a = z}) Zs)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[FINITE_UNIONS; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[FINITE_IMAGE];
      REWRITE_TAC[SUBSET; IN_UNIONS; EXISTS_IN_IMAGE; IN_ELIM_THM] THEN ASM_SMT_TAC[]];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `CARD (Ys:Y->bool) = nsum Zs (\z:Z. CARD {y:Y | y IN Ys /\ (f:Y->I->Z) y a = z})`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_NSUM] THEN
    MP_TAC(ISPECL [`\y:Y. (f:Y->I->Z) y a`; `\y:Y. 1`; `Ys:Y->bool`; `Zs:Z->bool`] NSUM_GROUP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_SMT_TAC[NSUM_EQ; CARD_EQ_NSUM];
    ALL_TAC] THEN
  TRANS_TAC LE_TRANS `nsum Zs (\z:Z. (m + 2) EXP ((n - (sz:I->Z->num) a z) + CARD (J:I->bool)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NSUM_LE THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[CARD_CLAUSES] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_GZIP_TUPLE_ARITH THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [EXPAND_TAC "Zs" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  X_GEN_TAC `c:num` THEN
  TRANS_TAC LE_TRANS `CARD {z:Z | z IN U (a:I) /\ (sz:I->Z->num) a z = c}` THEN
  USE_THEN "comp" (MP_TAC o SPECL [`a:I`; `c:num`]) THEN REWRITE_TAC[IN_INSERT] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[] THEN
  EXPAND_TAC "Zs" THEN SET_TAC[]);;

let TR_TENSOR_DIAGONAL_GZIP_CARD_STUBS = prove
 (`!(Ix:K->bool) k.
     FINITE Ix
     ==> FINITE (tr_tensor_diagonal_window_stubs Ix k) /\
         CARD (tr_tensor_diagonal_window_stubs Ix k) = nsum Ix k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_window_stubs] THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GPROJ_FINITE_SIGMA; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Ix:K->bool`; `\i:K. {s:num | s < k i}`; `\z:K#num. T`]
    TR_TENSOR_DIAGONAL_MULTISET_TAB_SIGMA) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN(MP_TAC o C AP_THM `T`) THEN
  REWRITE_TAC[tr_tensor_diagonal_multiset_tab; SET_RULE `!s:A->bool. {x | x IN s} = s`;
    CARD_NUMSEG_LT] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ETA_AX]);;

let TR_TENSOR_DIAGONAL_GZIP_EMBED_STUB_IN = prove
 (`!b (Ix:I->bool) k (W:I->(A)tr_tensor_diagonal_window) x.
     (!i. i IN Ix ==> tr_tensor_diagonal_window b (k i) (W i)) /\
     x IN tr_tensor_diagonal_window_stubs Ix k
     ==> tr_tensor_diagonal_window_embed_stub W x IN
         tr_tensor_diagonal_dart (tr_tensor_diagonal_window_vert Ix W)`,
  ASM_SIMP_TAC[tr_tensor_diagonal_window_stubs; TR_TENSOR_DIAGONAL_MAP_IN_SIGMA;
    IN_ELIM_THM; tr_tensor_diagonal_window_embed_stub; tr_tensor_diagonal_map_embed_stub;
    tr_tensor_diagonal_window_vert; TR_TENSOR_DIAGONAL_MAP_EMBED_DART_IN;
    tr_tensor_diagonal_window]);;

let TR_TENSOR_DIAGONAL_GZIP_BIJ_EQUIV = prove
 (`!(X:A->bool) (Y:B->bool) e. BIJ e X Y ==> ?e'. tr_tensor_diagonal_equiv X Y e e'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BIJ; INJ; SURJ] THEN ASM_SMT_TAC[tr_tensor_diagonal_equiv]);;

let TR_TENSOR_DIAGONAL_GZIP_PANEL_CONG = prove
 (`!b (V:A->bool) G H terminal terminal'.
     (!d. d IN tr_tensor_diagonal_dart V ==> H d = G d) /\
     (!v. v IN V ==> terminal' v = terminal v) /\
     tr_tensor_diagonal_map_panel b V G terminal
     ==> tr_tensor_diagonal_map_panel b V H terminal'`,
  MESON_TAC[TR_TENSOR_DIAGONAL_GRSPEC_PANEL_CONG]);;

let TR_TENSOR_DIAGONAL_GZIP_OBS1 = prove
 (`!(t:num option) (c:bool).
     FINITE (tr_tensor_diagonal_msupp (\y:num#bool. if t = SOME (FST y) /\ c = SND y then 1 else 0)) /\
     tr_tensor_diagonal_mcard (\y:num#bool. if t = SOME (FST y) /\ c = SND y then 1 else 0) =
     if t = NONE then 0 else 1`,
  GEN_TAC THEN GEN_TAC THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `a:num` SUBST1_TAC) (ISPEC `t:num option` (cases "option")) THEN
  REWRITE_TAC[distinctness "option"; injectivity "option"; tr_tensor_diagonal_mcard] THENL
   [REWRITE_TAC[tr_tensor_diagonal_msupp; EMPTY_GSPEC; FINITE_EMPTY; NSUM_CLAUSES];
    SUBGOAL_THEN `tr_tensor_diagonal_msupp (\y:num#bool. if a = FST y /\ c = SND y then 1 else 0) = {(a,c)}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; tr_tensor_diagonal_msupp; IN_ELIM_THM; IN_SING; FORALL_PAIR_THM; PAIR_EQ;
                  TR_TENSOR_DIAGONAL_GZIP_COND10] THEN MESON_TAC[];
      REWRITE_TAC[FINITE_SING; NSUM_SING]]]);;

let TR_TENSOR_DIAGONAL_MAP_MATCH_TRANSFER = prove
 (`!b (V:A->bool) (W:B->bool) G H (sock:X->num->K#K) f g (terminal:X->num option).
     FINITE V /\ FINITE W /\ tr_tensor_diagonal_map V G /\ tr_tensor_diagonal_map W H /\
     tr_tensor_diagonal_map_match V G (tr_tensor_diagonal_on_ports sock f) /\
     tr_tensor_diagonal_map_match W H (tr_tensor_diagonal_on_ports sock g) /\
     tr_tensor_diagonal_multiset_tab V f = tr_tensor_diagonal_multiset_tab W g /\
     (!d e. d IN tr_tensor_diagonal_dart V /\ e IN tr_tensor_diagonal_dart V /\
            tr_tensor_diagonal_on_ports sock f d = tr_tensor_diagonal_on_ports sock f e
            ==> d = e) /\
     tr_tensor_diagonal_map_panel b V G (terminal o f)
     ==> (!d e. d IN tr_tensor_diagonal_dart W /\ e IN tr_tensor_diagonal_dart W /\
                tr_tensor_diagonal_on_ports sock g d = tr_tensor_diagonal_on_ports sock g e
                ==> d = e) /\
         tr_tensor_diagonal_map_panel b W H (terminal o g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`V:A->bool`; `W:B->bool`; `f:A->X`; `g:B->X`] TR_TENSOR_DIAGONAL_MULTISET_TAB_EQ_IFF) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:A->B` (X_CHOOSE_THEN `h':B->A`
    (CONJUNCTS_THEN2 (fun th -> ASSUME_TAC th THEN STRIP_ASSUME_TAC(REWRITE_RULE[tr_tensor_diagonal_equiv] th))
                     ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `(!w. w IN W ==> (f:A->X) ((h':B->A) w) = g w) /\
    (!d. d IN tr_tensor_diagonal_dart (W:B->bool)
     ==> tr_tensor_diagonal_on_dart (h':B->A) d IN tr_tensor_diagonal_dart V /\
         tr_tensor_diagonal_on_ports (sock:X->num->K#K) f (tr_tensor_diagonal_on_dart h' d) =
         tr_tensor_diagonal_on_ports sock g d) /\
    (!d e. d IN tr_tensor_diagonal_dart (W:B->bool) /\ e IN tr_tensor_diagonal_dart W /\
     tr_tensor_diagonal_on_ports (sock:X->num->K#K) g d = tr_tensor_diagonal_on_ports sock g e
     ==> d = e)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART; tr_tensor_diagonal_on_ports;
     tr_tensor_diagonal_on_dart];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `tr_tensor_diagonal_map (W:B->bool) (tr_tensor_diagonal_map_rename (G:A#num->A#num) (h:A->B) (h':B->A))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MAP_RENAME]; ALL_TAC] THEN
  SUBGOAL_THEN `tr_tensor_diagonal_map_match (W:B->bool)
                  (tr_tensor_diagonal_map_rename (G:A#num->A#num) (h:A->B) (h':B->A))
                  (tr_tensor_diagonal_on_ports (sock:X->num->K#K) (g:B->X))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`V:A->bool`; `W:B->bool`; `G:A#num->A#num`; `h:A->B`; `h':B->A`;
                   `tr_tensor_diagonal_on_ports (sock:X->num->K#K) (f:A->X)`]
      TR_TENSOR_DIAGONAL_MAP_MATCH_RENAME) THEN
    ASM_SMT_TAC[tr_tensor_diagonal_map_match; tr_tensor_diagonal_map; o_THM];
    ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_GZIP_PANEL_CONG THEN
  MAP_EVERY EXISTS_TAC [`tr_tensor_diagonal_map_rename (G:A#num->A#num) (h:A->B) (h':B->A)`;
                        `((terminal:X->num option) o (f:A->X)) o (h':B->A)`] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_MATCH_UNIQUE; o_THM; TR_TENSOR_DIAGONAL_MAP_PANEL_RENAME]);;

(* A socket contributed by one record at one port counts that record.        *)

let TR_TENSOR_DIAGONAL_SOCKETS_COUNT = prove
 (`!(sock:X->num->K#K) m x p.
     tr_tensor_diagonal_multiset (:X) m /\ p < 4 /\
     (!y i. y IN tr_tensor_diagonal_msupp m /\ i < 4 /\ sock y i = sock x p
            ==> y = x /\ i = p)
     ==> tr_tensor_diagonal_sockets sock m (sock x p) = m x`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_sockets; tr_tensor_diagonal_mbind; tr_tensor_diagonal_multiset_tab;
              tr_tensor_diagonal_port; IN_ELIM_THM] THEN
  TRANS_TAC EQ_TRANS `nsum (tr_tensor_diagonal_msupp (m:X->num)) (\y. if y = x then m x else 0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `y:X` THEN DISCH_TAC THEN BETA_TAC THEN
    COND_CASES_TAC THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      SUBGOAL_THEN `{i | i < 4 /\ (sock:X->num->K#K) x i = sock x p} = {p}` SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN ASM_MESON_TAC[];
        REWRITE_TAC[CARD_SING; MULT_CLAUSES]];
      SUBGOAL_THEN `{i | i < 4 /\ (sock:X->num->K#K) y i = sock x p} = {}` SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN ASM_MESON_TAC[];
        REWRITE_TAC[CARD_CLAUSES; MULT_CLAUSES]]];
    REWRITE_TAC[NSUM_DELTA; tr_tensor_diagonal_msupp; IN_ELIM_THM] THEN MESON_TAC[]]);;

let TR_TENSOR_DIAGONAL_BAL_COUNT_EQ = prove
 (`!(sock:X->num->K#K) m x y p q.
     tr_tensor_diagonal_multiset (:X) m /\ tr_tensor_diagonal_bal sock m /\ p < 4 /\ q < 4 /\
     (!z i. z IN tr_tensor_diagonal_msupp m /\ i < 4 /\ sock z i = sock x p
            ==> z = x /\ i = p) /\
     (!z i. z IN tr_tensor_diagonal_msupp m /\ i < 4 /\ sock z i = sock y q
            ==> z = y /\ i = q) /\
     sock y q = tr_tensor_diagonal_swap (sock x p)
     ==> m x = m y`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SOCKETS_COUNT; tr_tensor_diagonal_bal;
    tr_tensor_diagonal_in_bal]);;

(* Matching of a socket marking on an index set.                             *)

let tr_tensor_diagonal_fits = new_definition
 `tr_tensor_diagonal_fits (Ix:I->bool) (wir:I->I) (s:I->K#K) <=>
    !i. i IN Ix ==> s (wir i) = tr_tensor_diagonal_swap (s i)`;;

(* ------------------------------------------------------------------------- *)
(* Windows: internal matching, stubs of a family, gluing.                    *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_window_inside = new_definition
 `tr_tensor_diagonal_window_inside n (W:(A)tr_tensor_diagonal_window) (s:A#num->K#K) <=>
    !d. d IN tr_tensor_diagonal_dart (tr_tensor_diagonal_window_V W) /\
        ~(?i. i < n /\ tr_tensor_diagonal_window_stub W i = d)
        ==> s (tr_tensor_diagonal_window_G W d) = tr_tensor_diagonal_swap (s d)`;;

let TR_TENSOR_DIAGONAL_WINDOW_FLIP_OUT = prove
 (`!b n (W:(A)tr_tensor_diagonal_window) d.
     tr_tensor_diagonal_window b n W /\
     d IN tr_tensor_diagonal_dart (tr_tensor_diagonal_window_V W) /\
     ~(?i. i < n /\ tr_tensor_diagonal_window_stub W i = d)
     ==> tr_tensor_diagonal_window_G W d IN tr_tensor_diagonal_dart (tr_tensor_diagonal_window_V W) /\
         ~(?i. i < n /\ tr_tensor_diagonal_window_stub W i = tr_tensor_diagonal_window_G W d)`,
  ASM_SMT_TAC[tr_tensor_diagonal_window; tr_tensor_diagonal_map]);;

let TR_TENSOR_DIAGONAL_WINDOW_EMBED_STUB_INJECTIVE = prove
 (`!b (Ix:I->bool) k (W:I->(A)tr_tensor_diagonal_window) x y.
     (!i. i IN Ix ==> tr_tensor_diagonal_window b (k i) (W i)) /\
     x IN tr_tensor_diagonal_window_stubs Ix k /\ y IN tr_tensor_diagonal_window_stubs Ix k /\
     tr_tensor_diagonal_window_embed_stub W x = tr_tensor_diagonal_window_embed_stub W y
     ==> x = y`,
  REWRITE_TAC[FORALL_PAIR_THM; tr_tensor_diagonal_window_stubs; TR_TENSOR_DIAGONAL_MAP_IN_SIGMA;
              tr_tensor_diagonal_window_embed_stub; tr_tensor_diagonal_map_embed_stub;
              tr_tensor_diagonal_map_embed_dart; IN_ELIM_THM; PAIR_EQ] THEN
  ASM_SMT_TAC[tr_tensor_diagonal_window]);;

(* tr_tensor_diagonal_window_embed_stub is a bijection of the stubs onto     *)
(* the darts satisfying p.                                                   *)

let TR_TENSOR_DIAGONAL_WINDOW_STUB_BIJECTIVE = prove
 (`!b (Ix:I->bool) k (W:I->(A)tr_tensor_diagonal_window) (p:(I#A)#num->bool).
     (!i. i IN Ix ==> tr_tensor_diagonal_window b (k i) (W i)) /\
     (!i d. i IN Ix /\ d IN tr_tensor_diagonal_dart (tr_tensor_diagonal_window_V (W i))
            ==> (p (tr_tensor_diagonal_map_embed_dart i d) <=>
                 ?s. s < k i /\ tr_tensor_diagonal_window_stub (W i) s = d))
     ==> BIJ (tr_tensor_diagonal_window_embed_stub W) (tr_tensor_diagonal_window_stubs Ix k)
             {d | d IN tr_tensor_diagonal_dart (tr_tensor_diagonal_window_vert Ix W) /\ p d}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[BIJ; INJ; SURJ; IN_ELIM_THM] THEN
  MATCH_MP_TAC(TAUT `a /\ b /\ c ==> (a /\ b) /\ (a /\ c)`) THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; tr_tensor_diagonal_window_stubs; TR_TENSOR_DIAGONAL_MAP_IN_SIGMA;
                IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`i:I`; `s:num`] THEN STRIP_TAC THEN
    REWRITE_TAC[tr_tensor_diagonal_window_embed_stub; tr_tensor_diagonal_map_embed_stub;
                tr_tensor_diagonal_window_vert; TR_TENSOR_DIAGONAL_MAP_EMBED_DART_IN] THEN
    ASM_SMT_TAC[tr_tensor_diagonal_window];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_WINDOW_EMBED_STUB_INJECTIVE];
    REWRITE_TAC[IMP_CONJ; tr_tensor_diagonal_window_vert] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_MAP_DART_CASES THEN
    MAP_EVERY X_GEN_TAC [`i:I`; `d:A#num`] THEN BETA_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `?s:num. s < (k:I->num) i /\
                          tr_tensor_diagonal_window_stub ((W:I->(A)tr_tensor_diagonal_window) i) s = (d:A#num)`
     (X_CHOOSE_THEN `s:num` STRIP_ASSUME_TAC) THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `(i:I,s:num)` THEN
    ASM_REWRITE_TAC[tr_tensor_diagonal_window_stubs; TR_TENSOR_DIAGONAL_MAP_IN_SIGMA; IN_ELIM_THM;
                    tr_tensor_diagonal_window_embed_stub; tr_tensor_diagonal_map_embed_stub]]);;

let TR_TENSOR_DIAGONAL_WINDOW_IN_BAL_BOUNDARY = prove
 (`!b (Ix:I->bool) k (W:I->(A)tr_tensor_diagonal_window) (s:(I#A)#num->K#K) p.
     FINITE Ix /\ (!i. i IN Ix ==> tr_tensor_diagonal_window b (k i) (W i)) /\
     (!q. p (tr_tensor_diagonal_swap q) <=> p q) /\
     (!i d. i IN Ix /\ d IN tr_tensor_diagonal_dart (tr_tensor_diagonal_window_V (W i))
            ==> (p (s (tr_tensor_diagonal_map_embed_dart i d)) <=>
                 ?t. t < k i /\ tr_tensor_diagonal_window_stub (W i) t = d)) /\
     tr_tensor_diagonal_in_bal
       (tr_tensor_diagonal_multiset_tab (tr_tensor_diagonal_dart (tr_tensor_diagonal_window_vert Ix W)) s)
     ==> tr_tensor_diagonal_in_bal
           (tr_tensor_diagonal_multiset_tab (tr_tensor_diagonal_window_stubs Ix k)
              (s o tr_tensor_diagonal_window_embed_stub W))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_multiset_tab
                    (tr_tensor_diagonal_dart (tr_tensor_diagonal_window_vert Ix (W:I->(A)tr_tensor_diagonal_window)))
                    (s:(I#A)#num->K#K)`; `p:K#K->bool`] TR_TENSOR_DIAGONAL_IN_BAL_FILTER) THEN
  ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_MULTISET_FILTER_TAB] THEN
  MATCH_MP_TAC(TAUT `(a <=> b) ==> a ==> b`) THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`b:num`; `Ix:I->bool`; `k:I->num`; `W:I->(A)tr_tensor_diagonal_window`;
                 `\d. (p:K#K->bool) ((s:(I#A)#num->K#K) d)`] TR_TENSOR_DIAGONAL_WINDOW_STUB_BIJECTIVE) THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GZIP_BIJ_EQUIV; TR_TENSOR_DIAGONAL_MULTISET_TAB_REINDEX;
    TR_TENSOR_DIAGONAL_GZIP_CARD_STUBS;
    o_DEF]);;

let TR_TENSOR_DIAGONAL_WINDOW_MATCH_GLUE_IFF = prove
 (`!b (Ix:I->bool) k (W:I->(A)tr_tensor_diagonal_window) wir (s:(I#A)#num->K#K).
     (!i. i IN Ix ==> tr_tensor_diagonal_window b (k i) (W i)) /\
     tr_tensor_diagonal_window_wiring Ix k wir
     ==> (tr_tensor_diagonal_map_match (tr_tensor_diagonal_window_vert Ix W)
            (tr_tensor_diagonal_window_glue k W wir) s <=>
          (!i. i IN Ix
               ==> tr_tensor_diagonal_window_inside (k i) (W i) (s o tr_tensor_diagonal_map_embed_dart i)) /\
          tr_tensor_diagonal_fits (tr_tensor_diagonal_window_stubs Ix k) wir
            (s o tr_tensor_diagonal_window_embed_stub W))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_map_match; tr_tensor_diagonal_window_inside; tr_tensor_diagonal_fits;
              o_THM] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_WINDOW_FLIP_OTHER; tr_tensor_diagonal_window_vert;
       TR_TENSOR_DIAGONAL_MAP_EMBED_DART_IN];
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_WINDOW_FLIP_STUB; TR_TENSOR_DIAGONAL_GZIP_EMBED_STUB_IN]];
    STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_window_vert] THEN
    MATCH_MP_TAC(ISPECL [`Ix:I->bool`; `\i. tr_tensor_diagonal_window_V ((W:I->(A)tr_tensor_diagonal_window) i)`;
                         `\i. {s:num | s < (k:I->num) i}`;
                         `\i. tr_tensor_diagonal_window_stub ((W:I->(A)tr_tensor_diagonal_window) i)`]
                        TR_TENSOR_DIAGONAL_MAP_STUB_CASES) THEN
    REWRITE_TAC[GSYM tr_tensor_diagonal_window_stubs; GSYM tr_tensor_diagonal_window_embed_stub;
                IN_ELIM_THM] THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_WINDOW_FLIP_STUB; TR_TENSOR_DIAGONAL_WINDOW_FLIP_OTHER]]);;

(* ------------------------------------------------------------------------- *)
(* The zipper: records of a family of window types.                          *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_grammar_zipper_rows = new_definition
 `tr_tensor_diagonal_grammar_zipper_rows (W:T->(A)tr_tensor_diagonal_window) t =
    tr_tensor_diagonal_multiset_tab (tr_tensor_diagonal_window_V (W t)) (\v:A. (t,v))`;;

(* The keys used by the sockets (of type ((T#A)#num)+K): darts of the        *)
(* records and a set Ks of outer keys.                                       *)

let TR_TENSOR_DIAGONAL_GZIP_ROWS_APPLY = prove
 (`!(W:T->(A)tr_tensor_diagonal_window) x t v.
     tr_tensor_diagonal_grammar_zipper_rows W x (t,v) =
     if x = t /\ v IN tr_tensor_diagonal_window_V (W t) then 1 else 0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_grammar_zipper_rows; tr_tensor_diagonal_multiset_tab; PAIR_EQ] THEN
  COND_CASES_TAC THENL
   [SUBGOAL_THEN `{i:A | i IN tr_tensor_diagonal_window_V ((W:T->(A)tr_tensor_diagonal_window) x) /\
                         x = t /\ i = v} = {v}` SUBST1_TAC THENL
     [ASM SET_TAC[]; REWRITE_TAC[CARD_SING]];
    SUBGOAL_THEN `{i:A | i IN tr_tensor_diagonal_window_V ((W:T->(A)tr_tensor_diagonal_window) x) /\
                         x = t /\ i = v} = {}` SUBST1_TAC THENL
     [ASM SET_TAC[]; REWRITE_TAC[CARD_CLAUSES]]]);;

let TR_TENSOR_DIAGONAL_GZIP_MBIND_ROWS = prove
 (`!(W:T->(A)tr_tensor_diagonal_window) m t v.
     tr_tensor_diagonal_mbind m (tr_tensor_diagonal_grammar_zipper_rows W) (t,v) =
     if v IN tr_tensor_diagonal_window_V (W t) then m t else 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_mbind; TR_TENSOR_DIAGONAL_GZIP_ROWS_APPLY] THEN
  TRANS_TAC EQ_TRANS
   `nsum (tr_tensor_diagonal_msupp (m:T->num))
      (\x. if x = t then (if v IN tr_tensor_diagonal_window_V ((W:T->(A)tr_tensor_diagonal_window) t)
                          then m t else 0) else 0)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[NSUM_EQ];
    REWRITE_TAC[NSUM_DELTA; tr_tensor_diagonal_msupp; IN_ELIM_THM] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]]);;

let tr_tensor_diagonal_grammar_zipper_key = new_definition
 `tr_tensor_diagonal_grammar_zipper_key (Tx:T->bool) (W:T->(A)tr_tensor_diagonal_window) (Ks:K->bool) =
    IMAGE INL (tr_tensor_diagonal_dart (tr_tensor_diagonal_window_vert Tx W)) UNION IMAGE INR Ks`;;

let TR_TENSOR_DIAGONAL_GZIP_IN_KEY = prove
 (`!(Tx:T->bool) (W:T->(A)tr_tensor_diagonal_window) (Ks:K->bool) d c.
     (INL d IN tr_tensor_diagonal_grammar_zipper_key Tx W Ks <=>
      d IN tr_tensor_diagonal_dart (tr_tensor_diagonal_window_vert Tx W)) /\
     (INR c IN tr_tensor_diagonal_grammar_zipper_key Tx W Ks <=> c IN Ks)`,
  ASM_SMT_TAC[tr_tensor_diagonal_grammar_zipper_key; IN_IMAGE]);;

let tr_tensor_diagonal_grammar_zipper_external = new_definition
 `tr_tensor_diagonal_grammar_zipper_external (s:K#K) =
    (INR (FST s):L+K, INR (SND s):L+K)`;;

let TR_TENSOR_DIAGONAL_GRAMMAR_ZIPPER_EXTERNAL_INJECTIVE = prove
 (`!s s':K#K.
     (tr_tensor_diagonal_grammar_zipper_external s:(L+K)#(L+K)) =
     tr_tensor_diagonal_grammar_zipper_external s'
     ==> s = s'`,
  REWRITE_TAC[FORALL_PAIR_THM; tr_tensor_diagonal_grammar_zipper_external; PAIR_EQ; sum_INJECTIVE]);;

let tr_tensor_diagonal_grammar_zipper_socket = new_definition
 `tr_tensor_diagonal_grammar_zipper_socket (k:T->num) (W:T->(A)tr_tensor_diagonal_window)
                     (edge:T->num->K#K) t (d:A#num) =
    if ?i. i < k t /\ tr_tensor_diagonal_window_stub (W t) i = d
    then tr_tensor_diagonal_grammar_zipper_external
           (edge t (@i. i < k t /\ tr_tensor_diagonal_window_stub (W t) i = d))
    else (INL (tr_tensor_diagonal_map_embed_dart t d),
          INL (tr_tensor_diagonal_map_embed_dart t (tr_tensor_diagonal_window_G (W t) d)))`;;

let tr_tensor_diagonal_grammar_zipper_sock = new_definition
 `tr_tensor_diagonal_grammar_zipper_sock (k:T->num) (W:T->(A)tr_tensor_diagonal_window)
                     (edge:T->num->K#K) (r:T#A) p =
    tr_tensor_diagonal_grammar_zipper_socket k W edge (FST r) (SND r,p)`;;

let TR_TENSOR_DIAGONAL_GRAMMAR_ZIPPER_SOCKET_STUB = prove
 (`!b (k:T->num) (W:T->(A)tr_tensor_diagonal_window) (edge:T->num->K#K) t i.
     tr_tensor_diagonal_window b (k t) (W t) /\ i < k t
     ==> tr_tensor_diagonal_grammar_zipper_socket k W edge t (tr_tensor_diagonal_window_stub (W t) i) =
         tr_tensor_diagonal_grammar_zipper_external (edge t i)`,
  ASM_SMT_TAC[tr_tensor_diagonal_grammar_zipper_socket; tr_tensor_diagonal_window]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_ZIPPER_INSIDE = prove
 (`!b (k:T->num) (W:T->(A)tr_tensor_diagonal_window) (edge:T->num->K#K) t.
     tr_tensor_diagonal_window b (k t) (W t)
     ==> tr_tensor_diagonal_window_inside (k t) (W t) (tr_tensor_diagonal_grammar_zipper_socket k W edge t)`,
  ASM_SMT_TAC[tr_tensor_diagonal_window_inside; TR_TENSOR_DIAGONAL_MAP_FLIP_FLIP;
    tr_tensor_diagonal_window;
    tr_tensor_diagonal_grammar_zipper_socket; tr_tensor_diagonal_swap]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_ZIPPER_SOCKET_UNIQUE = prove
 (`!(k:T->num) (W:T->(A)tr_tensor_diagonal_window) (edge:T->num->K#K) t d r p.
     ~(?i. i < k t /\ tr_tensor_diagonal_window_stub (W t) i = d) /\
     tr_tensor_diagonal_grammar_zipper_sock k W edge r p =
     tr_tensor_diagonal_grammar_zipper_socket k W edge t d
     ==> r = (t,FST d) /\ p = SND d`,
  ASM_SMT_TAC[tr_tensor_diagonal_grammar_zipper_sock;
    tr_tensor_diagonal_grammar_zipper_socket; tr_tensor_diagonal_grammar_zipper_external;
    tr_tensor_diagonal_map_embed_dart]);;

let TR_TENSOR_DIAGONAL_GZIP_SOCKET_INJ = prove
 (`!b (k:T->num) (W:T->(A)tr_tensor_diagonal_window) (edge:T->num->K#K) t t' d d'.
     tr_tensor_diagonal_window b (k t) (W t) /\ tr_tensor_diagonal_window b (k t') (W t') /\
     (!s s'. s < k t /\ s' < k t' /\ edge t s = edge t' s' ==> t = t' /\ s = s') /\
     tr_tensor_diagonal_grammar_zipper_socket k W edge t d =
     tr_tensor_diagonal_grammar_zipper_socket k W edge t' d'
     ==> t = t' /\ d = d'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `?i. i < (k:T->num) t /\
                     tr_tensor_diagonal_window_stub ((W:T->(A)tr_tensor_diagonal_window) t) i = d` THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`k:T->num`; `W:T->(A)tr_tensor_diagonal_window`; `edge:T->num->K#K`; `t:T`; `d:A#num`;
                   `(t':T,FST(d':A#num))`; `SND(d':A#num)`] TR_TENSOR_DIAGONAL_GRAMMAR_ZIPPER_SOCKET_UNIQUE) THEN
    ASM_REWRITE_TAC[tr_tensor_diagonal_grammar_zipper_sock; PAIR_EQ] THEN
    MESON_TAC[PAIR]] THEN
  ASM_CASES_TAC `?i. i < (k:T->num) t' /\
                     tr_tensor_diagonal_window_stub ((W:T->(A)tr_tensor_diagonal_window) t') i = d'` THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`k:T->num`; `W:T->(A)tr_tensor_diagonal_window`; `edge:T->num->K#K`; `t':T`; `d':A#num`;
                   `(t:T,FST(d:A#num))`; `SND(d:A#num)`] TR_TENSOR_DIAGONAL_GRAMMAR_ZIPPER_SOCKET_UNIQUE) THEN
    ASM_REWRITE_TAC[tr_tensor_diagonal_grammar_zipper_sock; PAIR_EQ] THEN
    MESON_TAC[PAIR]] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_ZIPPER_SOCKET_STUB;
    TR_TENSOR_DIAGONAL_GRAMMAR_ZIPPER_EXTERNAL_INJECTIVE]);;

(* The sockets of the records are keys of the zipper (for knits built from   *)
(* these sockets).                                                           *)

let TR_TENSOR_DIAGONAL_GRAMMAR_ZIPPER_SOCK_KEY = prove
 (`!b (Tx:T->bool) (k:T->num) (W:T->(A)tr_tensor_diagonal_window) (edge:T->num->K#K) Ks r p.
     (!t. t IN Tx ==> tr_tensor_diagonal_window b (k t) (W t)) /\
     (!t i. t IN Tx /\ i < k t ==> FST (edge t i) IN Ks /\ SND (edge t i) IN Ks) /\
     r IN tr_tensor_diagonal_window_vert Tx W /\ p < 4
     ==> FST (tr_tensor_diagonal_grammar_zipper_sock k W edge r p) IN
           tr_tensor_diagonal_grammar_zipper_key Tx W Ks /\
         SND (tr_tensor_diagonal_grammar_zipper_sock k W edge r p) IN
           tr_tensor_diagonal_grammar_zipper_key Tx W Ks`,
  REWRITE_TAC[FORALL_PAIR_THM; tr_tensor_diagonal_window_vert; TR_TENSOR_DIAGONAL_MAP_IN_SIGMA] THEN
  ASM_SMT_TAC[tr_tensor_diagonal_window; tr_tensor_diagonal_grammar_zipper_sock;
    tr_tensor_diagonal_grammar_zipper_socket; FST;
    SND; tr_tensor_diagonal_grammar_zipper_external; TR_TENSOR_DIAGONAL_GZIP_IN_KEY;
      tr_tensor_diagonal_window_vert;
    TR_TENSOR_DIAGONAL_MAP_EMBED_DART_IN; TR_TENSOR_DIAGONAL_MAP_IN_DART; tr_tensor_diagonal_map]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_ZIPPER_COUNT_EQ = prove
 (`!b (Tx:T->bool) (k:T->num) (W:T->(A)tr_tensor_diagonal_window) (edge:T->num->K#K) m t v v'.
     (!u. u IN Tx ==> tr_tensor_diagonal_window b (k u) (W u)) /\
     tr_tensor_diagonal_multiset (tr_tensor_diagonal_window_vert Tx W) m /\
     tr_tensor_diagonal_bal (tr_tensor_diagonal_grammar_zipper_sock k W edge) m /\
     t IN Tx /\ v IN tr_tensor_diagonal_window_V (W t) /\ v' IN tr_tensor_diagonal_window_V (W t)
     ==> m (t,v) = m (t,v')`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `tr_tensor_diagonal_map (tr_tensor_diagonal_window_V ((W:T->(A)tr_tensor_diagonal_window) t))
      (tr_tensor_diagonal_window_G (W t)) /\
    tr_tensor_diagonal_map_preconn (tr_tensor_diagonal_window_V (W t)) (tr_tensor_diagonal_window_G (W t)) /\
    (!s. s < (k:T->num) t
         ==> tr_tensor_diagonal_window_G (W t) (tr_tensor_diagonal_window_stub (W t) s) =
             tr_tensor_diagonal_window_stub (W t) s)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_window]; ALL_TAC] THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_window_V ((W:T->(A)tr_tensor_diagonal_window) t)`;
                 `tr_tensor_diagonal_window_G ((W:T->(A)tr_tensor_diagonal_window) t)`;
                 `\u:A. (m:T#A->num) (t,u)`; `v:A`; `v':A`] TR_TENSOR_DIAGONAL_MAP_REACH_CONST) THEN
  BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_map_preconn]; ALL_TAC] THEN
  X_GEN_TAC `d:A#num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `?i. i < (k:T->num) t /\
                     tr_tensor_diagonal_window_stub ((W:T->(A)tr_tensor_diagonal_window) t) i = d` THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`b:num`; `(k:T->num) t`; `(W:T->(A)tr_tensor_diagonal_window) t`; `d:A#num`]
    TR_TENSOR_DIAGONAL_WINDOW_FLIP_OUT) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`tr_tensor_diagonal_grammar_zipper_sock (k:T->num) (W:T->(A)tr_tensor_diagonal_window)
                          (edge:T->num->K#K)`; `m:T#A->num`; `(t:T,FST(d:A#num))`;
                        `(t:T,FST(tr_tensor_diagonal_window_G ((W:T->(A)tr_tensor_diagonal_window) t) d))`;
                        `SND (d:A#num)`;
                        `SND (tr_tensor_diagonal_window_G ((W:T->(A)tr_tensor_diagonal_window) t) d)`]
                       TR_TENSOR_DIAGONAL_BAL_COUNT_EQ) THEN
  ASM_SMT_TAC[tr_tensor_diagonal_grammar_zipper_sock; TR_TENSOR_DIAGONAL_GZIP_MULTISET_UNIV;
    TR_TENSOR_DIAGONAL_MAP_IN_DART; TR_TENSOR_DIAGONAL_GRAMMAR_ZIPPER_SOCKET_UNIQUE;
    TR_TENSOR_DIAGONAL_GRAMMAR_ZIPPER_INSIDE; tr_tensor_diagonal_window_inside]);;

(* Leader of a window and regrouping of whole windows.                       *)

let tr_tensor_diagonal_grammar_zipper_leader = new_definition
 `tr_tensor_diagonal_grammar_zipper_leader (W:T->(A)tr_tensor_diagonal_window) t =
    (t, @v:A. v IN tr_tensor_diagonal_window_V (W t))`;;

let TR_TENSOR_DIAGONAL_GZIP_FST_LEADER = prove
 (`!(W:T->(A)tr_tensor_diagonal_window) t. FST (tr_tensor_diagonal_grammar_zipper_leader W t) = t`,
  REWRITE_TAC[tr_tensor_diagonal_grammar_zipper_leader]);;

let tr_tensor_diagonal_grammar_zipper_pack = new_definition
 `tr_tensor_diagonal_grammar_zipper_pack (W:T->(A)tr_tensor_diagonal_window) (m:T#A->num) =
    tr_tensor_diagonal_mmap FST
      (tr_tensor_diagonal_mfilter (\r. tr_tensor_diagonal_grammar_zipper_leader W (FST r) = r) m)`;;

let TR_TENSOR_DIAGONAL_GRAMMAR_ZIPPER_COUNT_PACK = prove
 (`!(W:T->(A)tr_tensor_diagonal_window) m t.
     tr_tensor_diagonal_grammar_zipper_pack W m t = m (tr_tensor_diagonal_grammar_zipper_leader W t)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_grammar_zipper_pack; tr_tensor_diagonal_mmap; tr_tensor_diagonal_mfilter] THEN
  SUBGOAL_THEN
   `{x | ~((if tr_tensor_diagonal_grammar_zipper_leader (W:T->(A)tr_tensor_diagonal_window) (FST x) = x
            then (m:T#A->num) x else 0) = 0) /\ FST x = t} =
    {x | x = tr_tensor_diagonal_grammar_zipper_leader W t /\ ~(m x = 0)}`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GZIP_FST_LEADER]; ALL_TAC] THEN
  ASM_CASES_TAC `(m:T#A->num) (tr_tensor_diagonal_grammar_zipper_leader W t) = 0` THENL
   [ASM_SMT_TAC[NSUM_EQ_0];
    SUBGOAL_THEN `{x | x = tr_tensor_diagonal_grammar_zipper_leader (W:T->(A)tr_tensor_diagonal_window) t /\
                       ~((m:T#A->num) x = 0)} = {tr_tensor_diagonal_grammar_zipper_leader W t}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN ASM_MESON_TAC[];
      REWRITE_TAC[NSUM_SING; TR_TENSOR_DIAGONAL_GZIP_FST_LEADER]]]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_ZIPPER_PACK_FLAT = prove
 (`!(Tx:T->bool) (W:T->(A)tr_tensor_diagonal_window) m.
     tr_tensor_diagonal_multiset Tx m /\
     (!t. t IN Tx ==> ~(tr_tensor_diagonal_window_V (W t) = {}))
     ==> tr_tensor_diagonal_grammar_zipper_pack W
           (tr_tensor_diagonal_mbind m (tr_tensor_diagonal_grammar_zipper_rows W)) = m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `t:T` THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_ZIPPER_COUNT_PACK; tr_tensor_diagonal_grammar_zipper_leader;
              TR_TENSOR_DIAGONAL_GZIP_MBIND_ROWS] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  ASM_CASES_TAC `(t:T) IN Tx` THENL
   [ASM_SMT_TAC[];
    UNDISCH_TAC `tr_tensor_diagonal_multiset (Tx:T->bool) m` THEN
    REWRITE_TAC[tr_tensor_diagonal_multiset; tr_tensor_diagonal_msupp; SUBSET; IN_ELIM_THM] THEN
    ASM_MESON_TAC[]]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_ZIPPER_FLAT_PACK = prove
 (`!b (Tx:T->bool) (k:T->num) (W:T->(A)tr_tensor_diagonal_window) (edge:T->num->K#K) m.
     (!t. t IN Tx ==> tr_tensor_diagonal_window b (k t) (W t)) /\
     tr_tensor_diagonal_multiset (tr_tensor_diagonal_window_vert Tx W) m /\
     tr_tensor_diagonal_bal (tr_tensor_diagonal_grammar_zipper_sock k W edge) m
     ==> tr_tensor_diagonal_mbind (tr_tensor_diagonal_grammar_zipper_pack W m)
           (tr_tensor_diagonal_grammar_zipper_rows W) = m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`t:T`; `v:A`] THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_GZIP_MBIND_ROWS; TR_TENSOR_DIAGONAL_GRAMMAR_ZIPPER_COUNT_PACK] THEN
  SUBGOAL_THEN `!r. ~(r IN tr_tensor_diagonal_window_vert Tx (W:T->(A)tr_tensor_diagonal_window))
                    ==> (m:T#A->num) r = 0` ASSUME_TAC THENL
   [UNDISCH_TAC `tr_tensor_diagonal_multiset (tr_tensor_diagonal_window_vert Tx (W:T->(A)tr_tensor_diagonal_window)) m` THEN
    REWRITE_TAC[tr_tensor_diagonal_multiset; tr_tensor_diagonal_msupp; SUBSET; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[tr_tensor_diagonal_window_vert; TR_TENSOR_DIAGONAL_MAP_IN_SIGMA;
    tr_tensor_diagonal_grammar_zipper_leader; TR_TENSOR_DIAGONAL_GRAMMAR_ZIPPER_COUNT_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Presenting a family of window types.                                      *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_grammar_zipper_windows = new_definition
 `tr_tensor_diagonal_grammar_zipper_windows (W:T->(A)tr_tensor_diagonal_window) (f:I->T) i =
    W (f i)`;;

let tr_tensor_diagonal_grammar_zipper_present = new_definition
 `tr_tensor_diagonal_grammar_zipper_present (f:I->T) (v:I#A) = (f (FST v),SND v)`;;

let tr_tensor_diagonal_grammar_zipper_stubs = new_definition
 `tr_tensor_diagonal_grammar_zipper_stubs (edge:T->num->K#K) (f:I->T) (s:I#num) =
    edge (f (FST s)) (SND s)`;;

let TR_TENSOR_DIAGONAL_GRAMMAR_ZIPPER_TAB_PRESENT = prove
 (`!(Ix:I->bool) (W:T->(A)tr_tensor_diagonal_window) (f:I->T).
     FINITE Ix /\ (!i. i IN Ix ==> FINITE (tr_tensor_diagonal_window_V (W (f i))))
     ==> tr_tensor_diagonal_multiset_tab
           (tr_tensor_diagonal_window_vert Ix (tr_tensor_diagonal_grammar_zipper_windows W f))
           (tr_tensor_diagonal_grammar_zipper_present f) =
         tr_tensor_diagonal_mbind (tr_tensor_diagonal_multiset_tab Ix f) (tr_tensor_diagonal_grammar_zipper_rows W)`,
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MULTISET_BIND_TAB; tr_tensor_diagonal_window_vert;
    tr_tensor_diagonal_grammar_zipper_windows; TR_TENSOR_DIAGONAL_MULTISET_TAB_SIGMA;
    tr_tensor_diagonal_grammar_zipper_present; tr_tensor_diagonal_grammar_zipper_rows]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_ZIPPER_SOCK_STUB = prove
 (`!b (Ix:I->bool) (k:T->num) (W:T->(A)tr_tensor_diagonal_window) (edge:T->num->K#K) (f:I->T) s.
     (!i. i IN Ix ==> tr_tensor_diagonal_window b (k (f i)) (W (f i))) /\
     s IN tr_tensor_diagonal_window_stubs Ix (\i. k (f i))
     ==> tr_tensor_diagonal_on_ports (tr_tensor_diagonal_grammar_zipper_sock k W edge)
           (tr_tensor_diagonal_grammar_zipper_present f)
           (tr_tensor_diagonal_window_embed_stub (tr_tensor_diagonal_grammar_zipper_windows W f) s) =
         tr_tensor_diagonal_grammar_zipper_external (tr_tensor_diagonal_grammar_zipper_stubs edge f s)`,
  REWRITE_TAC[FORALL_PAIR_THM; tr_tensor_diagonal_window_stubs; TR_TENSOR_DIAGONAL_MAP_IN_SIGMA;
              IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`b:num`; `Ix:I->bool`; `k:T->num`; `W:T->(A)tr_tensor_diagonal_window`;
                       `edge:T->num->K#K`; `f:I->T`; `i:I`; `j:num`] THEN STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_on_ports; tr_tensor_diagonal_window_embed_stub;
              tr_tensor_diagonal_map_embed_stub; tr_tensor_diagonal_map_embed_dart;
              tr_tensor_diagonal_grammar_zipper_present; tr_tensor_diagonal_grammar_zipper_windows;
              tr_tensor_diagonal_grammar_zipper_sock; tr_tensor_diagonal_grammar_zipper_stubs] THEN
  ASM_MESON_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_ZIPPER_SOCKET_STUB]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_ZIPPER_MATCHES_GLUE = prove
 (`!b (Ix:I->bool) (k:T->num) (W:T->(A)tr_tensor_diagonal_window) (edge:T->num->K#K) (f:I->T) wir.
     (!i. i IN Ix ==> tr_tensor_diagonal_window b (k (f i)) (W (f i))) /\
     tr_tensor_diagonal_window_wiring Ix (\i. k (f i)) wir /\
     tr_tensor_diagonal_fits (tr_tensor_diagonal_window_stubs Ix (\i. k (f i))) wir
       (tr_tensor_diagonal_grammar_zipper_stubs edge f)
     ==> tr_tensor_diagonal_map_match
           (tr_tensor_diagonal_window_vert Ix (tr_tensor_diagonal_grammar_zipper_windows W f))
           (tr_tensor_diagonal_window_glue (\i. k (f i)) (tr_tensor_diagonal_grammar_zipper_windows W f) wir)
           (tr_tensor_diagonal_on_ports (tr_tensor_diagonal_grammar_zipper_sock k W edge)
              (tr_tensor_diagonal_grammar_zipper_present f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`b:num`; `Ix:I->bool`; `\i. (k:T->num) ((f:I->T) i)`;
                 `tr_tensor_diagonal_grammar_zipper_windows (W:T->(A)tr_tensor_diagonal_window) (f:I->T)`;
                 `wir:I#num->I#num`;
                 `tr_tensor_diagonal_on_ports (tr_tensor_diagonal_grammar_zipper_sock (k:T->num)
                    (W:T->(A)tr_tensor_diagonal_window) (edge:T->num->K#K))
                    (tr_tensor_diagonal_grammar_zipper_present (f:I->T))`]
    TR_TENSOR_DIAGONAL_WINDOW_MATCH_GLUE_IFF) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[tr_tensor_diagonal_grammar_zipper_windows]; DISCH_THEN SUBST1_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `tr_tensor_diagonal_on_ports (tr_tensor_diagonal_grammar_zipper_sock (k:T->num)
        (W:T->(A)tr_tensor_diagonal_window) (edge:T->num->K#K))
        (tr_tensor_diagonal_grammar_zipper_present (f:I->T)) o tr_tensor_diagonal_map_embed_dart (i:I) =
      tr_tensor_diagonal_grammar_zipper_socket k W edge (f i)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; tr_tensor_diagonal_on_ports;
                  tr_tensor_diagonal_map_embed_dart; tr_tensor_diagonal_grammar_zipper_present;
                  tr_tensor_diagonal_grammar_zipper_sock];
      ALL_TAC] THEN
    ASM_MESON_TAC[tr_tensor_diagonal_grammar_zipper_windows;
      TR_TENSOR_DIAGONAL_GRAMMAR_ZIPPER_INSIDE];
    REWRITE_TAC[tr_tensor_diagonal_fits; o_THM] THEN ASM_SMT_TAC[tr_tensor_diagonal_window_wiring;
      TR_TENSOR_DIAGONAL_GRAMMAR_ZIPPER_SOCK_STUB; tr_tensor_diagonal_fits;
      tr_tensor_diagonal_grammar_zipper_external; tr_tensor_diagonal_swap]]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_ZIPPER_BALANCED = prove
 (`!b (Ix:I->bool) (k:T->num) (W:T->(A)tr_tensor_diagonal_window) (edge:T->num->K#K) (f:I->T).
     FINITE Ix /\ (!i. i IN Ix ==> tr_tensor_diagonal_window b (k (f i)) (W (f i)))
     ==> (tr_tensor_diagonal_bal (tr_tensor_diagonal_grammar_zipper_sock k W edge)
            (tr_tensor_diagonal_mbind (tr_tensor_diagonal_multiset_tab Ix f) (tr_tensor_diagonal_grammar_zipper_rows W)) <=>
          tr_tensor_diagonal_in_bal
            (tr_tensor_diagonal_multiset_tab (tr_tensor_diagonal_window_stubs Ix (\i. k (f i)))
               (tr_tensor_diagonal_grammar_zipper_stubs edge f)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i. i IN Ix ==> FINITE (tr_tensor_diagonal_window_V ((W:T->(A)tr_tensor_diagonal_window) ((f:I->T) i)))`
  ASSUME_TAC THENL [ASM_SMT_TAC[tr_tensor_diagonal_window]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (tr_tensor_diagonal_window_vert Ix
                  (tr_tensor_diagonal_grammar_zipper_windows (W:T->(A)tr_tensor_diagonal_window) (f:I->T)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_window_vert; TR_TENSOR_DIAGONAL_GPROJ_FINITE_SIGMA;
     tr_tensor_diagonal_grammar_zipper_windows];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (tr_tensor_diagonal_window_stubs Ix (\i. (k:T->num) ((f:I->T) i)))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GZIP_CARD_STUBS]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM TR_TENSOR_DIAGONAL_GRAMMAR_ZIPPER_TAB_PRESENT; tr_tensor_diagonal_bal;
    TR_TENSOR_DIAGONAL_SOCKETS_TAB] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN
     `tr_tensor_diagonal_multiset_tab (tr_tensor_diagonal_window_stubs Ix (\i. (k:T->num) ((f:I->T) i)))
        (tr_tensor_diagonal_on_ports
           (tr_tensor_diagonal_grammar_zipper_sock k (W:T->(A)tr_tensor_diagonal_window) (edge:T->num->K#K))
           (tr_tensor_diagonal_grammar_zipper_present f) o
         tr_tensor_diagonal_window_embed_stub (tr_tensor_diagonal_grammar_zipper_windows W f)) =
      tr_tensor_diagonal_mmap tr_tensor_diagonal_grammar_zipper_external
        (tr_tensor_diagonal_multiset_tab (tr_tensor_diagonal_window_stubs Ix (\i. k (f i)))
           (tr_tensor_diagonal_grammar_zipper_stubs edge f))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MULTISET_MAP_TAB] THEN
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_GSOCK_TAB_CONG THEN ASM_SMT_TAC[o_THM;
        TR_TENSOR_DIAGONAL_GRAMMAR_ZIPPER_SOCK_STUB];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`tr_tensor_diagonal_multiset_tab (tr_tensor_diagonal_window_stubs Ix (\i. (k:T->num) ((f:I->T) i)))
                      (tr_tensor_diagonal_grammar_zipper_stubs (edge:T->num->K#K) f)`;
                   `tr_tensor_diagonal_grammar_zipper_external:K#K->(((T#A)#num)+K)#(((T#A)#num)+K)`]
      TR_TENSOR_DIAGONAL_IN_BAL_MAP_IFF) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MULTISET_TAB_MULTISET;
       tr_tensor_diagonal_grammar_zipper_external; tr_tensor_diagonal_swap];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_WINDOW_IN_BAL_BOUNDARY THEN
    MAP_EVERY EXISTS_TAC
     [`b:num`; `\q:(((T#A)#num)+K)#(((T#A)#num)+K). ?a c. q = (INR a,INR c)`] THEN
    ASM_REWRITE_TAC[tr_tensor_diagonal_grammar_zipper_windows] THEN CONJ_TAC THENL
     [REWRITE_TAC[FORALL_PAIR_THM; tr_tensor_diagonal_swap; PAIR_EQ] THEN MESON_TAC[]; ALL_TAC] THEN
    ASM_SMT_TAC[tr_tensor_diagonal_on_ports; tr_tensor_diagonal_map_embed_dart;
      tr_tensor_diagonal_grammar_zipper_present; tr_tensor_diagonal_grammar_zipper_sock;
      tr_tensor_diagonal_grammar_zipper_socket; tr_tensor_diagonal_grammar_zipper_external];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_IN_BAL_TAB; TR_TENSOR_DIAGONAL_GSOCK_FINITE_DART;
      TR_TENSOR_DIAGONAL_WINDOW_GLUE_MAP; tr_tensor_diagonal_window_wiring;
      tr_tensor_diagonal_grammar_zipper_windows; tr_tensor_diagonal_map;
      TR_TENSOR_DIAGONAL_GRAMMAR_ZIPPER_MATCHES_GLUE; tr_tensor_diagonal_fits;
      tr_tensor_diagonal_map_match]]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_ZIPPER_INJECTIVE_SOCK = prove
 (`!b (Ix:I->bool) (k:T->num) (W:T->(A)tr_tensor_diagonal_window) (edge:T->num->K#K) (f:I->T).
     (!i. i IN Ix ==> tr_tensor_diagonal_window b (k (f i)) (W (f i))) /\
     (!i j. i IN Ix /\ j IN Ix /\ f i = f j ==> i = j) /\
     (!x y. x IN tr_tensor_diagonal_window_stubs Ix (\i. k (f i)) /\
            y IN tr_tensor_diagonal_window_stubs Ix (\i. k (f i)) /\
            tr_tensor_diagonal_grammar_zipper_stubs edge f x = tr_tensor_diagonal_grammar_zipper_stubs edge f y
            ==> x = y)
     ==> !d e. d IN tr_tensor_diagonal_dart
                      (tr_tensor_diagonal_window_vert Ix (tr_tensor_diagonal_grammar_zipper_windows W f)) /\
               e IN tr_tensor_diagonal_dart
                      (tr_tensor_diagonal_window_vert Ix (tr_tensor_diagonal_grammar_zipper_windows W f)) /\
               tr_tensor_diagonal_on_ports (tr_tensor_diagonal_grammar_zipper_sock k W edge)
                 (tr_tensor_diagonal_grammar_zipper_present f) d =
               tr_tensor_diagonal_on_ports (tr_tensor_diagonal_grammar_zipper_sock k W edge)
                 (tr_tensor_diagonal_grammar_zipper_present f) e
               ==> d = e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[FORALL_PAIR_THM; tr_tensor_diagonal_window_vert; TR_TENSOR_DIAGONAL_MAP_IN_DART;
              TR_TENSOR_DIAGONAL_MAP_IN_SIGMA; tr_tensor_diagonal_grammar_zipper_windows;
              tr_tensor_diagonal_on_ports; tr_tensor_diagonal_grammar_zipper_present;
              tr_tensor_diagonal_grammar_zipper_sock; PAIR_EQ] THEN
  MAP_EVERY X_GEN_TAC [`i:I`; `u:A`; `p:num`; `j:I`; `w:A`; `q:num`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`b:num`; `k:T->num`; `W:T->(A)tr_tensor_diagonal_window`; `edge:T->num->K#K`;
                 `(f:I->T) i`; `(f:I->T) j`; `(u:A,p:num)`; `(w:A,q:num)`]
    TR_TENSOR_DIAGONAL_GZIP_SOCKET_INJ) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[];
      ASM_SMT_TAC[];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`(i:I,s:num)`; `(j:I,s':num)`]) THEN
      ASM_SMT_TAC[tr_tensor_diagonal_window_stubs; TR_TENSOR_DIAGONAL_MAP_IN_SIGMA;
        tr_tensor_diagonal_grammar_zipper_stubs];
      ASM_REWRITE_TAC[]];
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Factorization of numerical values over glued windows.                     *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_window_boundary = new_definition
 `tr_tensor_diagonal_window_boundary (Ix:I->bool) (k:I->num) (wir:I#num->I#num) l =
    {y:I#num->num#num |
       EXTENSIONAL (tr_tensor_diagonal_window_stubs Ix k) y /\
       tr_tensor_diagonal_fits (tr_tensor_diagonal_window_stubs Ix k) wir y /\
       !s. s IN tr_tensor_diagonal_window_stubs Ix k
           ==> FST (y s) < 2 EXP l /\ SND (y s) < 2 EXP l}`;;

let tr_tensor_diagonal_window_boundary_get = new_definition
 `tr_tensor_diagonal_window_boundary_get (y:I#num->num#num) (i:I) = \s:num. y (i,s)`;;

let TR_TENSOR_DIAGONAL_WINDOW_BOUNDARY_CARD = prove
 (`!(Ix:I->bool) k wir l.
     FINITE Ix
     ==> FINITE (tr_tensor_diagonal_window_boundary Ix k wir l) /\
         CARD (tr_tensor_diagonal_window_boundary Ix k wir l) <= 2 EXP (2 * l * nsum Ix k)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC FINITE_CARD_LE_SUBSET THEN
  EXISTS_TAC `cartesian_product (tr_tensor_diagonal_window_stubs (Ix:I->bool) k)
                (\s:I#num. {a:num | a < 2 EXP l} CROSS {b:num | b < 2 EXP l})` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; tr_tensor_diagonal_window_boundary; IN_ELIM_THM; cartesian_product] THEN
    ASM_SMT_TAC[IN_CROSS];
    MATCH_MP_TAC FINITE_CARTESIAN_PRODUCT_FINITE THEN
    ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LT; TR_TENSOR_DIAGONAL_GZIP_CARD_STUBS];
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MAP_CARD_CP; FINITE_CROSS; FINITE_NUMSEG_LT; NPRODUCT_CONST;
      CARD_CROSS; CARD_NUMSEG_LT; TR_TENSOR_DIAGONAL_GZIP_CARD_STUBS; GSYM EXP_ADD; EXP_EXP] THEN
    MATCH_MP_TAC EQ_IMP_LE THEN AP_TERM_TAC THEN ARITH_TAC]);;

(* Open partition function of one window.                                    *)

let tr_tensor_diagonal_window_part = new_definition
 `tr_tensor_diagonal_window_part n (W:(A)tr_tensor_diagonal_window)
                (r:A->(S)tr_tensor_diagonal_local_rule) (x:num->num#num) =
    tr_tensor_diagonal_map_partition (tr_tensor_diagonal_window_V W) (tr_tensor_diagonal_window_G W) r
      {s:num | s < n} (tr_tensor_diagonal_window_stub W) x`;;

let TR_TENSOR_DIAGONAL_GZIP_IPRODUCT_COND = prove
 (`!(s:A->bool) P f.
     FINITE s
     ==> iproduct s (\i. if P i then f i else &0) =
         if (!i. i IN s ==> P i) then iproduct s f else &0`,
  ASM_SMT_TAC[IPRODUCT_EQ; IPRODUCT_EQ_0]);;

let TR_TENSOR_DIAGONAL_GZIP_IPRODUCT_SIGMA = prove
 (`!(Ix:I->bool) (Vs:I->A->bool) f.
     FINITE Ix /\ (!i. i IN Ix ==> FINITE (Vs i))
     ==> iproduct (tr_tensor_diagonal_sigma Ix Vs) f = iproduct Ix (\i. iproduct (Vs i) (\a. f (i,a)))`,
  SIMP_TAC[iproduct; MATCH_MP TR_TENSOR_DIAGONAL_GSOCK_ITERATE_SIGMA MONOIDAL_INT_MUL]);;

let TR_TENSOR_DIAGONAL_GZIP_ISUM_CP_SIGMA = prove
 (`!(Ix:I->bool) (W:I->(A)tr_tensor_diagonal_window) (r:I#A->(S)tr_tensor_diagonal_local_rule) H.
     isum (cartesian_product Ix
             (\i. cartesian_product (tr_tensor_diagonal_window_V (W i))
                    (\a. tr_tensor_diagonal_local_rule_state (r (i,a))))) H =
     isum (tr_tensor_diagonal_local_rule_states (tr_tensor_diagonal_window_vert Ix W) r)
       (\s. H (\i. if i IN Ix then (\a. if a IN tr_tensor_diagonal_window_V (W i) then s (i,a) else ARB)
                   else ARB))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC ISUM_EQ_GENERAL_INVERSES THEN
  EXISTS_TAC `\c:I->A->S. \v:I#A. if v IN tr_tensor_diagonal_window_vert Ix (W:I->(A)tr_tensor_diagonal_window)
                                  then c (FST v) (SND v) else ARB` THEN
  EXISTS_TAC `\s:I#A->S. \i:I. if i IN Ix
                              then (\a:A. if a IN tr_tensor_diagonal_window_V ((W:I->(A)tr_tensor_diagonal_window) i)
                                          then s (i,a) else ARB)
                              else ARB` THEN
  REWRITE_TAC[tr_tensor_diagonal_local_rule_states; IN_CARTESIAN_PRODUCT;
              TR_TENSOR_DIAGONAL_GSOCK_EXTENSIONAL;
              tr_tensor_diagonal_window_vert; TR_TENSOR_DIAGONAL_MAP_IN_SIGMA] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `s:I#A->S` THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [SIMP_TAC[];
      ASM_SMT_TAC[];
      REWRITE_TAC[FUN_EQ_THM] THEN ASM_SMT_TAC[]];
    ASM_SMT_TAC[FUN_EQ_THM]]);;

let TR_TENSOR_DIAGONAL_GZIP_MSG_EMBED = prove
 (`!(r:I#A->(S)tr_tensor_diagonal_local_rule) (s:I#A->S) (V:A->bool) i d.
     d IN tr_tensor_diagonal_dart V
     ==> tr_tensor_diagonal_local_rule_messages (\a. r (i,a)) (\a. if a IN V then s (i,a) else ARB) d =
         tr_tensor_diagonal_local_rule_messages r s (tr_tensor_diagonal_map_embed_dart i d)`,
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART;
    tr_tensor_diagonal_local_rule_messages; tr_tensor_diagonal_map_embed_dart]);;

let TR_TENSOR_DIAGONAL_GZIP_MATCHED_WINDOW = prove
 (`!b n (W:(A)tr_tensor_diagonal_window) (r:I#A->(S)tr_tensor_diagonal_local_rule) s i x.
     tr_tensor_diagonal_window b n W
     ==> (tr_tensor_diagonal_map_matched (tr_tensor_diagonal_window_V W) (tr_tensor_diagonal_window_G W)
            {t | t < n} (tr_tensor_diagonal_window_stub W) x
            (tr_tensor_diagonal_local_rule_messages (\a. r (i,a))
               (\a. if a IN tr_tensor_diagonal_window_V W then s (i,a) else ARB)) <=>
          tr_tensor_diagonal_window_inside n W
            (tr_tensor_diagonal_local_rule_messages r s o tr_tensor_diagonal_map_embed_dart i) /\
          (!t. t < n
               ==> tr_tensor_diagonal_local_rule_messages r s
                     (tr_tensor_diagonal_map_embed_dart i (tr_tensor_diagonal_window_stub W t)) = x t))`,
  ASM_SIMP_TAC[tr_tensor_diagonal_window; tr_tensor_diagonal_map; tr_tensor_diagonal_map_matched;
    tr_tensor_diagonal_window_inside; IN_ELIM_THM; o_THM; TR_TENSOR_DIAGONAL_GZIP_MSG_EMBED]);;

let TR_TENSOR_DIAGONAL_GZIP_MSG_SMALL = prove
 (`!b (Ix:I->bool) k (W:I->(A)tr_tensor_diagonal_window) l (r:I#A->(S)tr_tensor_diagonal_local_rule) s x.
     (!i. i IN Ix ==> tr_tensor_diagonal_window b (k i) (W i)) /\
     (!v. v IN tr_tensor_diagonal_window_vert Ix W ==> tr_tensor_diagonal_local_rule_small (r v) l) /\
     s IN tr_tensor_diagonal_local_rule_states (tr_tensor_diagonal_window_vert Ix W) r /\
     x IN tr_tensor_diagonal_window_stubs Ix k
     ==> FST (tr_tensor_diagonal_local_rule_messages r s (tr_tensor_diagonal_window_embed_stub W x)) < 2 EXP l /\
         SND (tr_tensor_diagonal_local_rule_messages r s (tr_tensor_diagonal_window_embed_stub W x)) < 2 EXP l`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GZIP_EMBED_STUB_IN; TR_TENSOR_DIAGONAL_MAP_IN_DART;
    tr_tensor_diagonal_local_rule_messages; tr_tensor_diagonal_local_rule_states;
    IN_CARTESIAN_PRODUCT; tr_tensor_diagonal_local_rule_small]);;

let TR_TENSOR_DIAGONAL_GZIP_FACTOR_POINT = prove
 (`!b (Ix:I->bool) k (W:I->(A)tr_tensor_diagonal_window) wir l (r:I#A->(S)tr_tensor_diagonal_local_rule) s.
     FINITE Ix /\ (!i. i IN Ix ==> tr_tensor_diagonal_window b (k i) (W i)) /\
     tr_tensor_diagonal_window_wiring Ix k wir /\
     (!v. v IN tr_tensor_diagonal_window_vert Ix W ==> tr_tensor_diagonal_local_rule_small (r v) l) /\
     s IN tr_tensor_diagonal_local_rule_states (tr_tensor_diagonal_window_vert Ix W) r
     ==> isum (tr_tensor_diagonal_window_boundary Ix k wir l)
           (\y. iproduct Ix
                  (\i. if tr_tensor_diagonal_map_matched (tr_tensor_diagonal_window_V (W i))
                            (tr_tensor_diagonal_window_G (W i)) {t | t < k i}
                            (tr_tensor_diagonal_window_stub (W i))
                            (tr_tensor_diagonal_window_boundary_get y i)
                            (tr_tensor_diagonal_local_rule_messages (\v. r (i,v))
                               (\v. if v IN tr_tensor_diagonal_window_V (W i) then s (i,v) else ARB))
                       then iproduct (tr_tensor_diagonal_window_V (W i))
                              (\v. tr_tensor_diagonal_local_rule_wt (r (i,v))
                                     (if v IN tr_tensor_diagonal_window_V (W i) then s (i,v) else ARB))
                       else &0)) =
         if tr_tensor_diagonal_map_match (tr_tensor_diagonal_window_vert Ix W)
              (tr_tensor_diagonal_window_glue k W wir) (tr_tensor_diagonal_local_rule_messages r s)
         then iproduct (tr_tensor_diagonal_window_vert Ix W) (\v. tr_tensor_diagonal_local_rule_wt (r v) (s v))
         else &0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `iproduct Ix (\i. iproduct (tr_tensor_diagonal_window_V ((W:I->(A)tr_tensor_diagonal_window) i))
       (\v. tr_tensor_diagonal_local_rule_wt ((r:I#A->(S)tr_tensor_diagonal_local_rule) (i,v))
              (if v IN tr_tensor_diagonal_window_V (W i) then (s:I#A->S) (i,v) else ARB))) =
    iproduct (tr_tensor_diagonal_window_vert Ix W) (\v. tr_tensor_diagonal_local_rule_wt (r v) (s v))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_window_vert; TR_TENSOR_DIAGONAL_GZIP_IPRODUCT_SIGMA;
     IPRODUCT_EQ; tr_tensor_diagonal_window];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GZIP_IPRODUCT_COND] THEN
  MP_TAC(SPEC `b:num` TR_TENSOR_DIAGONAL_GZIP_MATCHED_WINDOW) THEN DISCH_TAC THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_window_boundary_get] THEN
  ABBREV_TAC `m = tr_tensor_diagonal_local_rule_messages (r:I#A->(S)tr_tensor_diagonal_local_rule)
    (s:I#A->S)` THEN
  SUBGOAL_THEN
   `!y:I#num->num#num.
      (!i. i IN Ix
           ==> tr_tensor_diagonal_window_inside ((k:I->num) i) ((W:I->(A)tr_tensor_diagonal_window) i)
                 ((m:(I#A)#num->num#num) o tr_tensor_diagonal_map_embed_dart i) /\
               (!t. t < k i
                    ==> m (tr_tensor_diagonal_map_embed_dart i (tr_tensor_diagonal_window_stub (W i)
                      t)) = y (i,t))) <=>
      (!i. i IN Ix ==> tr_tensor_diagonal_window_inside (k i) (W i) (m o
        tr_tensor_diagonal_map_embed_dart i)) /\
      (!x. x IN tr_tensor_diagonal_window_stubs Ix k ==> y x = m
        (tr_tensor_diagonal_window_embed_stub W x))`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[FORALL_PAIR_THM; tr_tensor_diagonal_window_stubs; TR_TENSOR_DIAGONAL_MAP_IN_SIGMA; IN_ELIM_THM;
                tr_tensor_diagonal_window_embed_stub; tr_tensor_diagonal_map_embed_stub] THEN
    SMT_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `y0 = \x:I#num. if x IN tr_tensor_diagonal_window_stubs Ix (k:I->num)
                             then (m:(I#A)#num->num#num)
                                    (tr_tensor_diagonal_window_embed_stub
                                      (W:I->(A)tr_tensor_diagonal_window) x)
                             else ARB` THEN
  SUBGOAL_THEN
   `!y. y IN tr_tensor_diagonal_window_boundary Ix k wir l
        ==> ((!x. x IN tr_tensor_diagonal_window_stubs Ix (k:I->num)
                  ==> y x = (m:(I#A)#num->num#num)
                              (tr_tensor_diagonal_window_embed_stub (W:I->(A)tr_tensor_diagonal_window) x)) <=>
             y = y0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:I#num->num#num` THEN
    REWRITE_TAC[tr_tensor_diagonal_window_boundary; IN_ELIM_THM;
                TR_TENSOR_DIAGONAL_GSOCK_EXTENSIONAL] THEN
    ASM_SMT_TAC[FUN_EQ_THM];
    ALL_TAC] THEN
  ABBREV_TAC
   `ins <=> !i. i IN Ix
                ==> tr_tensor_diagonal_window_inside ((k:I->num) i)
                  ((W:I->(A)tr_tensor_diagonal_window) i)
                      ((m:(I#A)#num->num#num) o tr_tensor_diagonal_map_embed_dart i)` THEN
  TRANS_TAC EQ_TRANS
   `isum (tr_tensor_diagonal_window_boundary Ix k wir l)
      (\y. if ins /\ y = y0
           then iproduct (tr_tensor_diagonal_window_vert Ix (W:I->(A)tr_tensor_diagonal_window))
                  (\v. tr_tensor_diagonal_local_rule_wt ((r:I#A->(S)tr_tensor_diagonal_local_rule)
                    v) (s v))
           else &0)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[ISUM_EQ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`b:num`; `Ix:I->bool`; `k:I->num`; `W:I->(A)tr_tensor_diagonal_window`; `wir:I#num->I#num`;
                 `m:(I#A)#num->num#num`] TR_TENSOR_DIAGONAL_WINDOW_MATCH_GLUE_IFF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_CASES_TAC `ins:bool` THEN ASM_REWRITE_TAC[ISUM_0; ISUM_DELTA] THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`b:num`; `Ix:I->bool`; `k:I->num`; `W:I->(A)tr_tensor_diagonal_window`; `l:num`;
                 `r:I#A->(S)tr_tensor_diagonal_local_rule`; `s:I#A->S`] TR_TENSOR_DIAGONAL_GZIP_MSG_SMALL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!x. x IN tr_tensor_diagonal_window_stubs Ix (k:I->num)
                    ==> (wir:I#num->I#num) x IN tr_tensor_diagonal_window_stubs Ix k`
  ASSUME_TAC THENL [ASM_SMT_TAC[tr_tensor_diagonal_window_wiring]; ALL_TAC] THEN
  EXPAND_TAC "y0" THEN
  REWRITE_TAC[tr_tensor_diagonal_window_boundary; IN_ELIM_THM;
              TR_TENSOR_DIAGONAL_GSOCK_EXTENSIONAL;
              tr_tensor_diagonal_fits; o_THM] THEN
  ASM_SIMP_TAC[]);;

let TR_TENSOR_DIAGONAL_WINDOW_FACTOR = prove
 (`!b (Ix:I->bool) k (W:I->(A)tr_tensor_diagonal_window) wir l
    (r:I#A->(S)tr_tensor_diagonal_local_rule).
     FINITE Ix /\ (!i. i IN Ix ==> tr_tensor_diagonal_window b (k i) (W i)) /\
     tr_tensor_diagonal_window_wiring Ix k wir /\
     (!v. v IN tr_tensor_diagonal_window_vert Ix W ==> tr_tensor_diagonal_local_rule_small (r v) l)
     ==> isum (tr_tensor_diagonal_local_rule_states (tr_tensor_diagonal_window_vert Ix W) r)
           (\s. if tr_tensor_diagonal_map_match (tr_tensor_diagonal_window_vert Ix W)
                     (tr_tensor_diagonal_window_glue k W wir) (tr_tensor_diagonal_local_rule_messages r s)
                then iproduct (tr_tensor_diagonal_window_vert Ix W)
                       (\v. tr_tensor_diagonal_local_rule_wt (r v) (s v))
                else &0) =
         isum (tr_tensor_diagonal_window_boundary Ix k wir l)
           (\y. iproduct Ix
                  (\i. tr_tensor_diagonal_window_part (k i) (W i) (\v. r (i,v))
                         (tr_tensor_diagonal_window_boundary_get y i)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i. i IN Ix ==> FINITE (tr_tensor_diagonal_local_rule_states
                                   (tr_tensor_diagonal_window_V ((W:I->(A)tr_tensor_diagonal_window) i))
                                   (\v. (r:I#A->(S)tr_tensor_diagonal_local_rule) (i,v)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_local_rule_states; FINITE_CARTESIAN_PRODUCT_FINITE;
     tr_tensor_diagonal_window_vert;
     TR_TENSOR_DIAGONAL_MAP_IN_SIGMA; tr_tensor_diagonal_local_rule_small;
       tr_tensor_diagonal_window];
    ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_window_part; tr_tensor_diagonal_map_partition] THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GSOCK_IPRODUCT_ISUM] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ISUM_SWAP o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_WINDOW_BOUNDARY_CARD; FINITE_CARTESIAN_PRODUCT_FINITE];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_local_rule_states; TR_TENSOR_DIAGONAL_GZIP_ISUM_CP_SIGMA] THEN
  MATCH_MP_TAC ISUM_EQ THEN ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GZIP_FACTOR_POINT;
    tr_tensor_diagonal_local_rule_states; ISUM_EQ; IPRODUCT_EQ]);;

let TR_TENSOR_DIAGONAL_WINDOW_DECK_FACTOR = prove
 (`!b (Ix:I->bool) k (W:I->(A)tr_tensor_diagonal_window) wir
    (L:(R,K,D,S)tr_tensor_diagonal_deck) x c f l.
     FINITE Ix /\ (!i. i IN Ix ==> tr_tensor_diagonal_window b (k i) (W i)) /\
     tr_tensor_diagonal_window_wiring Ix k wir /\ tr_tensor_diagonal_deck b L /\
     c IN tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_deck_knit L) x /\
     tr_tensor_diagonal_multiset_tab (tr_tensor_diagonal_window_vert Ix W) f = c /\
     tr_tensor_diagonal_map_match (tr_tensor_diagonal_window_vert Ix W) (tr_tensor_diagonal_window_glue k W wir)
       (tr_tensor_diagonal_on_ports (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_deck_knit L)) f) /\
     (!v. v IN tr_tensor_diagonal_window_vert Ix W
          ==> tr_tensor_diagonal_local_rule_small (tr_tensor_diagonal_deck_rule L (f v)) l)
     ==> tr_tensor_diagonal_deck_weight L x c =
         isum (tr_tensor_diagonal_window_boundary Ix k wir l)
           (\y. iproduct Ix
                  (\i. tr_tensor_diagonal_window_part (k i) (W i) (\v. tr_tensor_diagonal_deck_rule L (f (i,v)))
                         (tr_tensor_diagonal_window_boundary_get y i)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`b:num`; `L:(R,K,D,S)tr_tensor_diagonal_deck`; `x:num->bool`; `c:R->num`;
                 `tr_tensor_diagonal_window_vert Ix (W:I->(A)tr_tensor_diagonal_window)`; `f:I#A->R`;
                 `tr_tensor_diagonal_window_glue k (W:I->(A)tr_tensor_diagonal_window) wir`]
    TR_TENSOR_DIAGONAL_DECK_WEIGHT_EQ) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_window_vert; TR_TENSOR_DIAGONAL_GPROJ_FINITE_SIGMA;
      tr_tensor_diagonal_window; TR_TENSOR_DIAGONAL_WINDOW_GLUE_MAP];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_WINDOW_FACTOR; tr_tensor_diagonal_local_rule_states]);;

(* ------------------------------------------------------------------------- *)
(* Terminal observations of multisets of records.                            *)
(* ------------------------------------------------------------------------- *)

(* The multiset of the pairs (terminal index, bit) of the records of m. *)

let tr_tensor_diagonal_observations = new_definition
 `tr_tensor_diagonal_observations (terminal:X->num option) (bit:X->bool) (m:X->num) =
    tr_tensor_diagonal_mbind m
      (\r (y:num#bool). if terminal r = SOME (FST y) /\ bit r = SND y then 1 else 0)`;;

let TR_TENSOR_DIAGONAL_GZIP_OBS_FINITE = prove
 (`!(terminal:X->num option) bit m.
     FINITE (tr_tensor_diagonal_msupp m)
     ==> FINITE (tr_tensor_diagonal_msupp (tr_tensor_diagonal_observations terminal bit m))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_observations] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `UNIONS (IMAGE (\r. tr_tensor_diagonal_msupp
                     ((\r (y:num#bool). if (terminal:X->num option) r = SOME (FST y) /\ bit r = SND y
                                        then 1 else 0) r))
                     (tr_tensor_diagonal_msupp (m:X->num)))` THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_GZIP_MBIND_SUPP] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_GZIP_UNIONS_FINITE THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `r:X` THEN DISCH_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{((@i. (terminal:X->num option) r = SOME i), (bit:X->bool) r)}` THEN
  REWRITE_TAC[FINITE_SING; SUBSET; IN_SING; tr_tensor_diagonal_msupp; IN_ELIM_THM;
              TR_TENSOR_DIAGONAL_GZIP_COND10; FORALL_PAIR_THM; PAIR_EQ] THEN
  SMT_TAC[]);;

let TR_TENSOR_DIAGONAL_MEM_OBSERVATIONS = prove
 (`!(terminal:X->num option) bit m i y.
     tr_tensor_diagonal_multiset (:X) m
     ==> ((i,y) IN tr_tensor_diagonal_msupp (tr_tensor_diagonal_observations terminal bit m) <=>
          ?r. r IN tr_tensor_diagonal_msupp m /\ terminal r = SOME i /\ bit r = y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_multiset] THEN STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_observations; tr_tensor_diagonal_mbind] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [tr_tensor_diagonal_msupp] THEN
  ASM_SIMP_TAC[IN_ELIM_THM; NSUM_EQ_0_IFF; MULT_EQ_0; TR_TENSOR_DIAGONAL_GZIP_COND10] THEN
  REWRITE_TAC[tr_tensor_diagonal_msupp; IN_ELIM_THM] THEN SMT_TAC[]);;

let TR_TENSOR_DIAGONAL_OBSERVATIONS_EQ_ZERO = prove
 (`!(terminal:X->num option) bit m.
     tr_tensor_diagonal_multiset (:X) m
     ==> (tr_tensor_diagonal_observations terminal bit m = tr_tensor_diagonal_mempty <=>
          !r. r IN tr_tensor_diagonal_msupp m ==> terminal r = NONE)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `!i y. ~((i,y) IN tr_tensor_diagonal_msupp
                     (tr_tensor_diagonal_observations (terminal:X->num option) bit m))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; tr_tensor_diagonal_mempty; FORALL_PAIR_THM;
                tr_tensor_diagonal_msupp; IN_ELIM_THM];
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MEM_OBSERVATIONS] THEN
    MESON_TAC[cases "option"; distinctness "option"]]);;

let TR_TENSOR_DIAGONAL_COUNT_OBSERVATIONS = prove
 (`!(terminal:X->num option) bit m i.
     tr_tensor_diagonal_multiset (:X) m
     ==> tr_tensor_diagonal_mmap FST (tr_tensor_diagonal_observations terminal bit m) i =
         tr_tensor_diagonal_mmap terminal m (SOME i)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[tr_tensor_diagonal_multiset]) THEN
  REWRITE_TAC[tr_tensor_diagonal_mmap] THEN
  TRANS_TAC EQ_TRANS
   `nsum {(i,T),(i,F)} (tr_tensor_diagonal_observations (terminal:X->num option) bit m)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[NSUM_SUPERSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`(i:num,T)`; `tr_tensor_diagonal_observations (terminal:X->num option) bit m`;
                 `{(i:num,F)}`] (CONJUNCT2 NSUM_CLAUSES)) THEN
  REWRITE_TAC[FINITE_SING; IN_SING; PAIR_EQ; NSUM_SING] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_observations; tr_tensor_diagonal_mbind; GSYM NSUM_ADD] THEN
  SUBGOAL_THEN `{x | ~((m:X->num) x = 0) /\ (terminal:X->num option) x = SOME i} =
                {x | x IN tr_tensor_diagonal_msupp m /\ terminal x = SOME i}` SUBST1_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM; tr_tensor_diagonal_msupp]; ALL_TAC] THEN
  REWRITE_TAC[NSUM_RESTRICT_SET] THEN ASM_SMT_TAC[NSUM_EQ]);;

let TR_TENSOR_DIAGONAL_OBSERVATIONS_MAP = prove
 (`!(terminal:X->num option) bit (m:Y->num) f.
     tr_tensor_diagonal_multiset (:Y) m
     ==> tr_tensor_diagonal_observations terminal bit (tr_tensor_diagonal_mmap f m) =
         tr_tensor_diagonal_observations (terminal o f) (bit o f) m`,
  ASM_SIMP_TAC[tr_tensor_diagonal_multiset; tr_tensor_diagonal_observations;
    TR_TENSOR_DIAGONAL_GZIP_MBIND_MMAP; o_THM]);;

let TR_TENSOR_DIAGONAL_OBSERVATIONS_TAB = prove
 (`!(terminal:X->num option) bit (V:A->bool) f.
     FINITE V
     ==> tr_tensor_diagonal_observations terminal bit (tr_tensor_diagonal_multiset_tab V f) =
         tr_tensor_diagonal_observations (terminal o f) (bit o f) (tr_tensor_diagonal_multiset_tab V (\v. v))`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MULTISET_MAP_TAB; ETA_AX; TR_TENSOR_DIAGONAL_OBSERVATIONS_MAP;
    TR_TENSOR_DIAGONAL_MULTISET_TAB_MULTISET]);;

let TR_TENSOR_DIAGONAL_OBSERVATIONS_BIND = prove
 (`!(terminal:X->num option) bit (m:Y->num) f.
     tr_tensor_diagonal_multiset (:Y) m /\
     (!y. y IN tr_tensor_diagonal_msupp m ==> tr_tensor_diagonal_multiset (:X) (f y))
     ==> tr_tensor_diagonal_observations terminal bit (tr_tensor_diagonal_mbind m f) =
         tr_tensor_diagonal_mbind m (\y. tr_tensor_diagonal_observations terminal bit (f y))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_multiset; SUBSET_UNIV] THEN STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_observations] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_GZIP_MBIND_ASSOC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Observations, terms, mass and cost of knits.                              *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_knit_obs = new_definition
 `tr_tensor_diagonal_knit_obs (L:(R,K,D)tr_tensor_diagonal_knit) m =
    tr_tensor_diagonal_observations (tr_tensor_diagonal_knit_terminal L) (tr_tensor_diagonal_knit_bit L) m`;;

let tr_tensor_diagonal_knit_terms = new_definition
 `tr_tensor_diagonal_knit_terms (L:(R,K,D)tr_tensor_diagonal_knit) m =
    tr_tensor_diagonal_mcard (tr_tensor_diagonal_knit_obs L m)`;;

let TR_TENSOR_DIAGONAL_KNIT_ROOTS_OBS = prove
 (`!(L:(R,K,D)tr_tensor_diagonal_knit) m.
     tr_tensor_diagonal_multiset (tr_tensor_diagonal_knit_R L) m
     ==> tr_tensor_diagonal_knit_roots L m = tr_tensor_diagonal_mmap FST (tr_tensor_diagonal_knit_obs L m) 0`,
  ASM_SIMP_TAC[tr_tensor_diagonal_knit_roots; tr_tensor_diagonal_knit_obs;
    TR_TENSOR_DIAGONAL_COUNT_OBSERVATIONS; TR_TENSOR_DIAGONAL_GZIP_MULTISET_UNIV]);;

let TR_TENSOR_DIAGONAL_KNIT_EXPOSES_OBS = prove
 (`!(L:(R,K,D)tr_tensor_diagonal_knit) x m.
     tr_tensor_diagonal_multiset (tr_tensor_diagonal_knit_R L) m
     ==> (tr_tensor_diagonal_knit_exposes L x m <=>
          !i y. (i,y) IN tr_tensor_diagonal_msupp (tr_tensor_diagonal_knit_obs L m) ==> (y <=> x i))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_GZIP_MULTISET_UNIV) THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_knit_obs; TR_TENSOR_DIAGONAL_MEM_OBSERVATIONS;
               tr_tensor_diagonal_knit_exposes] THEN
  SMT_TAC[]);;

let TR_TENSOR_DIAGONAL_KNIT_VALID_OBS = prove
 (`!(L:(R,K,D)tr_tensor_diagonal_knit) x m.
     tr_tensor_diagonal_multiset (tr_tensor_diagonal_knit_R L) m
     ==> (tr_tensor_diagonal_knit_valid L x m <=>
          tr_tensor_diagonal_bal (tr_tensor_diagonal_knit_sock L) m /\
          tr_tensor_diagonal_mmap FST (tr_tensor_diagonal_knit_obs L m) 0 = 1 /\
          !i y. (i,y) IN tr_tensor_diagonal_msupp (tr_tensor_diagonal_knit_obs L m) ==> (y <=> x i))`,
  ASM_SIMP_TAC[tr_tensor_diagonal_knit_valid; TR_TENSOR_DIAGONAL_KNIT_ROOTS_OBS;
    TR_TENSOR_DIAGONAL_KNIT_EXPOSES_OBS]);;

let TR_TENSOR_DIAGONAL_KNIT_TERMS_ZERO = prove
 (`!(L:(R,K,D)tr_tensor_diagonal_knit) m.
     tr_tensor_diagonal_multiset (tr_tensor_diagonal_knit_R L) m
     ==> (tr_tensor_diagonal_knit_terms L m = 0 <=>
          !r. r IN tr_tensor_diagonal_msupp m ==> tr_tensor_diagonal_knit_terminal L r = NONE)`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GZIP_MULTISET_UNIV; tr_tensor_diagonal_knit_terms;
    tr_tensor_diagonal_knit_obs; TR_TENSOR_DIAGONAL_GZIP_MCARD_EQ_0;
    TR_TENSOR_DIAGONAL_GZIP_OBS_FINITE; tr_tensor_diagonal_multiset;
    TR_TENSOR_DIAGONAL_OBSERVATIONS_EQ_ZERO]);;

let TR_TENSOR_DIAGONAL_KNIT_VALID_TERMS = prove
 (`!b (L:(R,K,D)tr_tensor_diagonal_knit) x m.
     tr_tensor_diagonal_knit b L /\ tr_tensor_diagonal_knit_valid L x m
     ==> tr_tensor_diagonal_knit_terms L m = b`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[tr_tensor_diagonal_knit_valid]) THEN
  DISCH_THEN(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_MULTISET_EXISTS_TAB) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`Ix:num->bool`; `g:num->R`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`L:(R,K,D)tr_tensor_diagonal_knit`; `x:num->bool`; `m:R->num`; `Ix:num->bool`; `g:num->R`]
    TR_TENSOR_DIAGONAL_KNIT_VALID_EXISTS_MATCH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `G:num#num->num#num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`b:num`; `L:(R,K,D)tr_tensor_diagonal_knit`; `x:num->bool`; `m:R->num`; `Ix:num->bool`;
                 `g:num->R`; `G:num#num->num#num`] TR_TENSOR_DIAGONAL_KNIT_VALID_SOUND) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `tr_tensor_diagonal_multiset_tab (Ix:num->bool) (g:num->R) = m` THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  REWRITE_TAC[tr_tensor_diagonal_knit_terms; tr_tensor_diagonal_knit_obs; tr_tensor_diagonal_observations] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TR_TENSOR_DIAGONAL_GZIP_MCARD_MBIND o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GSOCK_TAB_SUPP; FINITE_IMAGE; TR_TENSOR_DIAGONAL_GZIP_OBS1];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GZIP_OBS1; TR_TENSOR_DIAGONAL_MULTISET_NSUM_TAB] THEN
  SUBGOAL_THEN
   `nsum Ix (\i. if tr_tensor_diagonal_knit_terminal (L:(R,K,D)tr_tensor_diagonal_knit) ((g:num->R) i) = NONE
                 then 0 else 1) =
    CARD {i | i IN Ix /\ ~(tr_tensor_diagonal_knit_terminal L (g i) = NONE)}`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_NSUM; FINITE_RESTRICT; NSUM_RESTRICT_SET] THEN
    MATCH_MP_TAC NSUM_EQ THEN REPEAT STRIP_TAC THEN BETA_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{i | i IN Ix /\ ~(tr_tensor_diagonal_knit_terminal (L:(R,K,D)tr_tensor_diagonal_knit) ((g:num->R) i) = NONE)} =
    IMAGE (tr_tensor_diagonal_map_panel_root Ix (tr_tensor_diagonal_knit_terminal L o g)) {i | i < b}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN X_GEN_TAC `v:num` THEN EQ_TAC THENL
     [STRIP_TAC THEN
      SUBGOAL_THEN `?j. tr_tensor_diagonal_knit_terminal (L:(R,K,D)tr_tensor_diagonal_knit) ((g:num->R) v) = SOME j`
      STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[cases "option"]; ALL_TAC] THEN
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_PANEL_EQ_ROOT; o_THM; tr_tensor_diagonal_map_panel];
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_PANEL_TERMINAL_ROOT; o_THM]];
    ALL_TAC] THEN
  ASM_SMT_TAC[CARD_IMAGE_INJ; FINITE_NUMSEG_LT; TR_TENSOR_DIAGONAL_MAP_PANEL_TERMINAL_ROOT;
    CARD_NUMSEG_LT]);;

let TR_TENSOR_DIAGONAL_KNIT_TERMS_BIND = prove
 (`!(L:(R,K,D)tr_tensor_diagonal_knit) (m:X->num) f.
     tr_tensor_diagonal_multiset (:X) m /\
     (!y. y IN tr_tensor_diagonal_msupp m ==> tr_tensor_diagonal_multiset (:R) (f y))
     ==> tr_tensor_diagonal_knit_terms L (tr_tensor_diagonal_mbind m f) =
         tr_tensor_diagonal_mnsum m (\y. tr_tensor_diagonal_knit_terms L (f y))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_knit_terms; tr_tensor_diagonal_knit_obs] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_OBSERVATIONS_BIND; TR_TENSOR_DIAGONAL_GZIP_MCARD_MBIND;
    tr_tensor_diagonal_multiset; TR_TENSOR_DIAGONAL_GZIP_OBS_FINITE]);;

let TR_TENSOR_DIAGONAL_KNIT_MASS_BIND = prove
 (`!(L:(R,K,D)tr_tensor_diagonal_knit) q (m:X->num) f.
     tr_tensor_diagonal_multiset (:X) m /\
     (!y. y IN tr_tensor_diagonal_msupp m ==> tr_tensor_diagonal_multiset (:R) (f y))
     ==> tr_tensor_diagonal_knit_mass L q (tr_tensor_diagonal_mbind m f) =
         tr_tensor_diagonal_mnsum m (\y. tr_tensor_diagonal_knit_mass L q (f y))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_knit_mass] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_GZIP_MNSUM_MBIND THEN ASM_MESON_TAC[tr_tensor_diagonal_multiset]);;

let TR_TENSOR_DIAGONAL_KNIT_COST_BIND = prove
 (`!(L:(R,K,D)tr_tensor_diagonal_knit) (m:X->num) f.
     tr_tensor_diagonal_multiset (:X) m /\
     (!y. y IN tr_tensor_diagonal_msupp m ==> tr_tensor_diagonal_multiset (:R) (f y))
     ==> tr_tensor_diagonal_knit_cost L (tr_tensor_diagonal_mbind m f) =
         (\d. tr_tensor_diagonal_misum m (\y. tr_tensor_diagonal_knit_cost L (f y) d))`,
  ASM_SIMP_TAC[tr_tensor_diagonal_knit_cost; TR_TENSOR_DIAGONAL_GZIP_MISUM_MBIND;
    tr_tensor_diagonal_multiset]);;

(* ------------------------------------------------------------------------- *)
(* Counting soups and tuples of soups.                                       *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_GRAMMAR_FINITE_CARD_SOUP = prove
 (`!(Xs:X->bool) (Ys:Y->bool) (f:Y->X->num) n.
     FINITE Xs /\
     (!y. y IN Ys ==> tr_tensor_diagonal_multiset Xs (f y) /\ tr_tensor_diagonal_mcard (f y) <= n) /\
     (!y z. y IN Ys /\ z IN Ys /\ f y = f z ==> y = z)
     ==> FINITE Ys /\ CARD Ys <= (CARD Xs + 1) EXP n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`f:Y->X->num`; `Ys:Y->bool`;
                       `{m | tr_tensor_diagonal_multiset (Xs:X->bool) m /\ tr_tensor_diagonal_mcard m <= n}`;
                       `(CARD (Xs:X->bool) + 1) EXP n`] TR_TENSOR_DIAGONAL_GZIP_INJ_BOUND) THEN
  ASM_SMT_TAC[FORALL_IN_IMAGE; TR_TENSOR_DIAGONAL_GZIP_MSETS_LE]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_CARD_SOUPS = prove
 (`!(Ix:I->bool) (Zs:I->Z->bool) (Ys:Y->bool) (f:Y->I->Z->num) m n.
     FINITE Ix /\ (!i. i IN Ix ==> FINITE (Zs i) /\ CARD (Zs i) <= m) /\
     (!y i. y IN Ys /\ i IN Ix ==> tr_tensor_diagonal_multiset (Zs i) (f y i)) /\
     (!y. y IN Ys ==> nsum Ix (\i. tr_tensor_diagonal_mcard (f y i)) <= n) /\
     (!y z. y IN Ys /\ z IN Ys /\ (!i. i IN Ix ==> f y i = f z i) ==> y = z)
     ==> FINITE Ys /\ CARD Ys <= (m + 2) EXP (n + CARD Ix)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\i:I. {M:Z->num | tr_tensor_diagonal_multiset (Zs i) M}`;
                 `\(i:I) (M:Z->num). tr_tensor_diagonal_mcard M`;
                 `m:num`; `Ys:Y->bool`; `f:Y->I->Z->num`; `n:num`]
    (MATCH_MP TR_TENSOR_DIAGONAL_GZIP_COUNT_TUPLES (ASSUME `FINITE (Ix:I->bool)`))) THEN
  DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC FINITE_CARD_LE_SUBSET THEN
    EXISTS_TAC `{M:Z->num | tr_tensor_diagonal_multiset (Zs (i:I)) M /\ tr_tensor_diagonal_mcard M <= c}` THEN
    MP_TAC(ISPECL [`(Zs:I->Z->bool) i`; `c:num`] TR_TENSOR_DIAGONAL_GZIP_MSETS_LE) THEN
    ASM_SMT_TAC[LE_TRANS; EXP_MONO_LE];
    ASM_SMT_TAC[];
    ASM_SMT_TAC[];
    ASM_MESON_TAC[]]);;
