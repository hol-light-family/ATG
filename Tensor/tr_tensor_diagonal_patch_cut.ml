(* ------------------------------------------------------------------------- *)
(* Signed generation on a cut: a table that is a sum of separable pieces of  *)
(* bounded bit length is spanned with signed coefficients by few             *)
(* representatives (a maximal dissociated family modulo a power of two);     *)
(* interval trees of noncrossing chords give thin tables.                    *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_diagonal_patch_decoder.ml):     *)
(* - Tables are functions tf : (num->num#num)->int; all hypotheses quantify  *)
(*   over the boundary inputs of tr_tensor_diagonal_patch_bdy w s. In        *)
(*   TR_TENSOR_DIAGONAL_PATCH_SIGNED_FAMILY the table f is given on finite   *)
(*   sets Xs, Tx and the representatives are indexed by a finite set of      *)
(*   numbers Ix; TR_TENSOR_DIAGONAL_PATCH_SPANNED_OF_DECOMP sums over a      *)
(*   finite set Tx.                                                          *)
(* - Lists of indices below s are lists of numbers;                          *)
(*   tr_tensor_diagonal_patch_interval s a b is the list of the numbers      *)
(*   from a below MIN b s; the list of all indices is                        *)
(*   list_of_seq (\i. i) s. TR_TENSOR_DIAGONAL_PATCH_MEM_INTERVAL assumes    *)
(*   i < s.                                                                  *)
(* - Chords are relations num->num->bool                                     *)
(*   (tr_tensor_diagonal_patch_noncrossing,                                  *)
(*   tr_tensor_diagonal_patch_allowed).                                      *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)

type_invention_error := false;;
needs "Tensor/tr_tensor_diagonal_patch_decoder.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Signed families.                                                          *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_PATCH_DISSOCIATED_CARD = prove
 (`!(Tx:T->bool) (f:X->T->int) m S.
     FINITE Tx /\ FINITE S /\ ~(m = 0) /\
     (!A B. A SUBSET S /\ B SUBSET S /\
            (!t. t IN Tx ==> (isum A (\x. f x t) == isum B (\x. f x t)) (mod &m))
            ==> A = B)
     ==> 2 EXP CARD S <= m EXP CARD Tx`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `encd = \A:X->bool. \t:T. if t IN Tx then num_of_int (isum A (\x. (f:X->T->int) x t) rem &m) else 0` THEN
  UNDISCH_THEN
   `!A B. A SUBSET S /\ B SUBSET S /\
          (!t. t IN Tx
               ==> (isum A (\x. (f:X->T->int) x t) == isum B (\x. f x t))
                   (mod &m))
          ==> A = B`
   (fun diss ->
  SUBGOAL_THEN `2 EXP CARD (S:X->bool) = CARD (IMAGE (encd:(X->bool)->T->num) {A | A SUBSET S})`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM CARD_POWERSET] THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN
    ASM_SIMP_TAC[FINITE_POWERSET; IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`A:X->bool`; `B:X->bool`] THEN STRIP_TAC THEN
    MATCH_MP_TAC diss THEN
    ASM_SMT_TAC[INT_REM_EQ];
    ALL_TAC]) THEN
  TRANS_TAC LE_TRANS `CARD {g:T->num | (!t. t IN Tx ==> g t IN {k:num | k < m}) /\ (!t. ~(t IN Tx) ==> g t = 0)}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET THEN
    ASM_SIMP_TAC[FINITE_FUNSPACE; FINITE_NUMSEG_LT; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    MP_TAC(INST [`0`,`d:num`] (ISPECL [`Tx:T->bool`; `{k:num | k < m}`] CARD_FUNSPACE)) THEN
    ASM_SMT_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT]]);;

let TR_TENSOR_DIAGONAL_PATCH_DISSOCIATED_EXPAND = prove
 (`!(Tx:T->bool) (f:X->T->int) (m:int) S x A B.
     FINITE S /\ ~(x IN S) /\ A SUBSET (x INSERT S) /\ B SUBSET (x INSERT S) /\ x IN A /\ ~(x IN B) /\
     (!t. t IN Tx ==> (isum A (\y. f y t) == isum B (\y. f y t)) (mod m))
     ==> ?c. (!s. s IN S ==> abs (c s) <= &1) /\
             !t. t IN Tx ==> (f x t == isum S (\s. f s t * c s)) (mod m)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `\s:X. (if s IN B then &1 else &0) - (if s IN A DELETE x then &1 else &0):int` THEN
  CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[] THEN REPEAT COND_CASES_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `t:T` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `(B:X->bool) SUBSET S /\ (A DELETE x) SUBSET S` STRIP_ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `isum A (\y:X. (f:X->T->int) y t) = f x t + isum (A DELETE x) (\y. f y t)` ASSUME_TAC
    THENL
   [GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV) [GSYM(MATCH_MP INSERT_DELETE (ASSUME `(x:X) IN A`))] THEN
    ASM_SIMP_TAC[ISUM_CLAUSES; IN_DELETE; FINITE_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `isum S (\s:X. (f:X->T->int) s t * ((if s IN B then &1 else &0) - (if s IN A DELETE x then &1 else &0))) =
                isum B (\y. f y t) - isum (A DELETE x) (\y. f y t)` SUBST1_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `isum S (\s:X. (if s IN B then (f:X->T->int) s t else &0) - (if s IN A DELETE x then f s t else &0))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[ISUM_EQ];
      ASM_SIMP_TAC[ISUM_SUB; GSYM ISUM_RESTRICT_SET] THEN BINOP_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      ASM SET_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:T`) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC INTEGER_RULE);;

let TR_TENSOR_DIAGONAL_PATCH_SIGNED_BOUND = prove
 (`!(X:int) Y D. &0 < X /\ &1 <= Y /\ D <= Y /\ &0 <= D ==> X + D * X < X * Y * &4`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `D * X <= Y * (X:int)` ASSUME_TAC THENL
   [MATCH_MP_TAC INT_LE_RMUL THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `X * (&1 + Y) < X * (&4 * Y:int)` MP_TAC THENL
   [MATCH_MP_TAC INT_LT_LMUL THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `D * X <= Y * (X:int)` THEN INT_ARITH_TAC);;

let TR_TENSOR_DIAGONAL_PATCH_SIGNED_LIFT = prove
 (`!(S:X->bool) (f:X->T->int) c b d x t.
     FINITE S /\ CARD S <= 2 EXP d /\ (!s. s IN S ==> abs (c s) <= &1) /\
     abs (f x t) <= &2 pow b /\ (!s. s IN S ==> abs (f s t) <= &2 pow b) /\
     (f x t == isum S (\s. f s t * c s)) (mod (&(2 EXP (b + d + 2))))
     ==> f x t = isum S (\s. f s t * c s)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INT_CONG_IMP_EQ THEN
  EXISTS_TAC `&(2 EXP (b + d + 2)):int` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(INT_ARITH `!x y M X D. abs x <= X /\ abs y <= D * X /\ X + D * X < M ==> abs (x - y) < M:int`) THEN
  MAP_EVERY EXISTS_TAC [`(&2 pow b):int`; `&(CARD (S:X->bool)):int`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC INT_LE_TRANS THEN
    EXISTS_TAC `isum S (\s:X. abs ((f:X->T->int) s t * c s))` THEN ASM_SIMP_TAC[ISUM_ABS] THEN
    TRANS_TAC INT_LE_TRANS `isum (S:X->bool) (\s. &2 pow b)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC ISUM_LE THEN ASM_REWRITE_TAC[INT_ABS_MUL] THEN X_GEN_TAC `y:X` THEN DISCH_TAC THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM INT_MUL_RID] THEN ASM_SMT_TAC[INT_LE_MUL2];
      ASM_SIMP_TAC[ISUM_CONST; INT_LE_REFL]];
    ASM_SMT_TAC[INT_OF_NUM_POW; INT_POW_ADD; TR_TENSOR_DIAGONAL_PATCH_SIGNED_BOUND;
      EXP_EQ_0]]);;

let TR_TENSOR_DIAGONAL_PATCH_SIGNED_COMB = prove
 (`!(Xs:X->bool) (Tx:T->bool) (f:X->T->int) (m:int) S x.
     S SUBSET Xs /\ FINITE Xs /\
     (!A B. A SUBSET S /\ B SUBSET S /\
            (!t. t IN Tx ==> (isum A (\x. f x t) == isum B (\x. f x t)) (mod m)) ==> A = B) /\
     (!S'. S' SUBSET Xs /\
           (!A B. A SUBSET S' /\ B SUBSET S' /\
                  (!t. t IN Tx ==> (isum A (\x. f x t) == isum B (\x. f x t)) (mod m)) ==> A = B)
           ==> CARD S' <= CARD S) /\
     x IN Xs
     ==> ?c. (!s. s IN S ==> abs (c s) <= &1) /\
             !t. t IN Tx ==> (f x t == isum S (\s. f s t * c s)) (mod m)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "diss") (CONJUNCTS_THEN2 (LABEL_TAC "max") ASSUME_TAC)))) THEN
  SUBGOAL_THEN `FINITE (S:X->bool)` ASSUME_TAC THENL [ASM_SMT_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  ASM_CASES_TAC `(x:X) IN S` THENL
   [EXISTS_TAC `\s:X. if s = x then &1 else &0:int` THEN
    CONJ_TAC THENL [GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN INT_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `t:T` THEN DISCH_TAC THEN
    SUBGOAL_THEN `isum S (\s:X. (f:X->T->int) s t * (\s. if s = x then &1 else &0) s) = f x t`
      (fun th -> REWRITE_TAC[th; INTEGER_RULE `(a:int == a) (mod n)`]) THEN
    TRANS_TAC EQ_TRANS `isum S (\s:X. if s = x then (f:X->T->int) x t else &0)` THEN
    ASM_SMT_TAC[ISUM_EQ; ISUM_DELTA];
    ALL_TAC] THEN
  REMOVE_THEN "max" (MP_TAC o SPEC `(x:X) INSERT S`) THEN
  SUBGOAL_THEN `~(CARD ((x:X) INSERT S) <= CARD S)`
   (fun th -> REWRITE_TAC[th]) THENL
   [REMOVE_THEN "diss" (K ALL_TAC) THEN
    ASM_SIMP_TAC[CARD_CLAUSES; ARITH_RULE `~(SUC n <= n)`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:X) INSERT S SUBSET Xs` (fun th -> REWRITE_TAC[th]) THENL [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `A:X->bool` (X_CHOOSE_THEN `B:X->bool` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `FINITE (A:X->bool) /\ FINITE (B:X->bool)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET; FINITE_INSERT];
    ALL_TAC] THEN
  ASM_CASES_TAC `(x:X) IN A` THEN ASM_CASES_TAC `(x:X) IN B` THENL
   [MATCH_MP_TAC(TAUT `F ==> p`) THEN UNDISCH_TAC `~(A:X->bool = B)` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC(SET_RULE `(x:X) IN A /\ x IN B /\ A DELETE x = B DELETE x ==> A = B`) THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "diss" MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL [ASM SET_TAC[]; ASM SET_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `t:T` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:T`) THEN
    ASM_SIMP_TAC[ISUM_DELETE] THEN CONV_TAC INTEGER_RULE;
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_PATCH_DISSOCIATED_EXPAND THEN
    MAP_EVERY EXISTS_TAC [`A:X->bool`; `B:X->bool`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_PATCH_DISSOCIATED_EXPAND THEN
    MAP_EVERY EXISTS_TAC [`B:X->bool`; `A:X->bool`] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `t:T` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C MP (ASSUME `(t:T) IN Tx`) o SPEC `t:T`) THEN
    DISCH_THEN(ACCEPT_TAC o MATCH_MP (INTEGER_RULE `!a b m:int. (a == b) (mod m) ==> (b == a) (mod m)`));
    MATCH_MP_TAC(TAUT `F ==> p`) THEN UNDISCH_TAC `~(A:X->bool = B)` THEN REWRITE_TAC[] THEN
    USE_THEN "diss" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[]]);;

let TR_TENSOR_DIAGONAL_PATCH_SIGNED_REINDEX = prove
 (`!(S:X->bool) Xs (Tx:T->bool) (f:X->T->int) N.
     FINITE S /\ S SUBSET Xs /\ CARD S <= N /\
     (!x. x IN Xs ==> ?c. (!s. s IN S ==> abs (c s) <= &1) /\
                          !t. t IN Tx ==> f x t = isum S (\s. f s t * c s))
     ==> ?(Ix:num->bool) rep.
           FINITE Ix /\ CARD Ix <= N /\ (!i. i IN Ix ==> rep i IN Xs) /\
           !x. x IN Xs
               ==> ?c. (!i. i IN Ix ==> abs (c i) <= &1) /\
                       !t. t IN Tx ==> f x t = isum Ix (\i. f (rep i) t * c i)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  GEN_REWRITE_TAC LAND_CONV [FINITE_INDEX_NUMBERS] THEN
  DISCH_THEN(X_CHOOSE_THEN `Ix:num->bool` (X_CHOOSE_THEN `rep:num->X` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN `CARD (IMAGE (rep:num->X) Ix) = CARD Ix` ASSUME_TAC THENL
   [MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`Ix:num->bool`; `rep:num->X`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    ASM_ARITH_TAC;
    ASM_SMT_TAC[FUN_IN_IMAGE];
    X_GEN_TAC `x:X` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(x:X) IN Xs`)) THEN
    DISCH_THEN(X_CHOOSE_THEN `c:X->int` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `\i:num. (c:X->int) (rep i)` THEN ASM_SMT_TAC[FUN_IN_IMAGE; ISUM_IMAGE; o_DEF]]);;

let TR_TENSOR_DIAGONAL_PATCH_SIGNED_FAMILY = prove
 (`!(Xs:X->bool) (Tx:T->bool) (f:X->T->int) b d.
     FINITE Xs /\ FINITE Tx /\
     (!x t. x IN Xs /\ t IN Tx ==> abs (f x t) <= &2 pow b) /\
     (b + d + 2) * CARD Tx <= 2 EXP d
     ==> ?(Ix:num->bool) rep.
           FINITE Ix /\ CARD Ix <= 2 EXP d /\ (!i. i IN Ix ==> rep i IN Xs) /\
           !x. x IN Xs
               ==> ?c. (!i. i IN Ix ==> abs (c i) <= &1) /\
                       !t. t IN Tx ==> f x t = isum Ix (\i. f (rep i) t * c i)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `m = 2 EXP (b + d + 2)` THEN
  SUBGOAL_THEN
   `?S:X->bool. S SUBSET Xs /\
      (!A B. A SUBSET S /\ B SUBSET S /\
             (!t. t IN Tx ==> (isum A (\x. (f:X->T->int) x t) == isum B (\x. f x t)) (mod &m)) ==> A = B) /\
      (!S'. S' SUBSET Xs /\
            (!A B. A SUBSET S' /\ B SUBSET S' /\
                   (!t. t IN Tx ==> (isum A (\x. f x t) == isum B (\x. f x t)) (mod &m)) ==> A = B)
            ==> CARD S' <= CARD S)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `\n. ?S:X->bool. S SUBSET Xs /\
      (!A B. A SUBSET S /\ B SUBSET S /\
             (!t. t IN Tx ==> (isum A (\x. (f:X->T->int) x t) == isum B (\x. f x t)) (mod &m)) ==> A = B) /\
      CARD S = n` num_MAX) THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `(a /\ b) /\ (c ==> d) ==> ((a /\ b <=> c) ==> d)`) THEN
    CONJ_TAC THENL
     [CONJ_TAC THENL
       [EXISTS_TAC `0` THEN EXISTS_TAC `{}:X->bool` THEN
        REWRITE_TAC[EMPTY_SUBSET; CARD_CLAUSES; SUBSET_EMPTY] THEN MESON_TAC[];
        EXISTS_TAC `CARD(Xs:X->bool)` THEN ASM_SMT_TAC[CARD_SUBSET]];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (S:X->bool)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `CARD (S:X->bool) <= 2 EXP d` ASSUME_TAC THENL
   [MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_PATCH_DISSOCIATED_CARD) THEN
    ASM_SMT_TAC[EXP_EQ_0; EXP_EXP; LE_EXP];
    ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_PATCH_SIGNED_REINDEX THEN
  EXISTS_TAC `S:X->bool` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:X` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`Xs:X->bool`; `Tx:T->bool`; `f:X->T->int`; `&m:int`; `S:X->bool`; `x:X`]
    TR_TENSOR_DIAGONAL_PATCH_SIGNED_COMB) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:X->int` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `t:T` THEN DISCH_TAC THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_PATCH_SIGNED_LIFT THEN
  MAP_EVERY EXISTS_TAC [`b:num`; `d:num`] THEN
  ASM_SMT_TAC[]);;

let TR_TENSOR_DIAGONAL_PATCH_SPLICE_RANK_ONE = prove
 (`!w s (g:(num->num#num)->int) (l:num list) (Ix:num->bool) rep (c:num->int) p x z.
     FINITE Ix /\
     (!x y. x IN tr_tensor_diagonal_patch_bdy w s /\ y IN tr_tensor_diagonal_patch_bdy w s
            ==> g (tr_tensor_diagonal_patch_splice l x y) * g (tr_tensor_diagonal_patch_splice l y x) =
                g x * g y) /\
     p IN tr_tensor_diagonal_patch_bdy w s /\
     (~(g p = &0) \/ !y. y IN tr_tensor_diagonal_patch_bdy w s ==> g y = &0) /\
     (!i. i IN Ix ==> rep i IN tr_tensor_diagonal_patch_bdy w s) /\
     x IN tr_tensor_diagonal_patch_bdy w s /\ z IN tr_tensor_diagonal_patch_bdy w s /\
     g (tr_tensor_diagonal_patch_splice l x p) =
     isum Ix (\i. g (tr_tensor_diagonal_patch_splice l (rep i) p) * c i)
     ==> g (tr_tensor_diagonal_patch_splice l x z) =
         isum Ix (\i. g (tr_tensor_diagonal_patch_splice l (rep i) z) * c i)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "rect")
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC)))) THEN
  STRIP_TAC THENL
   [SUBGOAL_THEN
     `!a. a IN tr_tensor_diagonal_patch_bdy w s
          ==> (g:(num->num#num)->int) (tr_tensor_diagonal_patch_splice l a z) * g p =
              g (tr_tensor_diagonal_patch_splice l a p) * g (tr_tensor_diagonal_patch_splice l p z)`
     (LABEL_TAC "fac") THENL
     [X_GEN_TAC `a:num->num#num` THEN DISCH_TAC THEN
      REMOVE_THEN "rect" (MP_TAC o SPECL [`tr_tensor_diagonal_patch_splice l a z`;
        `p:num->num#num`]) THEN
      ASM_SIMP_TAC[tr_tensor_diagonal_patch_splice; TR_TENSOR_DIAGONAL_PATCH_SPLICE_BDY];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(g:(num->num#num)->int) (tr_tensor_diagonal_patch_splice l x z) * g p =
      isum Ix (\i. g (tr_tensor_diagonal_patch_splice l ((rep:num->num->num#num) i) z) * c i) * g p`
    MP_TAC THENL
     [USE_THEN "fac" (SUBST1_TAC o C MATCH_MP (ASSUME `(x:num->num#num) IN tr_tensor_diagonal_patch_bdy w s`)) THEN
      SUBST1_TAC(ASSUME `(g:(num->num#num)->int) (tr_tensor_diagonal_patch_splice l x p) =
        isum Ix (\i. g (tr_tensor_diagonal_patch_splice l ((rep:num->num->num#num) i) p) * c i)`) THEN
      REWRITE_TAC[GSYM ISUM_RMUL] THEN
      MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      USE_THEN "fac" (MP_TAC o SPEC `(rep:num->num->num#num) i`) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; CONV_TAC INT_RING];
      ASM_REWRITE_TAC[INT_EQ_MUL_RCANCEL]];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PATCH_SPLICE_BDY; ISUM_EQ_0]]);;

let TR_TENSOR_DIAGONAL_PATCH_SPANNED_OF_DECOMP = prove
 (`!w s (tf:(num->num#num)->int) b d (l:num list) (Tx:T->bool) piece.
     FINITE Tx /\
     (!x. x IN tr_tensor_diagonal_patch_bdy w s ==> tf x = isum Tx (\t. piece t x)) /\
     (!t x. t IN Tx /\ x IN tr_tensor_diagonal_patch_bdy w s ==> abs (piece t x) <= &2 pow b) /\
     (!t x y. t IN Tx /\ x IN tr_tensor_diagonal_patch_bdy w s /\ y IN tr_tensor_diagonal_patch_bdy w s
              ==> piece t (tr_tensor_diagonal_patch_splice l x y) *
                  piece t (tr_tensor_diagonal_patch_splice l y x) =
                  piece t x * piece t y) /\
     (b + d + 2) * CARD Tx <= 2 EXP d
     ==> tr_tensor_diagonal_patch_spanned w s tf d l`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "sum")
    (CONJUNCTS_THEN2 (LABEL_TAC "bnd") (CONJUNCTS_THEN2 (LABEL_TAC "rect") ASSUME_TAC)))) THEN
  ABBREV_TAC `p = \t:T. @y. y IN tr_tensor_diagonal_patch_bdy w s /\
     (~((piece:T->(num->num#num)->int) t y = &0) \/
      !y'. y' IN tr_tensor_diagonal_patch_bdy w s ==> piece t y' = &0)` THEN
  SUBGOAL_THEN
   `!x t. x IN tr_tensor_diagonal_patch_bdy w s
          ==> (p:T->num->num#num) t IN tr_tensor_diagonal_patch_bdy w s /\
              (~((piece:T->(num->num#num)->int) t (p t) = &0) \/
               !y'. y' IN tr_tensor_diagonal_patch_bdy w s ==> piece t y' = &0)`
  (LABEL_TAC "piv") THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_patch_bdy w s`; `Tx:T->bool`;
     `\x t. (piece:T->(num->num#num)->int) t
              (tr_tensor_diagonal_patch_splice l x ((p:T->num->num#num) t))`;
     `b:num`; `d:num`] TR_TENSOR_DIAGONAL_PATCH_SIGNED_FAMILY) THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_PATCH_CARD_BDY] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PATCH_SPLICE_BDY];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Ix:num->bool` (X_CHOOSE_THEN `rep:num->num->num#num` STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC(INST_TYPE [`:num`,`:I`] TR_TENSOR_DIAGONAL_PATCH_SPANNED_OF_SMALL_FAMILY) THEN
  MAP_EVERY EXISTS_TAC [`Ix:num->bool`; `rep:num->num->num#num`] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:num->num#num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(x:num->num#num) IN tr_tensor_diagonal_patch_bdy w s`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->int` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `c:num->int` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `z:num->num#num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `tr_tensor_diagonal_patch_splice l x z IN tr_tensor_diagonal_patch_bdy w s /\
    (!i. i IN Ix ==> tr_tensor_diagonal_patch_splice l ((rep:num->num->num#num) i) z IN
                     tr_tensor_diagonal_patch_bdy w s)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PATCH_SPLICE_BDY];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `isum Ix (\i. isum Tx (\t. (piece:T->(num->num#num)->int) t
    (tr_tensor_diagonal_patch_splice l ((rep:num->num->num#num) i) z)) * c i)` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[ISUM_EQ]] THEN
  USE_THEN "sum" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME
    `tr_tensor_diagonal_patch_splice l x z IN tr_tensor_diagonal_patch_bdy w s`)]) THEN
  REWRITE_TAC[GSYM ISUM_RMUL] THEN
  MP_TAC(ISPECL [`\i t. (piece:T->(num->num#num)->int) t
      (tr_tensor_diagonal_patch_splice l ((rep:num->num->num#num) i) z) * c i`;
    `Ix:num->bool`; `Tx:T->bool`] ISUM_SWAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `t:T` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_PATCH_SPLICE_RANK_ONE THEN
  MAP_EVERY EXISTS_TAC [`w:num`; `s:num`; `(p:T->num->num#num) t`] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Interval trees of cheap cuts.                                             *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_patch_noncrossing = new_definition
 `tr_tensor_diagonal_patch_noncrossing (chord:num->num->bool) <=>
    !a i b j. a < i /\ i < b /\ b < j /\ chord a b /\ chord i j ==> F`;;

let tr_tensor_diagonal_patch_allowed = new_definition
 `tr_tensor_diagonal_patch_allowed (chord:num->num->bool) a b <=>
    !i j. chord i j ==> ~(a < i /\ i < b /\ b < j) /\ ~(i < a /\ a < j /\ j < b)`;;

let TR_TENSOR_DIAGONAL_PATCH_ALLOWED_SPLIT = prove
 (`!(chord:num->num->bool) a b.
     tr_tensor_diagonal_patch_allowed chord a b /\ tr_tensor_diagonal_patch_noncrossing chord /\
     a + 1 < b
     ==> ?m. a < m /\ m < b /\ tr_tensor_diagonal_patch_allowed chord a m /\
             tr_tensor_diagonal_patch_allowed chord m b`,
  REWRITE_TAC[tr_tensor_diagonal_patch_allowed; tr_tensor_diagonal_patch_noncrossing] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ab") (CONJUNCTS_THEN2 (LABEL_TAC "nc") ASSUME_TAC)) THEN
  SUBGOAL_THEN `?m. (m <= b - 1 /\ (m = a + 1 \/ (chord:num->num->bool) a m)) /\
                   !x. (x <= b - 1 /\ (x = a + 1 \/ chord a x)) ==> x <= m` MP_TAC THENL
   [MP_TAC(SPEC `\m. m <= b - 1 /\ (m = a + 1 \/ (chord:num->num->bool) a m)` num_MAX) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pm"))
     (LABEL_TAC "max"))) THEN
  USE_THEN "max" (MP_TAC o SPEC `a + 1`) THEN ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `!i j. (chord:num->num->bool) i j ==> ~(a < i /\ i < m /\ m < j) /\ ~(i < a /\ a < j /\ j < m)`
  (LABEL_TAC "am") THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `m:num` THEN ASM_SMT_TAC[]);;

let tr_tensor_diagonal_patch_interval = new_definition
 `tr_tensor_diagonal_patch_interval s a b = list_of_seq (\i. a + i) (MIN b s - a)`;;

let TR_TENSOR_DIAGONAL_PATCH_MEM_LIST_OF_SEQ = prove
 (`!(f:num->A) n x. MEM x (list_of_seq f n) <=> ?j. j < n /\ x = f j`,
  MATCH_ACCEPT_TAC TR_TENSOR_DIAGONAL_MAP_MEM_LIST_OF_SEQ);;

let TR_TENSOR_DIAGONAL_PATCH_MEM_INTERVAL = prove
 (`!s a b i. i < s ==> (MEM i (tr_tensor_diagonal_patch_interval s a b) <=> a <= i /\ i < b)`,
  REWRITE_TAC[tr_tensor_diagonal_patch_interval; TR_TENSOR_DIAGONAL_PATCH_MEM_LIST_OF_SEQ] THEN
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [STRIP_TAC THEN ASM_REWRITE_TAC[] THEN UNDISCH_TAC `j < MIN b s - a` THEN ARITH_TAC;
    STRIP_TAC THEN EXISTS_TAC `i - a:num` THEN ASM_ARITH_TAC]);;

let TR_TENSOR_DIAGONAL_PATCH_LIST_OF_SEQ_ADD = prove
 (`!(f:num->A) m n. list_of_seq f (m + n) = APPEND (list_of_seq f m) (list_of_seq (\i. f (m + i)) n)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[ADD_CLAUSES; list_of_seq; APPEND_NIL; APPEND_ASSOC]);;

let TR_TENSOR_DIAGONAL_PATCH_INTERVAL_APPEND = prove
 (`!s a m b.
     a <= m /\ m <= b
     ==> tr_tensor_diagonal_patch_interval s a b =
         APPEND (tr_tensor_diagonal_patch_interval s a m) (tr_tensor_diagonal_patch_interval s m b)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_patch_interval] THEN
  SUBGOAL_THEN `MIN b s - a = (MIN m s - a) + (MIN b s - m)` SUBST1_TAC THENL
   [REWRITE_TAC[MIN] THEN REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_PATCH_LIST_OF_SEQ_ADD] THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[LIST_OF_SEQ_EQ_ON]);;

let TR_TENSOR_DIAGONAL_PATCH_MEM_INTERVAL_IMP = prove
 (`!s a b i. MEM i (tr_tensor_diagonal_patch_interval s a b) ==> a <= i /\ i < b /\ i < s`,
  ASM_SMT_TAC[tr_tensor_diagonal_patch_interval; TR_TENSOR_DIAGONAL_PATCH_MEM_LIST_OF_SEQ]);;

let TR_TENSOR_DIAGONAL_PATCH_THIN_NONCROSSING = prove
 (`!w s (tf:(num->num#num)->int) d N (chord:num->num->bool).
     tr_tensor_diagonal_patch_noncrossing chord /\ 0 < s /\ s <= N /\
     (!i j. chord i j ==> j < N) /\
     (!a b. tr_tensor_diagonal_patch_allowed chord a b
            ==> tr_tensor_diagonal_patch_spanned w s tf d (tr_tensor_diagonal_patch_interval s a b))
     ==> tr_tensor_diagonal_patch_thin w s tf d (list_of_seq (\i. i) s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!n a b. a < s /\ a < b /\ b - a <= n /\ tr_tensor_diagonal_patch_allowed chord a b
            ==> tr_tensor_diagonal_patch_thin w s tf d (tr_tensor_diagonal_patch_interval s a b)`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL [REPEAT STRIP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_CASES_TAC `a + 1 < b` THENL
     [MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_PATCH_ALLOWED_SPLIT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
      MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_PATCH_INTERVAL_APPEND) THEN
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PATCH_THIN_FORK; TR_TENSOR_DIAGONAL_PATCH_MEM_INTERVAL_IMP;
        tr_tensor_diagonal_patch_interval];
      SUBGOAL_THEN `tr_tensor_diagonal_patch_interval s a b = [a]` SUBST1_TAC THENL
       [REWRITE_TAC[tr_tensor_diagonal_patch_interval] THEN
        SUBGOAL_THEN `MIN b s - a = 1` SUBST1_TAC THENL
         [REWRITE_TAC[MIN] THEN COND_CASES_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
        REWRITE_TAC[num_CONV `1`; list_of_seq; APPEND; ADD_CLAUSES];
        MATCH_MP_TAC TR_TENSOR_DIAGONAL_PATCH_THIN_LEAF THEN ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `[a] = tr_tensor_diagonal_patch_interval s a b` SUBST1_TAC THENL
         [REWRITE_TAC[tr_tensor_diagonal_patch_interval] THEN
          SUBGOAL_THEN `MIN b s - a = 1` SUBST1_TAC THENL
           [REWRITE_TAC[MIN] THEN COND_CASES_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
          REWRITE_TAC[num_CONV `1`; list_of_seq; APPEND; ADD_CLAUSES];
          FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`N:num`; `0`; `N:num`]) THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_patch_interval; ADD_CLAUSES; SUB_0; MIN] THEN
  ASM_SMT_TAC[tr_tensor_diagonal_patch_allowed]);;

