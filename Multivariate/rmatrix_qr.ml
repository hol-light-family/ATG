(* ========================================================================= *)
(* Triangular complex matrices over a finite index set and the Cholesky      *)
(* factorisation.                                                            *)
(*                                                                           *)
(* The matrices are those of Library/rmatrix.ml over complex_ring. The       *)
(* index set s carries no order; a function ord:K->real, injective on s,     *)
(* gives one.                                                                *)
(*                                                                           *)
(*   rmatrix_triangular s ord b   b is a matrix over s with b i j = 0        *)
(*                                whenever ord j < ord i (upper triangular   *)
(*                                in the order of ord)                       *)
(*                                                                           *)
(* Results, for finite s and ord injective on s where it is needed:          *)
(*                                                                           *)
(*   RING_DET_COMPLEX_TRIANGULAR   the determinant of an array that vanishes *)
(*                                 at (i,j), i and j distinct, whenever      *)
(*                                 ord j <= ord i (ord need not be           *)
(*                                 injective) is the product of its diagonal *)
(*   RING_DET_RMATRIX_TRIANGULAR   the same for triangular matrices          *)
(*   RMATRIX_TRIANGULAR_MUL_DIAGONAL, RMATRIX_TRIANGULAR_INV                 *)
(*                                 inverses are triangular, and the diagonal *)
(*                                 of a product (inverse) is the product     *)
(*                                 (inverse) of the diagonals                *)
(*   RMATRIX_CHOLESKY              a positive definite h is adjoint(b) b for *)
(*                                 a triangular b with positive diagonal     *)
(*                                                                           *)
(* Method. The Cholesky factor is built by induction on the index set: the   *)
(* index m with the least value of ord is split off, the Schur complement of *)
(* h at m (Multivariate/rmatrix_posdef.ml) is positive definite and has a    *)
(* factor b' by induction, and b has the row h m j / sqrt(h m m) at m, zeros *)
(* below it and b' elsewhere (RMATRIX_CHOLESKY_STEP).                        *)
(* ========================================================================= *)
(* Pruned for this repository: 11 of the 20 theorems of this file are kept.  *)

needs "Multivariate/rmatrix_minors.ml";;

prioritize_int();; prioritize_num();; prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Minimal elements for a real valued function, and determinants of          *)
(* triangular arrays.                                                        *)
(* ------------------------------------------------------------------------- *)

let FINITE_REAL_KEY_MINIMAL = prove
 (`!(s:K->bool) (ord:K->real).
        FINITE s /\ ~(s = {}) ==> ?m. m IN s /\ !i. i IN s ==> ord m <= ord i`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `IMAGE (ord:K->real) s` INF_FINITE) THEN
  ASM_SMT_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; IN_IMAGE]);;

let RING_DET_COMPLEX_TRIANGULAR = prove
 (`!(s:K->bool) (ord:K->real) f.
        FINITE s /\
        (!i j. i IN s /\ j IN s /\ ~(i = j) /\ ord j <= ord i
               ==> f i j = Cx(&0))
        ==> ring_det complex_ring s f = cproduct s (\i. f i i)`,
  SUBGOAL_THEN
   `!(ord:K->real) (f:K->K->complex) n (s:K->bool).
        FINITE s /\ CARD s = n /\
        (!i j. i IN s /\ j IN s /\ ~(i = j) /\ ord j <= ord i
               ==> f i j = Cx(&0))
        ==> ring_det complex_ring s f = cproduct s (\i. f i i)`
   (fun th -> MESON_TAC[th]) THEN
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN X_GEN_TAC `s:K->bool` THEN
  STRIP_TAC THENL
   [ASM_SMT_TAC[CARD_EQ_0; RING_DET_EMPTY; CPRODUCT_CLAUSES;
     COMPLEX_RING_CLAUSES];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL FINITE_REAL_KEY_MINIMAL) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[CARD_CLAUSES];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:K` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`s:K->bool`; `{m:K}`; `f:K->K->complex`]
        RING_DET_COMPLEX_BLOCK_TRIANGULAR) THEN
  ASM_REWRITE_TAC[SING_SUBSET; IN_SING; IN_DIFF] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[SET_RULE `s DIFF {m:K} = s DELETE m`] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s DELETE (m:K)`) THEN
  ASM_SIMP_TAC[FINITE_DELETE; CARD_DELETE; IN_DELETE; SUC_SUB1] THEN
  DISCH_THEN SUBST1_TAC THEN
  SIMP_TAC[RING_DET_SING; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  SUBGOAL_THEN `s = (m:K) INSERT (s DELETE m)`
   (fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [th])
  THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[CPRODUCT_CLAUSES; FINITE_DELETE; IN_DELETE]);;

(* ------------------------------------------------------------------------- *)
(* Triangular matrices: products, determinants, inverses.                    *)
(* ------------------------------------------------------------------------- *)

let rmatrix_triangular = new_definition
 `rmatrix_triangular (s:K->bool) (ord:K->real) (b:K->K->complex) <=>
        b IN rmatrix complex_ring s s /\
        !i j. i IN s /\ j IN s /\ ord j < ord i ==> b i j = Cx(&0)`;;

let RMATRIX_TRIANGULAR_IMP_RMATRIX = prove
 (`!(s:K->bool) ord b.
        rmatrix_triangular s ord b ==> b IN rmatrix complex_ring s s`,
  SIMP_TAC[rmatrix_triangular]);;

let RMATRIX_TRIANGULAR_MUL_DIAGONAL = prove
 (`!(s:K->bool) ord a b i.
        FINITE s /\ (!i j. i IN s /\ j IN s /\ ord i = ord j ==> i = j) /\
        rmatrix_triangular s ord a /\ rmatrix_triangular s ord b /\ i IN s
        ==> rmatrix_mul complex_ring s s s a b i i = a i i * b i i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rmatrix_triangular] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RMATRIX_MUL_COMPONENT; COMPLEX_RING_SUM;
               COMPLEX_RING_CLAUSES] THEN
  ASM_SMT_TAC[VSUM_EQ; COMPLEX_ENTIRE; VSUM_COMPLEX_DELTA]);;

let RING_DET_RMATRIX_TRIANGULAR = prove
 (`!(s:K->bool) ord b.
        FINITE s /\ (!i j. i IN s /\ j IN s /\ ord i = ord j ==> i = j) /\
        rmatrix_triangular s ord b
        ==> ring_det complex_ring s b = cproduct s (\i. b i i)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rmatrix_triangular] THEN STRIP_TAC THEN
  MATCH_MP_TAC RING_DET_COMPLEX_TRIANGULAR THEN
  EXISTS_TAC `ord:K->real` THEN ASM_SMT_TAC[]);;

let RMATRIX_TRIANGULAR_DIAGONAL_NONZERO = prove
 (`!(s:K->bool) ord b i.
        FINITE s /\ (!i j. i IN s /\ j IN s /\ ord i = ord j ==> i = j) /\
        rmatrix_triangular s ord b /\
        ~(ring_det complex_ring s b = Cx(&0)) /\ i IN s
        ==> ~(b i i = Cx(&0))`,
  ASM_SMT_TAC[RING_DET_RMATRIX_TRIANGULAR; CPRODUCT_EQ_0]);;

let RING_DET_RMATRIX_TRIANGULAR_POSITIVE = prove
 (`!(s:K->bool) ord b.
        FINITE s /\ (!i j. i IN s /\ j IN s /\ ord i = ord j ==> i = j) /\
        rmatrix_triangular s ord b /\
        (!i. i IN s ==> real(b i i) /\ &0 < Re(b i i))
        ==> ~(ring_det complex_ring s b = Cx(&0))`,
  ASM_SMT_TAC[RING_DET_RMATRIX_TRIANGULAR; CPRODUCT_EQ_0; RE_CX]);;

let RMATRIX_TRIANGULAR_INV = prove
 (`!(s:K->bool) ord b.
        FINITE s /\ (!i j. i IN s /\ j IN s /\ ord i = ord j ==> i = j) /\
        rmatrix_triangular s ord b /\
        ~(ring_det complex_ring s b = Cx(&0))
        ==> rmatrix_triangular s ord (rmatrix_inv complex_ring s b) /\
            (!i. i IN s ==> rmatrix_inv complex_ring s b i i = inv(b i i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RMATRIX_TRIANGULAR_IMP_RMATRIX) THEN
  ABBREV_TAC `c = rmatrix_inv complex_ring (s:K->bool) b` THEN
  SUBGOAL_THEN
   `(c:K->K->complex) IN rmatrix complex_ring s s /\
    rmatrix_mul complex_ring s s s c b = rmatrix_1 complex_ring s`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RMATRIX_INV; RMATRIX_MUL_LINV; COMPLEX_RING_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j:K. j IN s ==> ~((b:K->K->complex) j j = Cx(&0))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RMATRIX_TRIANGULAR_DIAGONAL_NONZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `rmatrix_triangular (s:K->bool) ord c` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[rmatrix_triangular] THEN
    X_GEN_TAC `i:K` THEN
    ASM_CASES_TAC `(i:K) IN s` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`{j:K | j IN s /\ ord j < ord i /\ ~((c:K->K->complex) i j = Cx(&0))}`;
      `ord:K->real`] FINITE_REAL_KEY_MINIMAL) THEN
    ASM_SIMP_TAC[FINITE_RESTRICT] THEN
    MATCH_MP_TAC(TAUT `(q ==> F) /\ (~p ==> r) ==> (p ==> q) ==> r`) THEN
    CONJ_TAC THENL
     [ALL_TAC;
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN MESON_TAC[]] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:K`
     (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "min"))) THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o C AP_THM `j:K` o C AP_THM `i:K` o
      check (is_eq o concl)) THEN
    ASM_SIMP_TAC[RMATRIX_MUL_COMPONENT; RMATRIX_1_COMPONENT;
                 COMPLEX_RING_SUM; COMPLEX_RING_CLAUSES] THEN
    SUBGOAL_THEN `~(i:K = j)` ASSUME_TAC THENL
     [ASM_MESON_TAC[REAL_LT_REFL]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `vsum s (\m:K. (c:K->K->complex) i m * b m j) =
      vsum s (\m. if m = j then c i m * b m j else Cx(&0))`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[VSUM_EQ; COMPLEX_ENTIRE; rmatrix_triangular];
      ASM_REWRITE_TAC[VSUM_COMPLEX_DELTA; COMPLEX_ENTIRE] THEN
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`s:K->bool`; `ord:K->real`; `c:K->K->complex`;
                 `b:K->K->complex`; `i:K`]
        RMATRIX_TRIANGULAR_MUL_DIAGONAL) THEN
  ASM_SIMP_TAC[RMATRIX_1_COMPONENT; COMPLEX_RING_CLAUSES] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:K`) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The Cholesky factorisation of a positive definite matrix.                 *)
(* ------------------------------------------------------------------------- *)

let RMATRIX_CHOLESKY_STEP = prove
 (`!(s:K->bool) ord m h b'.
        FINITE s /\ ~(m IN s) /\ (!i. i IN s ==> ord m < ord i) /\
        rmatrix_posdef (m INSERT s) h /\
        rmatrix_triangular s ord b' /\
        (!i. i IN s ==> real(b' i i) /\ &0 < Re(b' i i)) /\
        rmatrix_mul complex_ring s s s (rmatrix_adjoint cnj s s b') b' =
        rmatrix_schur_complement m s h
        ==> ?b. rmatrix_triangular (m INSERT s) ord b /\
                (!i. i IN m INSERT s ==> real(b i i) /\ &0 < Re(b i i)) /\
                rmatrix_mul complex_ring (m INSERT s) (m INSERT s)
                  (m INSERT s)
                  (rmatrix_adjoint cnj (m INSERT s) (m INSERT s) b) b = h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `t = (m:K) INSERT s` THEN
  SUBGOAL_THEN
   `FINITE(t:K->bool) /\ (m:K) IN t /\ (!i. i IN s ==> i IN t /\ ~(i = m))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_INSERT];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RMATRIX_POSDEF_IMP_RMATRIX) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RMATRIX_POSDEF_IMP_HERMITIAN) THEN
  SUBGOAL_THEN
   `!i j:K. i IN t /\ j IN t ==> cnj((h:K->K->complex) i j) = h j i`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RMATRIX_HERMITIAN_COMPONENT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`t:K->bool`; `h:K->K->complex`; `m:K`]
        RMATRIX_POSDEF_DIAGONAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `x = Re((h:K->K->complex) m m)` THEN
  SUBGOAL_THEN `(h:K->K->complex) m m = Cx x` ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN ASM_MESON_TAC[REAL]; ALL_TAC] THEN
  ABBREV_TAC `beta = Cx(sqrt x)` THEN
  SUBGOAL_THEN
   `~(beta = Cx(&0)) /\ beta * beta = Cx x /\ cnj beta = beta /\
    real beta /\ &0 < Re beta`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[CX_MUL; CNJ_CX; REAL_CX; RE_CX; SQRT_POS_LT;
     SQRT_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j:K. i IN s /\ j IN s
            ==> vsum s (\a. cnj((b':K->K->complex) a i) * b' a j) =
                (h:K->K->complex) i j - h i m * h m j / Cx x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    UNDISCH_TAC
     `rmatrix_mul complex_ring s s s (rmatrix_adjoint cnj s s b') b' =
      rmatrix_schur_complement (m:K) s h` THEN
    DISCH_THEN(MP_TAC o C AP_THM `j:K` o C AP_THM `i:K`) THEN
    ASM_SMT_TAC[RMATRIX_MUL_COMPONENT; COMPLEX_RING_SUM; COMPLEX_RING_CLAUSES;
      RMATRIX_SCHUR_COMPLEMENT_COMPONENT; VSUM_EQ; RMATRIX_ADJOINT_COMPONENT];
    ALL_TAC] THEN
  ABBREV_TAC
   `b = RESTRICTION t (\i:K. RESTRICTION t
          (\j:K. if i = m then (h:K->K->complex) m j / beta
                 else if j = m then Cx(&0) else b' i j))` THEN
  SUBGOAL_THEN
   `(b:K->K->complex) IN rmatrix complex_ring t t /\
    (!j. j IN t ==> b m j = (h:K->K->complex) m j / beta) /\
    (!i. i IN s ==> b i m = Cx(&0)) /\
    (!i j. i IN s /\ j IN s ==> b i j = (b':K->K->complex) i j)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN REWRITE_TAC[RMATRIX_RESTRICTION_COMPLEX] THEN
    ASM_SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i:K. i IN t <=> i = m \/ i IN s` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[IN_INSERT]; ALL_TAC] THEN
  EXISTS_TAC `b:K->K->complex` THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[rmatrix_triangular];
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:K` THEN
    ASM_CASES_TAC `i:K = m` THENL
     [ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN `Cx x / beta = beta`
       (fun th -> ASM_REWRITE_TAC[th]) THEN
      UNDISCH_TAC `beta * beta = Cx x` THEN
      UNDISCH_TAC `~(beta = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL [`complex_ring`; `t:K->bool`; `t:K->bool`]
    RMATRIX_EQ) THEN
  ASM_REWRITE_TAC[RMATRIX_MUL] THEN
  MAP_EVERY X_GEN_TAC [`i:K`; `j:K`] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `rmatrix_mul complex_ring t t t (rmatrix_adjoint cnj t t b) b i j =
    cnj((b:K->K->complex) m i) * b m j +
    vsum s (\a:K. cnj(b a i) * b a j)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RMATRIX_MUL_COMPONENT; COMPLEX_RING_SUM;
                 COMPLEX_RING_CLAUSES] THEN
    EXPAND_TAC "t" THEN ASM_SIMP_TAC[VSUM_CLAUSES] THEN BINOP_TAC THENL
     [ASM_SIMP_TAC[RMATRIX_ADJOINT_COMPONENT];
      ASM_SMT_TAC[VSUM_EQ; RMATRIX_ADJOINT_COMPONENT]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  ASM_SIMP_TAC[CNJ_DIV] THENL
   [SUBGOAL_THEN `vsum s (\a:K. cnj((b:K->K->complex) a m) * b a m) = Cx(&0)`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[COMPLEX_VEC_0; VSUM_EQ_0; COMPLEX_MUL_RZERO];
      ALL_TAC] THEN
    ASM_SIMP_TAC[CNJ_CX] THEN
    UNDISCH_TAC `beta * beta = Cx x` THEN
    UNDISCH_TAC `~(beta = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    SUBGOAL_THEN `vsum s (\a:K. cnj((b:K->K->complex) a m) * b a j) = Cx(&0)`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[COMPLEX_VEC_0; VSUM_EQ_0; CNJ_CX; COMPLEX_MUL_LZERO];
      ALL_TAC] THEN
    ASM_SIMP_TAC[CNJ_CX] THEN
    UNDISCH_TAC `beta * beta = Cx x` THEN
    UNDISCH_TAC `~(beta = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    SUBGOAL_THEN `vsum s (\a:K. cnj((b:K->K->complex) a i) * b a m) = Cx(&0)`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[COMPLEX_VEC_0; VSUM_EQ_0; COMPLEX_MUL_RZERO];
      ALL_TAC] THEN
    UNDISCH_TAC `beta * beta = Cx x` THEN
    UNDISCH_TAC `~(beta = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    SUBGOAL_THEN
     `vsum s (\a:K. cnj((b:K->K->complex) a i) * b a j) =
      vsum s (\a. cnj((b':K->K->complex) a i) * b' a j)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `beta * beta = Cx x` THEN
    UNDISCH_TAC `~(beta = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD]);;

let RMATRIX_CHOLESKY = prove
 (`!(s:K->bool) ord h.
        FINITE s /\ (!i j. i IN s /\ j IN s /\ ord i = ord j ==> i = j) /\
        rmatrix_posdef s h
        ==> ?b. rmatrix_triangular s ord b /\
                (!i. i IN s ==> real(b i i) /\ &0 < Re(b i i)) /\
                rmatrix_mul complex_ring s s s (rmatrix_adjoint cnj s s b) b =
                h`,
  SUBGOAL_THEN
   `!(ord:K->real) n (s:K->bool).
        FINITE s /\ CARD s = n /\
        (!i j. i IN s /\ j IN s /\ ord i = ord j ==> i = j)
        ==> !h. rmatrix_posdef s h
                ==> ?b. rmatrix_triangular s ord b /\
                        (!i. i IN s ==> real(b i i) /\ &0 < Re(b i i)) /\
                        rmatrix_mul complex_ring s s s
                          (rmatrix_adjoint cnj s s b) b = h`
   (fun th ->
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`ord:K->real`; `CARD(s:K->bool)`; `s:K->bool`] th) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]) THEN
  GEN_TAC THEN INDUCT_TAC THEN X_GEN_TAC `s:K->bool` THEN STRIP_TAC THEN
  X_GEN_TAC `h:K->K->complex` THEN DISCH_TAC THENL
   [SUBGOAL_THEN `s:K->bool = {}` SUBST_ALL_TAC THENL
     [UNDISCH_TAC `CARD(s:K->bool) = 0` THEN ASM_SIMP_TAC[CARD_EQ_0];
      ALL_TAC] THEN
    EXISTS_TAC `h:K->K->complex` THEN
    ASM_SMT_TAC[RMATRIX_POSDEF_IMP_RMATRIX; rmatrix_triangular; RMATRIX_EQ;
      RMATRIX_MUL];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL FINITE_REAL_KEY_MINIMAL) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[CARD_CLAUSES];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:K` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `?s':K->bool.
        FINITE s' /\ CARD s' = n /\ ~(m IN s') /\ s = m INSERT s' /\
        (!i. i IN s' ==> (ord:K->real) m < ord i)`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `s DELETE (m:K)` THEN
    ASM_SMT_TAC[FINITE_DELETE; CARD_DELETE; REAL_LT_LE];
    ALL_TAC] THEN
  UNDISCH_THEN `(s:K->bool) = m INSERT s'` SUBST_ALL_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s':K->bool` o check
   (fun th -> is_forall(concl th) &&
              type_of(fst(dest_forall(concl th))) = `:K->bool`)) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC
   `rmatrix_schur_complement (m:K) s' (h:K->K->complex)`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC RMATRIX_POSDEF_SCHUR_COMPLEMENT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b':K->K->complex` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC RMATRIX_CHOLESKY_STEP THEN
  EXISTS_TAC `b':K->K->complex` THEN ASM_REWRITE_TAC[]);;
