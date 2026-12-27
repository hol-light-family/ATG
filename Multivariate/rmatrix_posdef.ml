(* ========================================================================= *)
(* Positive semidefinite and positive definite hermitian matrices over the   *)
(* complex numbers, with rows and columns indexed by a finite set.           *)
(*                                                                           *)
(* The matrices are those of Library/rmatrix.ml over complex_ring, with the  *)
(* involution cnj: h in rmatrix complex_ring s s, hermitian in the sense     *)
(* rmatrix_hermitian complex_ring cnj s h, with the form                     *)
(*                                                                           *)
(*   rmatrix_form complex_ring cnj s h u v                                   *)
(*     = sum over i, j in s of cnj(u i) h i j v j   (RMATRIX_FORM_COMPLEX).  *)
(*                                                                           *)
(* The index set is a term, so the size can vary inside a statement. The     *)
(* definitions:                                                              *)
(*                                                                           *)
(*   rmatrix_possemidef s h    h is hermitian and the form of v with itself  *)
(*                             is real and >= 0 for all v in                 *)
(*                             rvector complex_ring s                        *)
(*   rmatrix_posdef s h        the same with > 0 for v not zero on s         *)
(*   rmatrix_schur_complement i s h                                          *)
(*                             the matrix h k l - h k i h i l / h i i over   *)
(*                             s, for h over i INSERT s                      *)
(*                                                                           *)
(* For finite s the form depends only on the values of the vectors on s,     *)
(* and the conditions hold for all functions v (RMATRIX_POSSEMIDEF,          *)
(* RMATRIX_POSDEF). Main results, all for finite index sets:                 *)
(*                                                                           *)
(*  - The form: RMATRIX_FORM_CNJ (conjugate symmetry for hermitian h),       *)
(*    RMATRIX_FORM_REAL, RMATRIX_FORM_COMPLEX_BASIS, RMATRIX_GRAM_COMPONENT  *)
(*    (the entries of a Gram matrix adjoint(x) h x are the forms of the      *)
(*    columns of x).                                                         *)
(*  - RMATRIX_POSDEF_DIAGONAL: the diagonal entries of a positive definite   *)
(*    matrix are real and > 0.                                               *)
(*  - Constructions: Gram matrices (RMATRIX_POSSEMIDEF_GRAM, and             *)
(*    RMATRIX_POSDEF_GRAM: for h positive definite, adjoint(x) h x is        *)
(*    positive definite iff x v = 0 only for v = 0); diagonal matrices and   *)
(*    the identity (RMATRIX_POSDEF_DIAGONAL_MATRIX, RMATRIX_POSDEF_1); the   *)
(*    sum of a positive definite and a positive semidefinite matrix          *)
(*    (RMATRIX_POSDEF_ADD); reindexing along an injective map                *)
(*    (RMATRIX_POSDEF_REINDEX).                                              *)
(*  - The Schur complement: RING_DET_SCHUR_COMPLEMENT (the determinant over  *)
(*    i INSERT s is h i i times that of the Schur complement),               *)
(*    RMATRIX_FORM_SCHUR_COMPLEMENT (completing the square),                 *)
(*    RMATRIX_POSDEF_SCHUR_COMPLEMENT (the Schur complement of a positive    *)
(*    definite matrix is positive definite).                                 *)
(*  - Determinants: RING_DET_HERMITIAN_REAL; RING_DET_POSDEF (> 0).          *)
(*                                                                           *)
(* Method. The determinant of a positive definite matrix is treated by       *)
(* induction over the index set, by one step of elimination: for h over      *)
(* i INSERT s with h i i nonzero, row operations and                         *)
(* RING_DET_BLOCK_TRIANGULAR give det h = h i i det(Schur complement), and   *)
(* completing the square gives                                               *)
(*   form of v = h i i |v i + (sum_l h i l v l) / h i i|^2                   *)
(*               + form of v for the Schur complement,                       *)
(* so the Schur complement of a positive definite matrix is positive         *)
(* definite. Reindexed matrices are Gram matrices for the incidence matrix   *)
(* of the map (RMATRIX_GRAM_INCIDENCE).                                      *)
(* ========================================================================= *)
(* Pruned for this repository: 47 of the 100 theorems of this file are kept. *)

needs "Library/products.ml";;
needs "Library/rmatrix.ml";;
needs "Multivariate/complex_ring.ml";;

prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Complex matrices, vectors, hermitian matrices and the form in the         *)
(* notation of the complex numbers.                                          *)
(* ------------------------------------------------------------------------- *)

let RVECTOR_RESTRICTION_COMPLEX = prove
 (`!(s:K->bool) v. RESTRICTION s v IN rvector complex_ring s`,
  REWRITE_TAC[RVECTOR_RESTRICTION; COMPLEX_RING_CLAUSES; IN_UNIV]);;

let RMATRIX_RESTRICTION_COMPLEX = prove
 (`!(s:K->bool) (t:L->bool) f.
        RESTRICTION s (\i. RESTRICTION t (\j. f i j))
        IN rmatrix complex_ring s t`,
  REWRITE_TAC[RMATRIX_RESTRICTION; COMPLEX_RING_CLAUSES; IN_UNIV]);;

let RING_INVOLUTION_CNJ = prove
 (`ring_involution complex_ring cnj`,
  REWRITE_TAC[ring_involution; RING_HOMOMORPHISM_CNJ; CNJ_CNJ]);;

let RMATRIX_HERMITIAN_COMPLEX = prove
 (`!(s:K->bool) h.
        rmatrix_hermitian complex_ring cnj s h <=>
        h IN rmatrix complex_ring s s /\
        !i j. i IN s /\ j IN s ==> cnj(h i j) = h j i`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [MESON_TAC[RMATRIX_HERMITIAN_IMP_RMATRIX; RMATRIX_HERMITIAN_COMPONENT];
    STRIP_TAC THEN ASM_REWRITE_TAC[rmatrix_hermitian] THEN
    MATCH_MP_TAC RMATRIX_EQ THEN
    MAP_EVERY EXISTS_TAC
     [`complex_ring`; `s:K->bool`; `s:K->bool`] THEN
    ASM_SIMP_TAC[RMATRIX_ADJOINT; COMPLEX_RING_CLAUSES; IN_UNIV;
                 RMATRIX_ADJOINT_COMPONENT]]);;

let RMATRIX_FORM_RESTRICTION = prove
 (`!(r:A ring) c (s:K->bool) h u v.
        rmatrix_form r c s h (RESTRICTION s u) (RESTRICTION s v) =
        rmatrix_form r c s h u v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rmatrix_form] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN ASM_SMT_TAC[RESTRICTION; RING_SUM_EQ]);;

let RMATRIX_FORM_COMPLEX = prove
 (`!(s:K->bool) h u v.
        FINITE s
        ==> rmatrix_form complex_ring cnj s h u v =
            vsum s (\i. vsum s (\j. cnj(u i) * h i j * v j))`,
  SIMP_TAC[rmatrix_form; COMPLEX_RING_SUM; COMPLEX_RING_CLAUSES;
           VSUM_COMPLEX_LMUL]);;

let RMATRIX_GRAM_COMPONENT = prove
 (`!(r:A ring) c (s:K->bool) (t:L->bool) h x p q.
        p IN t /\ q IN t
        ==> rmatrix_gram r c s t h x p q =
            rmatrix_form r c s h (\i. x i p) (\i. x i q)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[rmatrix_gram; rmatrix_form; RMATRIX_MUL_COMPONENT] THEN
  ASM_SMT_TAC[RING_SUM_EQ; RMATRIX_ADJOINT_COMPONENT]);;

let RMATRIX_FORM_CNJ = prove
 (`!(s:K->bool) h u v.
        FINITE s /\ rmatrix_hermitian complex_ring cnj s h
        ==> cnj(rmatrix_form complex_ring cnj s h u v) =
            rmatrix_form complex_ring cnj s h v u`,
  REWRITE_TAC[RMATRIX_HERMITIAN_COMPLEX] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RMATRIX_FORM_COMPLEX; CNJ_VSUM; CNJ_MUL; CNJ_CNJ] THEN
  GEN_REWRITE_TAC RAND_CONV [MATCH_MP VSUM_SWAP
   (CONJ (ASSUME `FINITE(s:K->bool)`) (ASSUME `FINITE(s:K->bool)`))] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:K` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING);;

let RMATRIX_FORM_REAL = prove
 (`!(s:K->bool) h v.
        FINITE s /\ rmatrix_hermitian complex_ring cnj s h
        ==> real(rmatrix_form complex_ring cnj s h v v)`,
  SIMP_TAC[REAL_CNJ; RMATRIX_FORM_CNJ]);;

let COMPLEX_DELTA_MUL = prove
 (`(!p z. (if p then Cx(&1) else Cx(&0)) * z = if p then z else Cx(&0)) /\
   (!p z. z * (if p then Cx(&1) else Cx(&0)) = if p then z else Cx(&0)) /\
   (!p. cnj(if p then Cx(&1) else Cx(&0)) =
        if p then Cx(&1) else Cx(&0))`,
  ASM_SMT_TAC[CNJ_CX; COMPLEX_MUL_LID; COMPLEX_MUL_RID; COMPLEX_MUL_LZERO;
    COMPLEX_MUL_RZERO]);;

let VSUM_COMPLEX_DELTA = prove
 (`!(s:K->bool) a (f:K->complex).
        vsum s (\x. if x = a then f x else Cx(&0)) =
        if a IN s then f a else Cx(&0)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `(\x:K. if x = a then (f:K->complex) x else Cx(&0)) =
    (\x. if x = a then f a else vec 0)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[COMPLEX_VEC_0];
    REWRITE_TAC[VSUM_DELTA; COMPLEX_VEC_0]]);;

let RMATRIX_FORM_COMPLEX_BASIS_LEFT = prove
 (`!(s:K->bool) h i v.
        FINITE s /\ i IN s
        ==> rmatrix_form complex_ring cnj s h
              (\k. if k = i then Cx(&1) else Cx(&0)) v =
            vsum s (\j. h i j * v j)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RMATRIX_FORM_COMPLEX] THEN
  REWRITE_TAC[COMPLEX_DELTA_MUL] THEN
  SUBGOAL_THEN
   `!k:K. vsum s (\j. if k = i then (h:K->K->complex) k j * v j
                     else Cx(&0)) =
          if k = i then vsum s (\j. h k j * v j) else Cx(&0)`
   (fun th -> REWRITE_TAC[th])
  THENL
   [GEN_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0];
    ASM_REWRITE_TAC[VSUM_COMPLEX_DELTA]]);;

let RMATRIX_FORM_COMPLEX_BASIS = prove
 (`!(s:K->bool) h i j.
        FINITE s /\ i IN s /\ j IN s
        ==> rmatrix_form complex_ring cnj s h
              (\k. if k = i then Cx(&1) else Cx(&0))
              (\k. if k = j then Cx(&1) else Cx(&0)) = h i j`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RMATRIX_FORM_COMPLEX_BASIS_LEFT] THEN
  ASM_REWRITE_TAC[COMPLEX_DELTA_MUL; VSUM_COMPLEX_DELTA]);;

(* ------------------------------------------------------------------------- *)
(* Positive semidefinite and positive definite matrices.                     *)
(* ------------------------------------------------------------------------- *)

let rmatrix_possemidef = new_definition
 `rmatrix_possemidef (s:K->bool) (h:K->K->complex) <=>
        rmatrix_hermitian complex_ring cnj s h /\
        !v. v IN rvector complex_ring s
            ==> real(rmatrix_form complex_ring cnj s h v v) /\
                &0 <= Re(rmatrix_form complex_ring cnj s h v v)`;;

let rmatrix_posdef = new_definition
 `rmatrix_posdef (s:K->bool) (h:K->K->complex) <=>
        rmatrix_hermitian complex_ring cnj s h /\
        !v. v IN rvector complex_ring s /\ (?i. i IN s /\ ~(v i = Cx(&0)))
            ==> real(rmatrix_form complex_ring cnj s h v v) /\
                &0 < Re(rmatrix_form complex_ring cnj s h v v)`;;

let RMATRIX_POSSEMIDEF = prove
 (`!(s:K->bool) h.
        FINITE s
        ==> (rmatrix_possemidef s h <=>
             rmatrix_hermitian complex_ring cnj s h /\
             !v. &0 <= Re(rmatrix_form complex_ring cnj s h v v))`,
  ASM_SMT_TAC[rmatrix_possemidef; RMATRIX_FORM_REAL;
    RVECTOR_RESTRICTION_COMPLEX; RMATRIX_FORM_RESTRICTION]);;

let RMATRIX_POSDEF = prove
 (`!(s:K->bool) h.
        FINITE s
        ==> (rmatrix_posdef s h <=>
             rmatrix_hermitian complex_ring cnj s h /\
             !v. (?i. i IN s /\ ~(v i = Cx(&0)))
                 ==> &0 < Re(rmatrix_form complex_ring cnj s h v v))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rmatrix_posdef] THEN
  ASM_CASES_TAC `rmatrix_hermitian complex_ring cnj (s:K->bool) h` THEN
  ASM_SIMP_TAC[RMATRIX_FORM_REAL] THEN EQ_TAC THENL
   [DISCH_TAC THEN X_GEN_TAC `v:K->complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `RESTRICTION s (v:K->complex)`) THEN
    REWRITE_TAC[RVECTOR_RESTRICTION_COMPLEX; RMATRIX_FORM_RESTRICTION] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `i:K` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `i:K` THEN ASM_REWRITE_TAC[RESTRICTION];
    SIMP_TAC[]]);;

let RMATRIX_POSDEF_IMP_HERMITIAN = prove
 (`!(s:K->bool) h.
        rmatrix_posdef s h ==> rmatrix_hermitian complex_ring cnj s h`,
  SIMP_TAC[rmatrix_posdef]);;

let RMATRIX_POSSEMIDEF_IMP_RMATRIX = prove
 (`!(s:K->bool) h.
        rmatrix_possemidef s h ==> h IN rmatrix complex_ring s s`,
  SIMP_TAC[rmatrix_possemidef; rmatrix_hermitian]);;

let RMATRIX_POSDEF_IMP_RMATRIX = prove
 (`!(s:K->bool) h.
        rmatrix_posdef s h ==> h IN rmatrix complex_ring s s`,
  SIMP_TAC[rmatrix_posdef; rmatrix_hermitian]);;

let RMATRIX_FORM_COMPLEX_ALT = prove
 (`!(s:K->bool) h u v.
        FINITE s
        ==> rmatrix_form complex_ring cnj s h u v =
            vsum s (\i. cnj(u i) * vsum s (\j. h i j * v j))`,
  SIMP_TAC[rmatrix_form; COMPLEX_RING_SUM; COMPLEX_RING_CLAUSES]);;

let RMATRIX_FORM_EQ_0 = prove
 (`!(s:K->bool) h u v.
        FINITE s /\
        ((!i. i IN s ==> u i = Cx(&0)) \/
         (!i. i IN s ==> vsum s (\j. h i j * v j) = Cx(&0)))
        ==> rmatrix_form complex_ring cnj s h u v = Cx(&0)`,
  ASM_SMT_TAC[RMATRIX_FORM_COMPLEX_ALT; COMPLEX_VEC_0; VSUM_EQ_0; CNJ_CX;
    COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO]);;

let RMATRIX_POSDEF_IMP_POSSEMIDEF = prove
 (`!(s:K->bool) h.
        FINITE s /\ rmatrix_posdef s h ==> rmatrix_possemidef s h`,
  ASM_SMT_TAC[RMATRIX_POSSEMIDEF; RMATRIX_POSDEF; RMATRIX_FORM_EQ_0; RE_CX]);;

let RMATRIX_POSSEMIDEF_FORM = prove
 (`!(s:K->bool) h v.
        FINITE s /\ rmatrix_possemidef s h
        ==> real(rmatrix_form complex_ring cnj s h v v) /\
            &0 <= Re(rmatrix_form complex_ring cnj s h v v)`,
  ASM_SMT_TAC[RMATRIX_POSSEMIDEF; RMATRIX_FORM_REAL]);;

let RMATRIX_POSDEF_FORM = prove
 (`!(s:K->bool) h v.
        FINITE s /\ rmatrix_posdef s h /\ (?i. i IN s /\ ~(v i = Cx(&0)))
        ==> real(rmatrix_form complex_ring cnj s h v v) /\
            &0 < Re(rmatrix_form complex_ring cnj s h v v)`,
  ASM_SMT_TAC[RMATRIX_POSDEF; RMATRIX_FORM_REAL]);;

(* ------------------------------------------------------------------------- *)
(* The diagonal entries of a positive definite matrix.                       *)
(* ------------------------------------------------------------------------- *)

let RMATRIX_POSDEF_DIAGONAL = prove
 (`!(s:K->bool) h i.
        FINITE s /\ rmatrix_posdef s h /\ i IN s
        ==> real(h i i) /\ &0 < Re(h i i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`s:K->bool`; `h:K->K->complex`;
                 `\k:K. if k = i then Cx(&1) else Cx(&0)`]
        RMATRIX_POSDEF_FORM) THEN
  ASM_SIMP_TAC[RMATRIX_FORM_COMPLEX_BASIS] THEN
  DISCH_THEN MATCH_MP_TAC THEN EXISTS_TAC `i:K` THEN
  ASM_REWRITE_TAC[CX_INJ] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Gram matrices.                                                            *)
(* ------------------------------------------------------------------------- *)

let RMATRIX_POSSEMIDEF_GRAM = prove
 (`!(s:K->bool) (t:L->bool) h x.
        FINITE s /\ FINITE t /\ rmatrix_possemidef s h /\
        x IN rmatrix complex_ring s t
        ==> rmatrix_possemidef t (rmatrix_gram complex_ring cnj s t h x)`,
  ASM_SMT_TAC[rmatrix_possemidef; RMATRIX_HERMITIAN_GRAM; RING_INVOLUTION_CNJ;
    RMATRIX_FORM_APPLY;
    RING_HOMOMORPHISM_CNJ; RMATRIX_POSSEMIDEF_IMP_RMATRIX;
    RMATRIX_POSSEMIDEF_FORM]);;

let RMATRIX_POSDEF_GRAM = prove
 (`!(s:K->bool) (t:L->bool) h x.
        FINITE s /\ FINITE t /\ rmatrix_posdef s h /\
        x IN rmatrix complex_ring s t
        ==> (rmatrix_posdef t (rmatrix_gram complex_ring cnj s t h x) <=>
             !v. v IN rvector complex_ring t /\
                 (!i. i IN s
                      ==> rmatrix_apply complex_ring s t x v i = Cx(&0))
                 ==> !k. k IN t ==> v k = Cx(&0))`,
  ASM_SMT_TAC[RMATRIX_FORM_APPLY; RING_HOMOMORPHISM_CNJ;
    RMATRIX_POSDEF_IMP_RMATRIX; RMATRIX_HERMITIAN_GRAM; RING_INVOLUTION_CNJ;
    rmatrix_posdef; RMATRIX_FORM_EQ_0; RE_CX; RMATRIX_POSDEF_FORM]);;

(* ------------------------------------------------------------------------- *)
(* Diagonal matrices, the identity and sums.                                 *)
(* ------------------------------------------------------------------------- *)

let RMATRIX_FORM_DIAGONAL = prove
 (`!(s:K->bool) d u v.
        FINITE s
        ==> rmatrix_form complex_ring cnj s (rmatrix_diagonal complex_ring s d)
                         u v =
            vsum s (\i. cnj(u i) * d i * v i)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RMATRIX_FORM_COMPLEX_ALT] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN AP_TERM_TAC THEN
  TRANS_TAC EQ_TRANS
   `vsum s (\j:K. if j = i then (d:K->complex) i * v j else Cx(&0))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[VSUM_EQ; RMATRIX_DIAGONAL_COMPONENT; COMPLEX_RING_CLAUSES;
     COMPLEX_MUL_LZERO];
    ASM_REWRITE_TAC[VSUM_COMPLEX_DELTA]]);;

let RMATRIX_POSDEF_DIAGONAL_MATRIX = prove
 (`!(s:K->bool) d.
        FINITE s
        ==> (rmatrix_posdef s
               (rmatrix_diagonal complex_ring s (\i. Cx(d i))) <=>
             !i. i IN s ==> &0 < d i)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [ASM_SMT_TAC[RMATRIX_POSDEF_DIAGONAL; RMATRIX_DIAGONAL_COMPONENT; RE_CX];
    DISCH_TAC THEN ASM_SIMP_TAC[RMATRIX_POSDEF] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RMATRIX_HERMITIAN_DIAGONAL; RING_HOMOMORPHISM_CNJ;
       COMPLEX_RING_CLAUSES; CNJ_CX];
      X_GEN_TAC `v:K->complex` THEN
      DISCH_THEN(X_CHOOSE_THEN `k:K` STRIP_ASSUME_TAC) THEN
      ASM_SIMP_TAC[RMATRIX_FORM_DIAGONAL; RE_VSUM] THEN
      MATCH_MP_TAC SUM_POS_LT THEN ASM_REWRITE_TAC[] THEN
      ONCE_REWRITE_TAC[COMPLEX_RING
       `cnj z * Cx x * z = Cx x * (z * cnj z)`] THEN
      REWRITE_TAC[GSYM COMPLEX_NORM_POW_2; GSYM CX_POW; GSYM CX_MUL;
                  RE_CX] THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_POW_2];
        EXISTS_TAC `k:K` THEN ASM_SMT_TAC[REAL_LT_MUL; COMPLEX_NORM_NZ]]]]);;

let RMATRIX_POSDEF_1 = prove
 (`!s:K->bool. FINITE s ==> rmatrix_posdef s (rmatrix_1 complex_ring s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `rmatrix_1 complex_ring (s:K->bool) =
    rmatrix_diagonal complex_ring s (\i. Cx((\i. &1) i))`
  SUBST1_TAC THENL
   [REWRITE_TAC[rmatrix_1; rmatrix_diagonal; COMPLEX_RING_CLAUSES];
    ASM_SIMP_TAC[RMATRIX_POSDEF_DIAGONAL_MATRIX; REAL_LT_01]]);;

let RMATRIX_FORM_MATRIX_ADD = prove
 (`!(s:K->bool) h k u v.
        FINITE s
        ==> rmatrix_form complex_ring cnj s (rmatrix_add complex_ring s s h k)
                         u v =
            rmatrix_form complex_ring cnj s h u v +
            rmatrix_form complex_ring cnj s k u v`,
  SIMP_TAC[RMATRIX_FORM_COMPLEX; GSYM VSUM_ADD] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `i:K` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:K` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RMATRIX_ADD_COMPONENT; COMPLEX_RING_CLAUSES] THEN
  CONV_TAC COMPLEX_RING);;

let RMATRIX_HERMITIAN_COMPLEX_ADD = prove
 (`!(s:K->bool) h k.
        rmatrix_hermitian complex_ring cnj s h /\
        rmatrix_hermitian complex_ring cnj s k
        ==> rmatrix_hermitian complex_ring cnj s
              (rmatrix_add complex_ring s s h k)`,
  REWRITE_TAC[RMATRIX_HERMITIAN_COMPLEX] THEN
  SIMP_TAC[RMATRIX_ADD; RMATRIX_ADD_COMPONENT; COMPLEX_RING_CLAUSES;
           CNJ_ADD]);;

let RMATRIX_POSDEF_ADD = prove
 (`!(s:K->bool) h k.
        FINITE s /\ rmatrix_posdef s h /\ rmatrix_possemidef s k
        ==> rmatrix_posdef s (rmatrix_add complex_ring s s h k)`,
  ASM_SMT_TAC[RMATRIX_POSSEMIDEF; RMATRIX_POSDEF;
    RMATRIX_HERMITIAN_COMPLEX_ADD; RMATRIX_FORM_MATRIX_ADD; RE_ADD]);;

(* ------------------------------------------------------------------------- *)
(* Reindexing. The matrix h (f p) (f q) is the Gram matrix of h and the      *)
(* incidence matrix of f.                                                    *)
(* ------------------------------------------------------------------------- *)

let RMATRIX_GRAM_INCIDENCE = prove
 (`!(s:K->bool) (u:P->bool) (f:P->K) h.
        FINITE s /\ IMAGE f u SUBSET s
        ==> rmatrix_gram complex_ring cnj s u h
              (RESTRICTION s (\i. RESTRICTION u
                 (\p. if i = f p then Cx(&1) else Cx(&0)))) =
            rmatrix_reindex f f u u h`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `x = RESTRICTION (s:K->bool) (\i. RESTRICTION (u:P->bool)
            (\p. if i = f p then Cx(&1) else Cx(&0)))` THEN
  SUBGOAL_THEN
   `!i p. i IN s /\ p IN u
          ==> (x:K->P->complex) i p = if i = f p then Cx(&1) else Cx(&0)`
  ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN SIMP_TAC[RMATRIX_RESTRICTION_COMPONENT];
    ALL_TAC] THEN
  MATCH_MP_TAC RMATRIX_EQ THEN
  MAP_EVERY EXISTS_TAC [`complex_ring`; `u:P->bool`; `u:P->bool`] THEN
  REWRITE_TAC[RMATRIX_GRAM] THEN CONJ_TAC THENL
   [REWRITE_TAC[rmatrix_reindex; RMATRIX_RESTRICTION_COMPLEX];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:P`; `q:P`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RMATRIX_GRAM_COMPONENT; RMATRIX_REINDEX_COMPONENT;
               RMATRIX_FORM_COMPLEX_ALT] THEN
  SUBGOAL_THEN `(f:P->K) p IN s /\ f q IN s` STRIP_ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i:K. vsum s (\j. (h:K->K->complex) i j * (x:K->P->complex) j q) =
          h i (f q)`
   (fun th -> REWRITE_TAC[th])
  THENL
   [GEN_TAC THEN TRANS_TAC EQ_TRANS
     `vsum s (\j:K. if j = f(q:P) then (h:K->K->complex) i j
                   else Cx(&0))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[VSUM_EQ; COMPLEX_DELTA_MUL];
      ASM_REWRITE_TAC[VSUM_COMPLEX_DELTA]];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `vsum s (\i:K. if i = f(p:P) then (h:K->K->complex) i (f(q:P))
                 else Cx(&0))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[VSUM_EQ; COMPLEX_DELTA_MUL];
    ASM_REWRITE_TAC[VSUM_COMPLEX_DELTA]]);;

let RMATRIX_POSDEF_REINDEX = prove
 (`!(s:K->bool) (u:P->bool) (f:P->K) h.
        FINITE s /\ IMAGE f u SUBSET s /\
        (!p q. p IN u /\ q IN u /\ f p = f q ==> p = q) /\
        rmatrix_posdef s h
        ==> rmatrix_posdef u (rmatrix_reindex f f u u h)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(u:P->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_IMAGE_INJ_EQ; FINITE_SUBSET];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RMATRIX_GRAM_INCIDENCE] THEN
  ABBREV_TAC
   `x = RESTRICTION (s:K->bool) (\i. RESTRICTION (u:P->bool)
            (\p. if i = f p then Cx(&1) else Cx(&0)))` THEN
  SUBGOAL_THEN
   `!i p. i IN s /\ p IN u
          ==> (x:K->P->complex) i p = if i = f p then Cx(&1) else Cx(&0)`
  ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN SIMP_TAC[RMATRIX_RESTRICTION_COMPONENT];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:K->P->complex) IN rmatrix complex_ring s u`
  ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN REWRITE_TAC[RMATRIX_RESTRICTION_COMPLEX];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RMATRIX_POSDEF_GRAM] THEN
  X_GEN_TAC `v:P->complex` THEN STRIP_TAC THEN
  X_GEN_TAC `k:P` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(f:P->K) k IN s` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(f:P->K) k`) THEN
  ASM_SIMP_TAC[RMATRIX_APPLY_COMPONENT; COMPLEX_RING_SUM;
               COMPLEX_RING_CLAUSES] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SMT_TAC[VSUM_COMPLEX_DELTA; VSUM_EQ; COMPLEX_DELTA_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The determinant of a hermitian matrix is real.                            *)
(* ------------------------------------------------------------------------- *)

let RING_DET_HERMITIAN_REAL = prove
 (`!(s:K->bool) h.
        FINITE s /\ rmatrix_hermitian complex_ring cnj s h
        ==> real(ring_det complex_ring s h)`,
  ASM_SMT_TAC[rmatrix_hermitian; REAL_CNJ; RING_DET_RMATRIX_ADJOINT;
    RING_HOMOMORPHISM_CNJ]);;

(* ------------------------------------------------------------------------- *)
(* The Schur complement of the entry h i i in a matrix over i INSERT s.      *)
(* ------------------------------------------------------------------------- *)

let rmatrix_schur_complement = new_definition
 `rmatrix_schur_complement (i:K) (s:K->bool) (h:K->K->complex) =
        RESTRICTION s (\k. RESTRICTION s
          (\l. h k l - h k i * h i l / h i i))`;;

let RMATRIX_SCHUR_COMPLEMENT = prove
 (`!(s:K->bool) i h.
        rmatrix_schur_complement i s h IN rmatrix complex_ring s s`,
  REWRITE_TAC[rmatrix_schur_complement; RMATRIX_RESTRICTION_COMPLEX]);;

let RMATRIX_SCHUR_COMPLEMENT_COMPONENT = prove
 (`!(s:K->bool) i h k l.
        k IN s /\ l IN s
        ==> rmatrix_schur_complement i s h k l =
            h k l - h k i * h i l / h i i`,
  SIMP_TAC[rmatrix_schur_complement; RMATRIX_RESTRICTION_COMPONENT]);;

let RMATRIX_HERMITIAN_SCHUR_COMPLEMENT = prove
 (`!(s:K->bool) i h.
        rmatrix_hermitian complex_ring cnj (i INSERT s) h
        ==> rmatrix_hermitian complex_ring cnj s
              (rmatrix_schur_complement i s h)`,
  REWRITE_TAC[RMATRIX_HERMITIAN_COMPLEX; RMATRIX_SCHUR_COMPLEMENT] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RMATRIX_SCHUR_COMPLEMENT_COMPONENT; CNJ_SUB; CNJ_MUL;
               CNJ_DIV; IN_INSERT] THEN
  REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING);;

let RING_DET_SCHUR_COMPLEMENT = prove
 (`!(s:K->bool) i h.
        FINITE s /\ ~(i IN s) /\ ~(h i i = Cx(&0))
        ==> ring_det complex_ring (i INSERT s) h =
            h i i *
            ring_det complex_ring s (rmatrix_schur_complement i s h)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`complex_ring`; `(i:K) INSERT s`; `h:K->K->complex`; `i:K`;
    `\k:K. --((h:K->K->complex) k i / h i i)`; `s:K->bool`]
   RING_DET_ROW_OPERATIONS_FIXED) THEN
  ASM_REWRITE_TAC[FINITE_INSERT; IN_INSERT; COMPLEX_RING_CLAUSES;
                  IN_UNIV] THEN
  ANTS_TAC THENL [SET_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  SUBGOAL_THEN `(i:K) INSERT s = s UNION {i}` SUBST1_TAC THENL
   [SET_TAC[]; ALL_TAC] THEN
  W(fun (_,w) ->
      MP_TAC(ISPECL [`complex_ring`; `s:K->bool`; `{i:K}`; rand(lhand w)]
                RING_DET_BLOCK_TRIANGULAR)) THEN
  ASM_REWRITE_TAC[FINITE_SING; COMPLEX_RING_CLAUSES; IN_UNIV; IN_SING] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~((h:K->K->complex) i i = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD;
    DISCH_THEN SUBST1_TAC] THEN
  SIMP_TAC[RING_DET_SING; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC LAND_CONV [COMPLEX_MUL_SYM] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC RING_DET_EQ THEN
  SIMP_TAC[RMATRIX_SCHUR_COMPLEMENT_COMPONENT] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[complex_div] THEN
  CONV_TAC COMPLEX_RING);;

let RMATRIX_FORM_EQ = prove
 (`!(r:A ring) c (s:K->bool) h u u' v v'.
        (!k. k IN s ==> u k = u' k) /\ (!k. k IN s ==> v k = v' k)
        ==> rmatrix_form r c s h u v = rmatrix_form r c s h u' v'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rmatrix_form] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN ASM_SMT_TAC[RING_SUM_EQ]);;

let RMATRIX_FORM_SCHUR_COMPLEMENT = prove
 (`!(s:K->bool) i h v.
        FINITE s /\ ~(i IN s) /\
        rmatrix_hermitian complex_ring cnj (i INSERT s) h /\
        ~(h i i = Cx(&0))
        ==> rmatrix_form complex_ring cnj (i INSERT s) h v v =
            h i i *
            cnj(v i + vsum s (\l. h i l * v l) / h i i) *
            (v i + vsum s (\l. h i l * v l) / h i i) +
            rmatrix_form complex_ring cnj s
              (rmatrix_schur_complement i s h) v v`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [RMATRIX_HERMITIAN_COMPLEX]) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  ASM_SIMP_TAC[RMATRIX_FORM_COMPLEX_ALT; FINITE_INSERT; VSUM_CLAUSES] THEN
  SUBGOAL_THEN
   `vsum s (\k:K. cnj(v k) *
                  ((h:K->K->complex) k i * v i +
                   vsum s (\l. h k l * v l))) =
    vsum s (\k. cnj(v k) * h k i) * v i +
    vsum s (\k. cnj(v k) * vsum s (\l. h k l * v l))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; GSYM VSUM_ADD] THEN
    MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `vsum s (\k:K. cnj(v k) *
                  vsum s (\l. rmatrix_schur_complement i s
                                (h:K->K->complex) k l * v l)) =
    vsum s (\k. cnj(v k) * vsum s (\l. h k l * v l)) -
    (vsum s (\k. cnj(v k) * h k i) * inv(h i i)) *
    vsum s (\l. h i l * v l)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; GSYM VSUM_SUB] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `k:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `vsum s (\l:K. rmatrix_schur_complement i s (h:K->K->complex) k l *
                    v l) =
      vsum s (\l. h k l * v l) -
      (h k i * inv(h i i)) * vsum s (\l. h i l * v l)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_SUB] THEN
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `l:K` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RMATRIX_SCHUR_COMPLEMENT_COMPONENT] THEN
      REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING;
      CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `vsum s (\k:K. cnj(v k) * (h:K->K->complex) k i) =
    cnj(vsum s (\l. h i l * v l))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[CNJ_VSUM; CNJ_MUL] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `k:K` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[IN_INSERT] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `cnj((h:K->K->complex) i i) = h i i` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[IN_INSERT]; ALL_TAC] THEN
  ASM_REWRITE_TAC[CNJ_ADD; CNJ_DIV] THEN
  SPEC_TAC(`vsum s (\k:K. cnj(v k) *
                          vsum s (\l. (h:K->K->complex) k l * v l))`,
           `Q:complex`) THEN
  SPEC_TAC(`vsum s (\l:K. (h:K->K->complex) i l * v l)`,`B:complex`) THEN
  UNDISCH_TAC `~((h:K->K->complex) i i = Cx(&0))` THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The Schur complement of a positive definite matrix.                       *)
(* ------------------------------------------------------------------------- *)

let RMATRIX_FORM_SCHUR_COMPLEMENT_EXTEND = prove
 (`!(s:K->bool) i h w.
        FINITE s /\ ~(i IN s) /\
        rmatrix_hermitian complex_ring cnj (i INSERT s) h /\
        ~(h i i = Cx(&0))
        ==> rmatrix_form complex_ring cnj (i INSERT s) h
              (\k. if k = i then --(vsum s (\l. h i l * w l) / h i i)
                   else w k)
              (\k. if k = i then --(vsum s (\l. h i l * w l) / h i i)
                   else w k) =
            rmatrix_form complex_ring cnj s
              (rmatrix_schur_complement i s h) w w`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `v = \k:K. if k = i
              then --(vsum s (\l. (h:K->K->complex) i l * w l) / h i i)
              else w k` THEN
  ASM_SIMP_TAC[RMATRIX_FORM_SCHUR_COMPLEMENT] THEN
  SUBGOAL_THEN `!k:K. k IN s ==> (v:K->complex) k = w k` ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `vsum s (\l:K. (h:K->K->complex) i l * v l) = vsum s (\l. h i l * w l)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[COMPLEX_ADD_LINV; COMPLEX_MUL_RZERO; COMPLEX_ADD_LID;
    RMATRIX_FORM_EQ]);;

let RMATRIX_POSDEF_SCHUR_COMPLEMENT = prove
 (`!(s:K->bool) i h.
        FINITE s /\ ~(i IN s) /\ rmatrix_posdef (i INSERT s) h
        ==> rmatrix_posdef s (rmatrix_schur_complement i s h)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RMATRIX_POSDEF_IMP_HERMITIAN) THEN
  SUBGOAL_THEN `~((h:K->K->complex) i i = Cx(&0))` ASSUME_TAC THENL
   [ASM_SMT_TAC[RMATRIX_POSDEF_DIAGONAL; FINITE_INSERT; RE_CX];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RMATRIX_POSDEF; RMATRIX_HERMITIAN_SCHUR_COMPLEMENT] THEN
  X_GEN_TAC `w:K->complex` THEN
  DISCH_THEN(X_CHOOSE_THEN `k:K` STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[GSYM RMATRIX_FORM_SCHUR_COMPLEMENT_EXTEND] THEN
  W(fun (_,w) -> MP_TAC(ISPECL
     [`(i:K) INSERT s`; `h:K->K->complex`; rand(rand(rand w))]
     RMATRIX_POSDEF_FORM)) THEN
  ASM_REWRITE_TAC[FINITE_INSERT] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  EXISTS_TAC `k:K` THEN ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The determinant of a positive definite matrix.                            *)
(* ------------------------------------------------------------------------- *)

let RING_DET_POSDEF = prove
 (`!(s:K->bool) h.
        FINITE s /\ rmatrix_posdef s h
        ==> real(ring_det complex_ring s h) /\
            &0 < Re(ring_det complex_ring s h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_DET_HERMITIAN_REAL; RMATRIX_POSDEF_IMP_HERMITIAN] THEN
  POP_ASSUM MP_TAC THEN SPEC_TAC(`h:K->K->complex`,`h:K->K->complex`) THEN
  POP_ASSUM MP_TAC THEN SPEC_TAC(`s:K->bool`,`s:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SMT_TAC[RING_DET_EMPTY; COMPLEX_RING_CLAUSES; RE_CX;
    RMATRIX_POSDEF_DIAGONAL; FINITE_INSERT; RING_DET_SCHUR_COMPLEMENT; REAL;
    RE_MUL_CX; REAL_LT_MUL; RMATRIX_POSDEF_SCHUR_COMPLEMENT]);;
