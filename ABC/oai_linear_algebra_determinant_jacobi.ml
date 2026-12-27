(* ========================================================================= *)
(* Derivations and determinants: a derivation D of a ring kills 0, 1 and     *)
(* signs, commutes with finite sums, satisfies the Leibniz rule for finite   *)
(* products, and D applied to the determinant of a square matrix A is the    *)
(* sum over the rows k of the determinants of A with the row k               *)
(* differentiated (OAI_LINEAR_ALGEBRA_DETERMINANT_JACOBI_DERIV_DET).         *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The matrix is a matrix of Library/rmatrix.ml over a finite index set s; *)
(*   the determinant is ring_det. Only the entries of a on s matter: the     *)
(*   hypothesis is that they lie in the carrier (a IN rmatrix r s s implies  *)
(*   it).                                                                    *)
(* - The derivation is a function d:A->A on the ring r that maps the carrier *)
(*   into itself, is additive and satisfies the Leibniz rule                 *)
(*   d(x y) = x d(y) + y d(x). Linearity over a base ring is not needed: the *)
(*   statements hold for every such d.                                       *)
(* Priority: prioritize_real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 5 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Library/rmatrix.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* A derivation kills 0, 1 and signs; its action on finite sums, finite    *)
(* products and determinants (row by row).                                 *)

let OAI_LINEAR_ALGEBRA_DETERMINANT_JACOBI_DERIV_CONST = prove
 (`!(r:A ring) (d:A->A).
        (!x. x IN ring_carrier r ==> d x IN ring_carrier r) /\
        (!x y. x IN ring_carrier r /\ y IN ring_carrier r
               ==> d(ring_add r x y) = ring_add r (d x) (d y)) /\
        (!x y. x IN ring_carrier r /\ y IN ring_carrier r
               ==> d(ring_mul r x y) =
                   ring_add r (ring_mul r x (d y)) (ring_mul r y (d x)))
        ==> d(ring_0 r) = ring_0 r /\ d(ring_1 r) = ring_0 r /\
            !p:K->K. d(ring_sign r p) = ring_0 r`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "car")
   (CONJUNCTS_THEN2 (LABEL_TAC "add") (LABEL_TAC "mul"))) THEN
  SUBGOAL_THEN `d(ring_0 r) = ring_0 (r:A ring)` ASSUME_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP]
     (RING_RULE `ring_add (r:A ring) x x = x ==> x = ring_0 r`)) THEN
    ASM_SMT_TAC[RING_0; RING_ADD_LZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `d(ring_1 r) = ring_0 (r:A ring)` ASSUME_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP]
     (RING_RULE `ring_add (r:A ring) x x = x ==> x = ring_0 r`)) THEN
    ASM_SMT_TAC[RING_1; RING_MUL_LID];
    ALL_TAC] THEN
  ASM_SMT_TAC[ring_sign; RING_1; RING_NEG; RING_ADD_RNEG; RING_ADD_LZERO]);;

let OAI_LINEAR_ALGEBRA_DETERMINANT_JACOBI_DERIV_SUM = prove
 (`!(r:A ring) (d:A->A) (k:B->bool) g.
        (!x. x IN ring_carrier r ==> d x IN ring_carrier r) /\
        (!x y. x IN ring_carrier r /\ y IN ring_carrier r
               ==> d(ring_add r x y) = ring_add r (d x) (d y)) /\
        (!x y. x IN ring_carrier r /\ y IN ring_carrier r
               ==> d(ring_mul r x y) =
                   ring_add r (ring_mul r x (d y)) (ring_mul r y (d x))) /\
        FINITE k /\ (!x. x IN k ==> g x IN ring_carrier r)
        ==> d(ring_sum r k g) = ring_sum r k (\x. d(g x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `d:A->A`]
    (INST_TYPE [`:B`,`:K`] OAI_LINEAR_ALGEBRA_DETERMINANT_JACOBI_DERIV_CONST)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `!x. x IN k ==> (g:B->A) x IN ring_carrier r` THEN
  SPEC_TAC(`g:B->A`,`g:B->A`) THEN
  UNDISCH_TAC `FINITE(k:B->bool)` THEN SPEC_TAC(`k:B->bool`,`k:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN ASM_SIMP_TAC[RING_SUM_CLAUSES;
    FORALL_IN_INSERT; RING_SUM]);;

let OAI_LINEAR_ALGEBRA_DETERMINANT_JACOBI_DERIV_PRODUCT = prove
 (`!(r:A ring) (d:A->A) (k:B->bool) f.
        (!x. x IN ring_carrier r ==> d x IN ring_carrier r) /\
        (!x y. x IN ring_carrier r /\ y IN ring_carrier r
               ==> d(ring_add r x y) = ring_add r (d x) (d y)) /\
        (!x y. x IN ring_carrier r /\ y IN ring_carrier r
               ==> d(ring_mul r x y) =
                   ring_add r (ring_mul r x (d y)) (ring_mul r y (d x))) /\
        FINITE k /\ (!x. x IN k ==> f x IN ring_carrier r)
        ==> d(ring_product r k f) =
            ring_sum r k
             (\j. ring_product r k (\i. if i = j then d(f i) else f i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `d:A->A`]
    (INST_TYPE [`:B`,`:K`] OAI_LINEAR_ALGEBRA_DETERMINANT_JACOBI_DERIV_CONST)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `!x. x IN k ==> (f:B->A) x IN ring_carrier r` THEN
  SPEC_TAC(`f:B->A`,`f:B->A`) THEN
  UNDISCH_TAC `FINITE(k:B->bool)` THEN SPEC_TAC(`k:B->bool`,`k:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[RING_SUM_CLAUSES; RING_PRODUCT_CLAUSES]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `f:B->A` THEN REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `f:B->A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!g. (g:B->A) x IN ring_carrier r
        ==> ring_product r (x INSERT k) g = ring_mul r (g x) (ring_product r k g)`
  (LABEL_TAC "ins") THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_PRODUCT_CLAUSES]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_add r
     (ring_mul r ((f:B->A) x)
       (ring_sum r k
         (\j. ring_product r k (\i. if i = j then d(f i) else f i))))
     (ring_mul r (ring_product r k f) (d(f x)))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_PRODUCT];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) (CONJUNCT2 RING_SUM_CLAUSES) o
    rand o snd) THEN
  ASM_REWRITE_TAC[RING_PRODUCT] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `ring_product r (x INSERT k) (\i. if i = x then d((f:B->A) i) else f i) =
    ring_mul r (d(f x)) (ring_product r k f)`
  SUBST1_TAC THENL
   [USE_THEN "ins" (MP_TAC o SPEC `\i. if i = x then d((f:B->A) i) else f i`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[] THEN AP_TERM_TAC THEN ASM_SMT_TAC[RING_PRODUCT_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum r k
     (\j. ring_product r (x INSERT k)
            (\i. if i = j then d((f:B->A) i) else f i)) =
    ring_mul r (f x)
     (ring_sum r k (\j. ring_product r k (\i. if i = j then d(f i) else f i)))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`;
      `\j. ring_product r k (\i. if i = j then d((f:B->A) i) else f i)`;
      `(f:B->A) x`; `k:B->bool`] RING_SUM_LMUL) THEN
    ASM_REWRITE_TAC[RING_PRODUCT] THEN ASM_SMT_TAC[RING_SUM_EQ];
    ALL_TAC] THEN
  W(MATCH_MP_TAC o RING_RULE o snd) THEN
  ASM_SIMP_TAC[RING_SUM; RING_PRODUCT]);;

let OAI_LINEAR_ALGEBRA_DETERMINANT_JACOBI_DERIV_DET = prove
 (`!(r:A ring) (d:A->A) (s:K->bool) (a:K->K->A).
        (!x. x IN ring_carrier r ==> d x IN ring_carrier r) /\
        (!x y. x IN ring_carrier r /\ y IN ring_carrier r
               ==> d(ring_add r x y) = ring_add r (d x) (d y)) /\
        (!x y. x IN ring_carrier r /\ y IN ring_carrier r
               ==> d(ring_mul r x y) =
                   ring_add r (ring_mul r x (d y)) (ring_mul r y (d x))) /\
        FINITE s /\ (!i j. i IN s /\ j IN s ==> a i j IN ring_carrier r)
        ==> d(ring_det r s a) =
            ring_sum r s
             (\k. ring_det r s (\i l. if i = k then d(a k l) else a i l))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL OAI_LINEAR_ALGEBRA_DETERMINANT_JACOBI_DERIV_CONST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ring_det] THEN
  MP_TAC(ISPECL [`r:A ring`; `d:A->A`; `{p | p permutes (s:K->bool)}`;
    `\p. ring_mul r (ring_sign r p)
           (ring_product r s (\i. (a:K->K->A) i (p i)))`]
    OAI_LINEAR_ALGEBRA_DETERMINANT_JACOBI_DERIV_SUM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_PERMUTATIONS; RING_MUL; RING_SIGN; RING_PRODUCT];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `\(k:K) (p:K->K). ring_mul r (ring_sign r p)
            (ring_product r s
              (\i. if i = k then d((a:K->K->A) k (p i)) else a i (p i)))`;
     `s:K->bool`; `{p | p permutes (s:K->bool)}`] RING_SUM_SWAP) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_PERMUTATIONS; RING_MUL; RING_SIGN; RING_PRODUCT];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `p:K->K` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RING_SIGN; RING_PRODUCT; RING_MUL_RZERO; RING_ADD_RZERO;
    RING_MUL] THEN
  MP_TAC(ISPECL [`r:A ring`; `d:A->A`; `s:K->bool`;
    `\i. (a:K->K->A) i (p i)`]
    OAI_LINEAR_ALGEBRA_DETERMINANT_JACOBI_DERIV_PRODUCT) THEN
  ASM_SIMP_TAC[PERMUTES_IN_IMAGE; RING_SUM_LMUL; RING_SIGN; RING_PRODUCT]);;
