(* ========================================================================= *)
(* Vandermonde transforms on finite grids: the rectangular Vandermonde       *)
(* matrix tr_grid_vander (rows indexed by samples, columns by the powers     *)
(* below n), the Lagrange matrix tr_grid_lagrange of coefficients of the     *)
(* Lagrange basis polynomials, which is a left inverse when there are at     *)
(* least n distinct samples (TR_GRID_LAGRANGE_MUL_VANDER_OF_LE).             *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Matrices as in Tensor/tr_matrix_approx_defs.ml (Library/rmatrix.ml).    *)
(*   The samples are indexed by a set t:I->bool (FINITE t where a statement  *)
(*   needs it), the columns by the numbers below n. The ring is r:A ring;    *)
(*   the field hypothesis is field r.                                        *)
(* - Univariate polynomials are poly_ring r (:1) with coeff, poly_eval and   *)
(*   poly_deg; X is poly_var r one. The Lagrange basis polynomial of the     *)
(*   sample i is tr_grid_lagrange_basis r t z i, the product over the        *)
(*   samples l other than i of the constant inverse of z i - z l times       *)
(*   X - z l (the inverse of 0 is 0).                                        *)
(* Priority: prioritize_real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 17 of the 41 theorems of this file are kept.  *)

type_invention_error := false;;
needs "ANT/dedekind_absolute.ml";;
needs "Tensor/tr_matrix_approx_defs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The Vandermonde and Lagrange matrices.                                    *)
(* ------------------------------------------------------------------------- *)

let tr_grid_vander = new_definition
 `tr_grid_vander (r:A ring) n (t:I->bool) (z:I->A) =
        RESTRICTION t (\i. RESTRICTION {j | j < n} (\j. ring_pow r (z i) j))`;;

let TR_GRID_VANDER_APPLY = prove
 (`!(r:A ring) n (t:I->bool) z i j.
        i IN t /\ j < n ==> tr_grid_vander r n t z i j = ring_pow r (z i) j`,
  SIMP_TAC[tr_grid_vander; RESTRICTION; IN_ELIM_THM]);;

let tr_grid_lagrange_basis = new_definition
 `tr_grid_lagrange_basis (r:A ring) (t:I->bool) (z:I->A) i =
        ring_product (poly_ring r (:1)) (t DELETE i)
          (\l. poly_mul r
                 (poly_const r (ring_inv r (ring_sub r (z i) (z l))))
                 (poly_sub r (poly_var r one) (poly_const r (z l))))`;;

let tr_grid_lagrange = new_definition
 `tr_grid_lagrange (r:A ring) n (t:I->bool) (z:I->A) =
        RESTRICTION {j | j < n}
          (\j. RESTRICTION t (\i. coeff j (tr_grid_lagrange_basis r t z i)))`;;

let TR_GRID_LAGRANGE_APPLY = prove
 (`!(r:A ring) n (t:I->bool) z j i.
        j < n /\ i IN t
        ==> tr_grid_lagrange r n t z j i =
            coeff j (tr_grid_lagrange_basis r t z i)`,
  SIMP_TAC[tr_grid_lagrange; RESTRICTION; IN_ELIM_THM]);;

let TR_GRID_POLY_RING_OPS_EQ = prove
 (`!(r:A ring) (s:V->bool).
        ring_add(poly_ring r s) = poly_add r /\
        ring_sub(poly_ring r s) = poly_sub r /\
        ring_mul(poly_ring r s) = poly_mul r /\
        ring_0(poly_ring r s) = poly_0 r /\
        ring_1(poly_ring r s) = poly_1 r`,
  REWRITE_TAC[POLY_RING_CLAUSES]);;

let TR_GRID_POLY_RING_OPS = prove
 (`!(r:A ring) (s:V->bool) p q.
        p IN ring_carrier(poly_ring r s) /\ q IN ring_carrier(poly_ring r s)
        ==> poly_add r p q IN ring_carrier(poly_ring r s) /\
            poly_sub r p q IN ring_carrier(poly_ring r s) /\
            poly_mul r p q IN ring_carrier(poly_ring r s)`,
  ASM_SMT_TAC[RING_ADD; RING_SUB; RING_MUL; TR_GRID_POLY_RING_OPS_EQ]);;

let TR_GRID_BASIS_FACTOR = prove
 (`!(r:A ring) a y.
        a IN ring_carrier r /\ y IN ring_carrier r
        ==> poly_mul r (poly_const r a)
              (poly_sub r (poly_var r one) (poly_const r y)) IN
            ring_carrier(poly_ring r (:1)) /\
            poly_deg r (poly_mul r (poly_const r a)
              (poly_sub r (poly_var r one) (poly_const r y))) <= 1 /\
            !x. x IN ring_carrier r
                ==> poly_eval r (poly_mul r (poly_const r a)
                      (poly_sub r (poly_var r one) (poly_const r y))) x =
                    ring_mul r a (ring_sub r x y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `poly_const (r:A ring) (a:A) IN ring_carrier(poly_ring r (:1)) /\
    poly_sub r (poly_var r one) (poly_const r (y:A)) IN
    ring_carrier(poly_ring r (:1))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[POLY_CONST; TR_GRID_POLY_RING_OPS; POLY_VAR; IN_UNIV];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_GRID_POLY_RING_OPS];
    ASM_SMT_TAC[POLY_DEG_MUL_LE; IN_POLY_RING_CARRIER; POLY_DEG_CONST; POLY_DEG_SUB_LE;
      RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_CONST; POLY_DEG_VAR];
    ASM_SMT_TAC[POLY_EVAL_MUL; POLY_EVAL_SUB; POLY_EVAL_CONST; POLY_EVAL_VAR;
      RING_POLYNOMIAL_CONST; RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_SUB]]);;

let TR_GRID_POLY_DEG_PRODUCT_LE = prove
 (`!(r:A ring) (f:K->(1->num)->A) u.
        FINITE u /\
        (!l. l IN u ==> f l IN ring_carrier(poly_ring r (:1)) /\
                        poly_deg r (f l) <= 1)
        ==> poly_deg r (ring_product (poly_ring r (:1)) u f) <= CARD u`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[RING_PRODUCT_CLAUSES; CARD_CLAUSES; FORALL_IN_INSERT] THEN
  ASM_SMT_TAC[TR_GRID_POLY_RING_OPS_EQ; POLY_DEG_1; POLY_DEG_MUL_LE;
    IN_POLY_RING_CARRIER; RING_PRODUCT]);;

let TR_GRID_LAGRANGE_BASIS_PROPS = prove
 (`!(r:A ring) (t:I->bool) z i.
        FINITE t /\ (!l. l IN t ==> z l IN ring_carrier r) /\
        z i IN ring_carrier r
        ==> tr_grid_lagrange_basis r t z i IN ring_carrier(poly_ring r (:1)) /\
            poly_deg r (tr_grid_lagrange_basis r t z i) <= CARD(t DELETE i) /\
            !x. x IN ring_carrier r
                ==> poly_eval r (tr_grid_lagrange_basis r t z i) x =
                    ring_product r (t DELETE i)
                      (\l. ring_mul r (ring_inv r (ring_sub r (z i) (z l)))
                                      (ring_sub r x (z l)))`,
  ASM_SMT_TAC[tr_grid_lagrange_basis; RING_PRODUCT; TR_GRID_BASIS_FACTOR;
    RING_INV; RING_SUB; TR_GRID_POLY_DEG_PRODUCT_LE; FINITE_DELETE; POLY_EVAL_RING_PRODUCT;
    RING_PRODUCT_EQ]);;

let TR_GRID_LAGRANGE_BASIS_EVAL_NODE = prove
 (`!(r:A ring) (t:I->bool) z i i'.
        field r /\ FINITE t /\ (!l. l IN t ==> z l IN ring_carrier r) /\
        (!l l'. l IN t /\ l' IN t /\ z l = z l' ==> l = l') /\
        i IN t /\ i' IN t
        ==> poly_eval r (tr_grid_lagrange_basis r t z i) (z i') =
            if i' = i then ring_1 r else ring_0 r`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_GRID_LAGRANGE_BASIS_PROPS) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN COND_CASES_TAC THENL
   [ASM_SMT_TAC[RING_PRODUCT_EQ_1; FIELD_MUL_LINV; RING_SUB; RING_SUB_EQ_0];
    MATCH_MP_TAC RING_PRODUCT_ZERO THEN EXISTS_TAC `i':I` THEN
    ASM_SMT_TAC[FINITE_DELETE; RING_SUB_REFL; RING_MUL_RZERO; RING_INV; RING_SUB]]);;

let TR_GRID_LAGRANGE_TERM_PROPS = prove
 (`!(r:A ring) (t:I->bool) z a i.
        FINITE t /\ (!l. l IN t ==> z l IN ring_carrier r) /\
        a IN ring_carrier r /\ i IN t
        ==> poly_mul r (poly_const r a)
              (tr_grid_lagrange_basis r t z i) IN
            ring_carrier(poly_ring r (:1)) /\
            poly_deg r (poly_mul r (poly_const r a)
              (tr_grid_lagrange_basis r t z i)) <= CARD t - 1 /\
            (!x. x IN ring_carrier r
                 ==> poly_eval r (poly_mul r (poly_const r a)
                       (tr_grid_lagrange_basis r t z i)) x =
                     ring_mul r a
                       (poly_eval r (tr_grid_lagrange_basis r t z i) x))`,
  ASM_SMT_TAC[TR_GRID_LAGRANGE_BASIS_PROPS; TR_GRID_POLY_RING_OPS; POLY_DEG_MUL_LE;
    IN_POLY_RING_CARRIER; RING_POLYNOMIAL_CONST; POLY_DEG_CONST;
    CARD_DELETE; POLY_EVAL_MUL; POLY_EVAL_CONST]);;

let TR_GRID_LAGRANGE_SUM_PROPS = prove
 (`!(r:A ring) (t:I->bool) z (a:I->A).
        field r /\ FINITE t /\ (!l. l IN t ==> z l IN ring_carrier r) /\
        (!l l'. l IN t /\ l' IN t /\ z l = z l' ==> l = l') /\
        (!i. i IN t ==> a i IN ring_carrier r)
        ==> ring_sum (poly_ring r (:1)) t
              (\i. poly_mul r (poly_const r (a i))
                              (tr_grid_lagrange_basis r t z i)) IN
            ring_carrier(poly_ring r (:1)) /\
            (~(t = {})
             ==> poly_deg r (ring_sum (poly_ring r (:1)) t
                   (\i. poly_mul r (poly_const r (a i))
                                   (tr_grid_lagrange_basis r t z i))) <
                 CARD t) /\
            (!i'. i' IN t
                  ==> poly_eval r (ring_sum (poly_ring r (:1)) t
                        (\i. poly_mul r (poly_const r (a i))
                                        (tr_grid_lagrange_basis r t z i)))
                        (z i') = a i')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[RING_SUM];
    DISCH_TAC THEN MATCH_MP_TAC LET_TRANS THEN
    EXISTS_TAC `CARD(t:I->bool) - 1` THEN ASM_SMT_TAC[POLY_DEG_RING_SUM_LE;
      TR_GRID_LAGRANGE_TERM_PROPS; CARD_EQ_0];
    X_GEN_TAC `i':I` THEN DISCH_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) POLY_EVAL_RING_SUM o lhand o snd) THEN
    ASM_SIMP_TAC[TR_GRID_LAGRANGE_TERM_PROPS] THEN DISCH_THEN(K ALL_TAC) THEN
    TRANS_TAC EQ_TRANS
     `ring_sum r t (\i:I. if i = i' then (a:I->A) i' else ring_0 r)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RING_SUM_EQ; TR_GRID_LAGRANGE_TERM_PROPS; TR_GRID_LAGRANGE_BASIS_EVAL_NODE;
       RING_MUL_RID; RING_MUL_RZERO];
      ASM_SIMP_TAC[RING_SUM_DELTA]]]);;

let TR_GRID_LAGRANGE_INTERP = prove
 (`!(r:A ring) (t:I->bool) z p.
        field r /\ FINITE t /\ (!l. l IN t ==> z l IN ring_carrier r) /\
        (!l l'. l IN t /\ l' IN t /\ z l = z l' ==> l = l') /\
        p IN ring_carrier(poly_ring r (:1)) /\
        (p = poly_0 r \/ poly_deg r p < CARD t)
        ==> ring_sum (poly_ring r (:1)) t
              (\i. poly_mul r (poly_const r (poly_eval r p (z i)))
                              (tr_grid_lagrange_basis r t z i)) = p`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_CASES_TAC `t:I->bool = {}` THENL
   [ASM_SMT_TAC[RING_SUM_CLAUSES; TR_GRID_POLY_RING_OPS_EQ; CARD_CLAUSES];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `t:I->bool`; `z:I->A`;
                 `\i:I. poly_eval r (p:(1->num)->A) (z i)`]
    TR_GRID_LAGRANGE_SUM_PROPS) THEN
  ASM_REWRITE_TAC[POLY_EVAL] THEN
  SPEC_TAC(`ring_sum (poly_ring r (:1)) t
              (\i:I. poly_mul r (poly_const r (poly_eval r p ((z:I->A) i)))
                                (tr_grid_lagrange_basis r t z i))`,
           `q:(1->num)->A`) THEN
  GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `poly_sub r q (p:(1->num)->A)`]
    POLY_ROOT_BOUND) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; TR_GRID_POLY_RING_OPS; NOT_IMP] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUB_EQ_0; TR_GRID_POLY_RING_OPS_EQ];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[NOT_LE] THEN
  TRANS_TAC LTE_TRANS `CARD(t:I->bool)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[POLY_DEG_SUB_LE; IN_POLY_RING_CARRIER; POLY_DEG_0];
    ALL_TAC] THEN
  TRANS_TAC LE_TRANS `CARD(IMAGE (z:I->A) t)` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[CARD_IMAGE_INJ];
    MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    ASM_SMT_TAC[POLY_EVAL_SUB; IN_POLY_RING_CARRIER; RING_SUB_REFL; POLY_EVAL]]);;

let TR_GRID_LAGRANGE_MUL_VEC_EVAL = prove
 (`!(r:A ring) n (t:I->bool) z p.
        field r /\ FINITE t /\
        (!i. i IN t ==> z i IN ring_carrier r) /\
        (!i i'. i IN t /\ i' IN t /\ z i = z i' ==> i = i') /\
        p IN ring_carrier(poly_ring r (:1)) /\
        (p = poly_0 r \/ poly_deg r p < CARD t)
        ==> !j. j < n
                ==> ring_sum r t
                      (\i. ring_mul r (tr_grid_lagrange r n t z j i)
                                      (poly_eval r p (z i))) =
                    coeff j p`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL TR_GRID_LAGRANGE_INTERP) THEN
  ASM_SMT_TAC[COEFF_POLY_SUM; TR_GRID_LAGRANGE_TERM_PROPS; POLY_EVAL; IN_POLY_RING_CARRIER;
    RING_SUM_EQ; TR_GRID_LAGRANGE_APPLY; TR_GRID_LAGRANGE_BASIS_PROPS; COEFF_POLY_LMUL;
    RING_POLYNOMIAL_IMP_POWERSERIES; RING_MUL_SYM; COEFF_IN_CARRIER]);;

let TR_GRID_LAGRANGE_MUL_VANDER_OF_LE = prove
 (`!(r:A ring) n (t:I->bool) z.
        field r /\ FINITE t /\ n <= CARD t /\
        (!i. i IN t ==> z i IN ring_carrier r) /\
        (!i i'. i IN t /\ i' IN t /\ z i = z i' ==> i = i')
        ==> rmatrix_mul r {j | j < n} t {j | j < n}
              (tr_grid_lagrange r n t z) (tr_grid_vander r n t z) =
            rmatrix_1 r {j | j < n}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RMATRIX_EQ THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `{j:num | j < n}`; `{j:num | j < n}`] THEN
  REWRITE_TAC[RMATRIX_MUL; RMATRIX_1] THEN
  MAP_EVERY X_GEN_TAC [`j:num`; `j':num`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RMATRIX_MUL_COMPONENT; RMATRIX_1_COMPONENT] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_ELIM_THM]) THEN
  MP_TAC(ISPECL [`r:A ring`; `n:num`; `t:I->bool`; `z:I->A`;
                 `poly_pow r (poly_var r one) j':(1->num)->A`]
    TR_GRID_LAGRANGE_MUL_VEC_EVAL) THEN
  ASM_REWRITE_TAC[COEFF_POLY_VARPOW] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[RING_POW; POLY_RING_CLAUSES; POLY_VAR; IN_UNIV; IN_POLY_RING_CARRIER;
     POLY_DEG_VAR_POW; FIELD_NONTRIVIAL];
    ASM_SMT_TAC[RING_SUM_EQ; TR_GRID_VANDER_APPLY; POLY_EVAL_POW; POLY_EVAL_VAR;
      RING_POLYNOMIAL_VAR]]);;

(* ------------------------------------------------------------------------- *)
(* Polynomials are power series.                                             *)
(* ------------------------------------------------------------------------- *)

let TR_GRID_POLY_RING_POWERSERIES = prove
 (`!(r:A ring) (s:V->bool) p.
        p IN ring_carrier(poly_ring r s) ==> ring_powerseries r p`,
  MESON_TAC[IN_POLY_RING_CARRIER; RING_POLYNOMIAL_IMP_POWERSERIES]);;
