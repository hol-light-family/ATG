(* ========================================================================= *)
(* Removing the perturbation at one generator weight: from a linear-form     *)
(* retraction on the slot variables iota(vI) (all of weight s) and           *)
(* perturbed generators E j (homogeneous of weight s, with linear            *)
(* coefficients A i j on the slot) an endomorphism F of the full polynomial  *)
(* ring intertwining E j with the slot linear form, killing the slot powers  *)
(* and commuting with multiplication by outside polynomials                  *)
(* (abc_polar_slot_op, ABC_POLAR_SLOT_OP_NONEMPTY); and the support lemma    *)
(* ABC_POLAR_SUPPORTED_OF_HIGH_VARS.                                         *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - As in ABC/abc_polar_retraction.ml and                                   *)
(*   ABC/abc_polar_retraction_extend.ml; the index sets are vI:A->bool (the  *)
(*   slot variables), vJ:B->bool (the generators), vO:C->bool (all           *)
(*   variables). Renaming of variables is tr_mv_polynomial_rename of         *)
(*   Tensor/tr_shared_mv_polynomial_sum.ml. The polynomials on vO without    *)
(*   the variables of v are ring_carrier(poly_ring k (vO DIFF v)); the       *)
(*   coefficient of g at the variable x is g (monomial_var x).               *)
(* - The properties of the endomorphism are the predicate                    *)
(*   abc_polar_slot_op k vI vJ vO iota w s A E D c Fop (the endomorphism is  *)
(*   called Fop: F is a HOL constant).                                       *)
(* - The positivity hypothesis of the weights is for x IN vO; injectivity    *)
(*   of iota is on vI, with values in vO.                                    *)
(* - Internal lemmas: ABC_POLAR_SLOT_RENAME_LIN_FORM (the renamed linear     *)
(*   form as a ring_sum), _ADD_RDISTRIB (right distributivity of poly_mul),  *)
(*   ABC_POLAR_SLOT_COEFF_INSERT, _HIGH_VAR_MONOMIAL (the                    *)
(*   arithmetic core of ABC_POLAR_SUPPORTED_OF_HIGH_VARS),                   *)
(*   ABC_POLAR_SLOT_LP (the properties of L followed by                      *)
(*   the substitution of y, for any y with homogeneous values of weight s),  *)
(*   _SUB_IDS, _PERTURB (the facts on the error e j = E j - M j and          *)
(*   y j = M j - e j, M j the slot linear form) and _OP_OF_Y                 *)
(*   (abc_polar_slot_op for the extension of L followed by the substitution  *)
(*   of y, given y and outside errors e j with E j = M j + e j and           *)
(*   y j + e j = M j).                                                       *)
(* Priority: num.                                                            *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_polar_retraction_dilate.ml";;
needs "ABC/abc_polar_retraction_extend.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

let ABC_POLAR_SLOT_HIGH_VAR_MONOMIAL = prove
 (`!(vO:C->bool) (w:C->num) (d:C->num) n x.
        (!x. x IN vO ==> 0 < w x) /\
        FINITE(monomial_vars d) /\ monomial_vars d SUBSET vO /\
        abc_homogeneous_weight w d = n /\ n <= w x /\ x IN monomial_vars d
        ==> d = monomial_var x /\ n = w x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\y:C. (d:C->num) y * (w:C->num) y`; `monomial_vars (d:C->num)`;
                 `x:C`] NSUM_DELETE) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `abc_homogeneous_weight (w:C->num) d = n` THEN
  REWRITE_TAC[abc_homogeneous_weight] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `0 < (w:C->num) x /\ ~((d:C->num) x = 0)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(x:C) IN monomial_vars d` THEN
    UNDISCH_TAC `monomial_vars (d:C->num) SUBSET vO` THEN
    REWRITE_TAC[SUBSET; monomial_vars; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(w:C->num) x <= d x * w x` ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `a = 1 * a`] THEN
    REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(d:C->num) x * (w:C->num) x = w x /\
    nsum (monomial_vars d DELETE x) (\y. d y * w y) = 0`
  STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(d:C->num) x = 1` ASSUME_TAC THENL
   [ASM_SMT_TAC[EQ_MULT_RCANCEL];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y. ~(y = x) ==> (d:C->num) y = 0` ASSUME_TAC THENL
   [X_GEN_TAC `y:C` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    UNDISCH_TAC `nsum (monomial_vars d DELETE x) (\y:C. (d:C->num) y * (w:C->num) y) = 0` THEN
    ASM_SIMP_TAC[NSUM_EQ_0_IFF; FINITE_DELETE] THEN
    DISCH_THEN(MP_TAC o SPEC `y:C`) THEN
    ASM_REWRITE_TAC[IN_DELETE; MULT_EQ_0; monomial_vars; IN_ELIM_THM] THEN
    SUBGOAL_THEN `(y:C) IN vO` (fun th -> ASM_MESON_TAC[th; LT_REFL]) THEN
    UNDISCH_TAC `monomial_vars (d:C->num) SUBSET vO` THEN
    REWRITE_TAC[SUBSET; monomial_vars; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[FUN_EQ_THM; monomial_var]);;

let ABC_POLAR_SUPPORTED_OF_HIGH_VARS = prove
 (`!(k:K ring) (vO:C->bool) (w:C->num) (v:C->bool) g n.
        (!x. x IN vO ==> 0 < w x) /\
        g IN ring_carrier(poly_ring k vO) /\
        abc_is_weighted_homogeneous k w g n /\
        (!x. x IN v ==> n <= w x) /\
        (!x. x IN v /\ n = w x ==> g (monomial_var x) = ring_0 k)
        ==> g IN ring_carrier(poly_ring k (vO DIFF v))`,
  ASM_SMT_TAC[ABC_POLAR_POLY_CARRIER; monomial; ABC_POLAR_SLOT_HIGH_VAR_MONOMIAL;
    abc_is_weighted_homogeneous]);;

let abc_polar_slot_op = new_definition
 `abc_polar_slot_op (k:K ring) (vI:A->bool) (vJ:B->bool) (vO:C->bool)
     (iota:A->C) (w:C->num) (s:num) (A:A->B->K) (E:B->(C->num)->K)
     (D:num) (c:num) (Fop:((C->num)->K)->((C->num)->K)) <=>
        abc_polar_poly_linear k vO vO Fop /\
        Fop (poly_1 k) = poly_1 k /\
        (!g n. g IN ring_carrier(poly_ring k vO) /\
               abc_is_weighted_homogeneous k w g n
               ==> abc_is_weighted_homogeneous k w (Fop g) n) /\
        (!j g n. j IN vJ /\ g IN ring_carrier(poly_ring k vO) /\
                 abc_is_weighted_homogeneous k w g n /\ s + n <= D
                 ==> Fop (poly_mul k (E j) g) =
                     poly_mul k
                       (tr_mv_polynomial_rename k iota
                          (abc_polar_lin_form k vI A j))
                                (Fop g)) /\
        (!i g. i IN vI /\ g IN ring_carrier(poly_ring k vO)
               ==> Fop (poly_mul k (ring_pow (poly_ring k vO)
                                           (poly_var k (iota i)) c) g) =
                   poly_0 k) /\
        (!h g. h IN ring_carrier(poly_ring k (vO DIFF IMAGE iota vI)) /\
               g IN ring_carrier(poly_ring k vO)
               ==> Fop (poly_mul k h g) = poly_mul k h (Fop g))`;;

let ABC_POLAR_SLOT_RENAME_LIN_FORM = prove
 (`!(k:K ring) (vI:A->bool) (iota:A->C) (A:A->B->K) j.
        FINITE vI /\ (!i. i IN vI ==> A i j IN ring_carrier k)
        ==> tr_mv_polynomial_rename k iota (abc_polar_lin_form k vI A j) =
            ring_sum (poly_ring k (:C)) vI
              (\i. poly_mul k (poly_const k (A i j)) (poly_var k (iota i)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_polar_lin_form] THEN
  ASSUME_TAC(ISPECL [`k:K ring`; `iota:A->C`; `vI:A->bool`]
    TR_MV_POLYNOMIAL_RENAME_HOMOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_POLAR_DILATE_HOM_CLAUSES) THEN
  ASM_SIMP_TAC[ABC_POLAR_DILATE_HOM_SUM; ABC_POLAR_POLY_CLOSED; POLY_CONST] THEN
  ASM_SMT_TAC[RING_SUM_EQ; POLY_CONST; POLY_VAR; TR_MV_POLYNOMIAL_RENAME_CONST;
    TR_MV_POLYNOMIAL_RENAME_VAR]);;

let ABC_POLAR_SLOT_COEFF_INSERT = prove
 (`!(k:K ring) (vI:A->bool) (iota:A->C) (A:A->B->K) i j.
        FINITE vI /\
        (!i i'. i IN vI /\ i' IN vI /\ iota i = iota i' ==> i = i') /\
        (!i. i IN vI ==> A i j IN ring_carrier k) /\ i IN vI
        ==> tr_mv_polynomial_rename k iota (abc_polar_lin_form k vI A j)
              (monomial_var (iota i)) = A i j`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ABC_POLAR_SLOT_RENAME_LIN_FORM] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TR_MV_POLYNOMIAL_COEFF_SUM_APPLY o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[ABC_POLAR_EXTEND_MUL_IN; POLY_CONST; POLY_VAR];
    DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (k:K ring) vI (\i'. if i' = i then (A:A->B->K) i j else ring_0 k)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i':A` THEN DISCH_TAC THEN
    BETA_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `(:C)`; `(A:A->B->K) i' j`;
                   `poly_var (k:K ring) ((iota:A->C) i')`;
                   `monomial_var ((iota:A->C) i)`]
      TR_MV_POLYNOMIAL_COEFF_C_MUL_APPLY) THEN
    ASM_SIMP_TAC[POLY_VAR; IN_UNIV] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[TR_MV_POLYNOMIAL_COEFF_X_APPLY] THEN
    ASM_SMT_TAC[monomial_var; RING_MUL_RID; RING_MUL_RZERO];
    ASM_SIMP_TAC[RING_SUM_DELTA]]);;

let ABC_POLAR_SLOT_LP = prove
 (`!(k:K ring) (vI:A->bool) (vJ:B->bool) (vO:C->bool) (A:A->B->K) (w:C->num)
    s D c L (y:B->(C->num)->K).
        abc_polar_line_retraction k vI vJ A (D DIV s) c L /\ 0 < s /\
        (!j. j IN vJ
             ==> y j IN ring_carrier(poly_ring k vO) /\
                 abc_is_weighted_homogeneous k w (y j) s)
        ==> abc_polar_poly_linear k vI vO
              (\g. poly_extend (k,poly_ring k vO) (poly_const k) y (L g)) /\
            poly_extend (k,poly_ring k vO) (poly_const k) y (L (poly_1 k)) =
            poly_1 k /\
            (!g a. g IN ring_carrier(poly_ring k vI) /\
                   abc_is_weighted_homogeneous k (\i. 1) g a
                   ==> abc_is_weighted_homogeneous k w
                         (poly_extend (k,poly_ring k vO) (poly_const k) y (L g))
                         (s * a)) /\
            (!j g a n. j IN vJ /\ g IN ring_carrier(poly_ring k vI) /\
                       abc_is_weighted_homogeneous k (\i. 1) g a /\
                       s * a <= n /\ s + n <= D
                       ==> poly_extend (k,poly_ring k vO) (poly_const k) y
                             (L (poly_mul k (abc_polar_lin_form k vI A j) g)) =
                           poly_mul k (y j)
                             (poly_extend (k,poly_ring k vO) (poly_const k) y
                                (L g))) /\
            (!i g. i IN vI /\ g IN ring_carrier(poly_ring k vI)
                   ==> poly_extend (k,poly_ring k vO) (poly_const k) y
                         (L (poly_mul k (ring_pow (poly_ring k vI)
                                           (poly_var k i) c) g)) =
                       poly_0 k)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[abc_polar_line_retraction; abc_polar_retraction] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [abc_polar_poly_linear]) THEN
  SUBGOAL_THEN
   `ring_homomorphism (poly_ring k vJ,poly_ring k vO)
      (poly_extend (k,poly_ring (k:K ring) (vO:C->bool)) (poly_const k)
                   (y:B->(C->num)->K))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_EXTEND; RING_HOMOMORPHISM_POLY_CONST];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_POLAR_DILATE_HOM_CLAUSES) THEN
  SUBGOAL_THEN
   `abc_polar_poly_linear k vJ vO
      (poly_extend (k,poly_ring (k:K ring) (vO:C->bool)) (poly_const k)
                   (y:B->(C->num)->K))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ABC_POLAR_DILATE_HOM_LINEAR THEN
    ASM_SIMP_TAC[POLY_EXTEND_CONST; RING_HOMOMORPHISM_POLY_CONST];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[ABC_POLAR_EXTEND_LINEAR_COMPOSE];
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_HOMOGENEOUS_BIND1 THEN
    MAP_EVERY EXISTS_TAC [`vJ:B->bool`; `\j:B. (s:num)`] THEN
    ASM_SMT_TAC[ABC_HOMOGENEOUS_REWEIGHT];
    ASM_SMT_TAC[LE_RDIV_EQ; POLY_VAR; POLY_EXTEND_VAR; RING_HOMOMORPHISM_POLY_CONST];
    ASM_SMT_TAC[RING_HOMOMORPHISM_0; ABC_POLAR_POLY_RING_0]]);;

let ABC_POLAR_SLOT_SUB_IDS = prove
 (`!(k:K ring) (vs:V->bool) x y.
        x IN ring_carrier(poly_ring k vs) /\ y IN ring_carrier(poly_ring k vs)
        ==> poly_add k x (poly_sub k y x) = y /\
            poly_add k (poly_sub k x y) y = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`poly_ring (k:K ring) (vs:V->bool)`; `x:(V->num)->K`;
                 `y:(V->num)->K`]
    (RING_RULE `!r x y:A. x IN ring_carrier r /\ y IN ring_carrier r
                          ==> ring_add r x (ring_sub r y x) = y /\
                              ring_add r (ring_sub r x y) y = x`)) THEN
  ASM_REWRITE_TAC[POLY_RING_CLAUSES]);;

let ABC_POLAR_SLOT_PERTURB = prove
 (`!(k:K ring) (vI:A->bool) (vO:C->bool) iota (w:C->num) s (A:A->B->K)
    (E:B->(C->num)->K) j.
        FINITE vI /\
        (!i. i IN vI ==> iota i IN vO) /\
        (!i i'. i IN vI /\ i' IN vI /\ iota i = iota i' ==> i = i') /\
        (!x. x IN vO ==> 0 < w x) /\
        (!i. i IN vI ==> w (iota i) = s) /\
        (!i. i IN vI ==> A i j IN ring_carrier k) /\
        E j IN ring_carrier(poly_ring k vO) /\
        abc_is_weighted_homogeneous k w (E j) s /\
        (!i. i IN vI ==> E j (monomial_var (iota i)) = A i j)
        ==> poly_sub k (tr_mv_polynomial_rename k iota
                          (abc_polar_lin_form k vI A j))
              (poly_sub k (E j) (tr_mv_polynomial_rename k iota
                                   (abc_polar_lin_form k vI A j))) IN
            ring_carrier(poly_ring k vO) /\
            abc_is_weighted_homogeneous k w
              (poly_sub k (tr_mv_polynomial_rename k iota
                             (abc_polar_lin_form k vI A j))
                 (poly_sub k (E j) (tr_mv_polynomial_rename k iota
                                      (abc_polar_lin_form k vI A j)))) s /\
            poly_sub k (E j) (tr_mv_polynomial_rename k iota
                                (abc_polar_lin_form k vI A j)) IN
            ring_carrier(poly_ring k (vO DIFF IMAGE iota vI)) /\
            E j = poly_add k (tr_mv_polynomial_rename k iota
                                (abc_polar_lin_form k vI A j))
                    (poly_sub k (E j) (tr_mv_polynomial_rename k iota
                                         (abc_polar_lin_form k vI A j))) /\
            poly_add k
              (poly_sub k (tr_mv_polynomial_rename k iota
                             (abc_polar_lin_form k vI A j))
                 (poly_sub k (E j) (tr_mv_polynomial_rename k iota
                                      (abc_polar_lin_form k vI A j))))
              (poly_sub k (E j) (tr_mv_polynomial_rename k iota
                                   (abc_polar_lin_form k vI A j))) =
            tr_mv_polynomial_rename k iota (abc_polar_lin_form k vI A j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `abc_polar_lin_form k vI (A:A->B->K) j IN
                ring_carrier(poly_ring k vI)` ASSUME_TAC THENL
   [REWRITE_TAC[abc_polar_lin_form; RING_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_mv_polynomial_rename k (iota:A->C) (abc_polar_lin_form k vI (A:A->B->K) j)
    IN ring_carrier(poly_ring k vO)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_POLAR_EXTEND_RENAME_IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abc_is_weighted_homogeneous k w
      (tr_mv_polynomial_rename k (iota:A->C)
         (abc_polar_lin_form k vI (A:A->B->K) j)) s`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ABC_HOMOGENEOUS_RENAME THEN
    MAP_EVERY EXISTS_TAC [`vI:A->bool`; `\i:A. (s:num)`] THEN
    ASM_SIMP_TAC[ABC_POLAR_LIN_FORM_HOMOG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_sub k ((E:B->(C->num)->K) j)
      (tr_mv_polynomial_rename k (iota:A->C)
         (abc_polar_lin_form k vI (A:A->B->K) j)) IN
    ring_carrier(poly_ring k vO) /\
    abc_is_weighted_homogeneous k w
      (poly_sub k (E j) (tr_mv_polynomial_rename k iota
                           (abc_polar_lin_form k vI A j))) s`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABC_POLAR_POLY_CLOSED; ABC_HOMOGENEOUS_SUB]; ALL_TAC] THEN
  ASM_SIMP_TAC[ABC_POLAR_POLY_CLOSED; ABC_HOMOGENEOUS_SUB;
               ABC_POLAR_SLOT_SUB_IDS] THEN
  MATCH_MP_TAC ABC_POLAR_SUPPORTED_OF_HIGH_VARS THEN
  MAP_EVERY EXISTS_TAC [`w:C->num`; `s:num`] THEN
  ASM_REWRITE_TAC[FORALL_IN_IMAGE; IMP_CONJ] THEN
  ASM_SMT_TAC[TR_MV_POLYNOMIAL_COEFF_SUB_APPLY; ABC_POLAR_SLOT_COEFF_INSERT;
    RING_SUB_REFL]);;

let ABC_POLAR_SLOT_ADD_RDISTRIB = prove
 (`!(k:K ring) (vs:V->bool) x y z.
        x IN ring_carrier(poly_ring k vs) /\ y IN ring_carrier(poly_ring k vs) /\
        z IN ring_carrier(poly_ring k vs)
        ==> poly_mul k (poly_add k x y) z =
            poly_add k (poly_mul k x z) (poly_mul k y z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`poly_ring (k:K ring) (vs:V->bool)`; `x:(V->num)->K`;
                 `y:(V->num)->K`; `z:(V->num)->K`] RING_ADD_RDISTRIB) THEN
  ASM_REWRITE_TAC[ABC_POLAR_POLY_RING_MUL; ABC_POLAR_POLY_RING_ADD]);;

let ABC_POLAR_SLOT_OP_OF_Y = prove
 (`!(k:K ring) (vI:A->bool) (vJ:B->bool) (vO:C->bool) iota (w:C->num) s
    (A:A->B->K) (E:B->(C->num)->K) D c L (y:B->(C->num)->K)
    (e:B->(C->num)->K).
        (!i. i IN vI ==> iota i IN vO) /\
        (!i i'. i IN vI /\ i' IN vI /\ iota i = iota i' ==> i = i') /\
        0 < s /\ (!i. i IN vI ==> w (iota i) = s) /\
        abc_polar_line_retraction k vI vJ A (D DIV s) c L /\
        (!j. j IN vJ
             ==> y j IN ring_carrier(poly_ring k vO) /\
                 abc_is_weighted_homogeneous k w (y j) s /\
                 e j IN ring_carrier(poly_ring k (vO DIFF IMAGE iota vI)) /\
                 E j = poly_add k (tr_mv_polynomial_rename k iota
                                     (abc_polar_lin_form k vI A j)) (e j) /\
                 poly_add k (y j) (e j) =
                 tr_mv_polynomial_rename k iota (abc_polar_lin_form k vI A j))
        ==> abc_polar_slot_op k vI vJ vO iota w s A E D c
              (abc_polar_op_extension_extend k vI vO iota
                 (\g. poly_extend (k,poly_ring k vO) (poly_const k) y (L g)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_POLAR_SLOT_LP) THEN ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `abc_polar_poly_linear k vO vO
      (abc_polar_op_extension_extend k vI vO (iota:A->C)
         (\g. poly_extend (k,poly_ring k vO) (poly_const k)
                (y:B->(C->num)->K) ((L:((A->num)->K)->((B->num)->K)) g)))`
  (fun th -> ASSUME_TAC th THEN
             STRIP_ASSUME_TAC(REWRITE_RULE[abc_polar_poly_linear] th)) THENL
   [MATCH_MP_TAC ABC_POLAR_OP_EXTENSION_EXTEND_LINEAR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[abc_polar_slot_op] THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    MATCH_MP_TAC ABC_POLAR_OP_EXTENSION_EXTEND_ONE THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_POLAR_OP_EXTENSION_EXTEND_HOMOG THEN
    MAP_EVERY EXISTS_TAC [`\i:A. 1`; `s:num`] THEN
    ASM_REWRITE_TAC[MULT_CLAUSES];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `tr_mv_polynomial_rename k (iota:A->C)
        (abc_polar_lin_form k vI (A:A->B->K) j) IN
      ring_carrier(poly_ring k vO) /\
      (y:B->(C->num)->K) j IN ring_carrier(poly_ring k vO) /\
      (e:B->(C->num)->K) j IN ring_carrier(poly_ring k vO) /\
      abc_polar_op_extension_extend k vI vO (iota:A->C)
        (\g. poly_extend (k,poly_ring k vO) (poly_const k)
               (y:B->(C->num)->K) ((L:((A->num)->K)->((B->num)->K)) g)) g IN
      ring_carrier(poly_ring k vO)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[ABC_POLAR_EXTEND_RENAME_IN; ABC_POLAR_DILATE_LIN_FORM_IN; POLY_RING_MONO;
        SUBSET_DIFF];
      ALL_TAC] THEN
    ASM_SIMP_TAC[ABC_POLAR_SLOT_ADD_RDISTRIB; ABC_POLAR_POLY_CLOSED] THEN
    MP_TAC(ISPECL
     [`k:K ring`; `vI:A->bool`; `vO:C->bool`; `iota:A->C`;
      `\g. poly_extend (k,poly_ring k vO) (poly_const k)
             (y:B->(C->num)->K) ((L:((A->num)->K)->((B->num)->K)) g)`;
      `(e:B->(C->num)->K) j`; `g:(C->num)->K`]
      ABC_POLAR_OP_EXTENSION_EXTEND_MUL_OUTSIDE) THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`k:K ring`; `vI:A->bool`; `vO:C->bool`; `iota:A->C`;
      `\g. poly_extend (k,poly_ring k vO) (poly_const k)
             (y:B->(C->num)->K) ((L:((A->num)->K)->((B->num)->K)) g)`;
      `w:C->num`; `\i:A. 1`; `s:num`;
      `abc_polar_lin_form k vI (A:A->B->K) j`; `(y:B->(C->num)->K) j`;
      `g:(C->num)->K`; `n:num`]
      ABC_POLAR_OP_EXTENSION_EXTEND_INTERTWINES) THEN
    ASM_SMT_TAC[ABC_POLAR_DILATE_LIN_FORM_IN; ABC_POLAR_SLOT_ADD_RDISTRIB];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_pow (poly_ring k vO) (poly_var k ((iota:A->C) i)) c =
      tr_mv_polynomial_rename k iota
        (ring_pow (poly_ring (k:K ring) vI) (poly_var k i) c)`
    SUBST1_TAC THENL
     [MP_TAC(SPECL [`poly_var (k:K ring) (i:A)`; `c:num`]
        (MATCH_MP RING_HOMOMORPHISM_POW
          (ISPECL [`k:K ring`; `iota:A->C`; `vI:A->bool`]
             TR_MV_POLYNOMIAL_RENAME_HOMOMORPHISM))) THEN
      ASM_SMT_TAC[POLY_VAR; TR_MV_POLYNOMIAL_RENAME_VAR; ABC_POLAR_EXTEND_POLY_POW];
      ALL_TAC] THEN
    ASM_SMT_TAC[ABC_POLAR_OP_EXTENSION_EXTEND_KILL; RING_POW; POLY_VAR];
    ASM_SMT_TAC[ABC_POLAR_OP_EXTENSION_EXTEND_MUL_OUTSIDE]]);;

let ABC_POLAR_SLOT_OP_NONEMPTY = prove
 (`!(k:K ring) (vI:A->bool) (vJ:B->bool) (vO:C->bool) iota (w:C->num) s
    (A:A->B->K) (E:B->(C->num)->K) D c L.
        FINITE vI /\
        (!i. i IN vI ==> iota i IN vO) /\
        (!i i'. i IN vI /\ i' IN vI /\ iota i = iota i' ==> i = i') /\
        (!x. x IN vO ==> 0 < w x) /\ 0 < s /\
        (!i. i IN vI ==> w (iota i) = s) /\
        (!i j. i IN vI /\ j IN vJ ==> A i j IN ring_carrier k) /\
        (!j. j IN vJ
             ==> E j IN ring_carrier(poly_ring k vO) /\
                 abc_is_weighted_homogeneous k w (E j) s) /\
        (!i j. i IN vI /\ j IN vJ ==> E j (monomial_var (iota i)) = A i j) /\
        abc_polar_line_retraction k vI vJ A (D DIV s) c L
        ==> ?Fop. abc_polar_slot_op k vI vJ vO iota w s A E D c Fop`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `abc_polar_op_extension_extend k vI vO (iota:A->C)
      (\g. poly_extend (k,poly_ring k vO) (poly_const k)
             (\j. poly_sub k
                    (tr_mv_polynomial_rename k iota
                       (abc_polar_lin_form k vI (A:A->B->K) j))
                    (poly_sub k ((E:B->(C->num)->K) j)
                       (tr_mv_polynomial_rename k iota
                          (abc_polar_lin_form k vI A j))))
             ((L:((A->num)->K)->((B->num)->K)) g))` THEN
  MATCH_MP_TAC ABC_POLAR_SLOT_OP_OF_Y THEN
  EXISTS_TAC
   `\j. poly_sub k ((E:B->(C->num)->K) j)
          (tr_mv_polynomial_rename k (iota:A->C)
             (abc_polar_lin_form k vI (A:A->B->K) j))` THEN
  ASM_SMT_TAC[ABC_POLAR_SLOT_PERTURB]);;
