(* ========================================================================= *)
(* Finite Kronecker products: the Kronecker product of a finite family of    *)
(* matrices (tr_matrix_approx_pi_kronecker of                                *)
(* Tensor/tr_matrix_approx_defs.ml) is a matrix, vanishes when a factor      *)
(* does, maps identities to the identity, products to products and           *)
(* invertible families to invertible matrices; the product of sums of two    *)
(* families expands over the subsets of the index set.                       *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Families as in Tensor/tr_matrix_approx_defs.ml: a:I->K->L->A over a     *)
(*   finite index set u:I->bool, factor i over mu i and nu i; the product is *)
(*   over cartesian_product u mu and cartesian_product u nu. Finiteness of   *)
(*   the index set and of the factors is FINITE u and FINITE (nu i) where    *)
(*   used; factor matrices are in rmatrix r (mu i) (nu i) where the proof    *)
(*   needs their entries in the carrier.                                     *)
(* - That a square matrix a over a finite s is invertible is                 *)
(*   ring_unit r (ring_det r s a) with a IN rmatrix r s s (for an            *)
(*   extensional a this is membership of rmatrix_general_linear_group r s),  *)
(*   and the inverse is rmatrix_inv r s.                                     *)
(* - The expansion of the product of sums over the subsets j of u (with the  *)
(*   family if i IN j then a i else b i) is                                  *)
(*   TR_MATRIX_APPROX_PI_KRONECKER_MULTI_ADD_UNIV. Sums of matrices are      *)
(*   rmatrix_sum of Library/rmatrix_idempotent.ml.                           *)
(* Priority: prioritize_real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 9 of the 16 theorems of this file are kept.   *)

type_invention_error := false;;
needs "Library/rmatrix_idempotent.ml";;
needs "Tensor/tr_matrix_approx_defs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Basic facts.                                                              *)
(* ------------------------------------------------------------------------- *)

let TR_MATRIX_APPROX_PI_KRONECKER_IN_RMATRIX = prove
 (`!(r:A ring) (u:I->bool) (mu:I->K->bool) (nu:I->L->bool) a.
        tr_matrix_approx_pi_kronecker r u mu nu a IN
        rmatrix r (cartesian_product u mu) (cartesian_product u nu)`,
  REWRITE_TAC[tr_matrix_approx_pi_kronecker; RMATRIX_RESTRICTION;
              RING_PRODUCT]);;

let TR_MATRIX_APPROX_PI_KRONECKER_ENTRIES_EQ = prove
 (`!(r:A ring) (u:I->bool) (mu:I->K->bool) (nu:I->L->bool) a b.
        (!i x y. i IN u /\ x IN mu i /\ y IN nu i ==> a i x y = b i x y)
        ==> tr_matrix_approx_pi_kronecker r u mu nu a =
            tr_matrix_approx_pi_kronecker r u mu nu b`,
  REWRITE_TAC[tr_matrix_approx_pi_kronecker; RMATRIX_RESTRICTION_EQ] THEN
  ASM_SMT_TAC[IN_CARTESIAN_PRODUCT; RING_PRODUCT_EQ]);;

let TR_MATRIX_APPROX_PI_KRONECKER_EQ_ZERO = prove
 (`!(r:A ring) (u:I->bool) (mu:I->K->bool) (nu:I->L->bool) a k.
        FINITE u /\ k IN u /\
        (!x y. x IN mu k /\ y IN nu k ==> a k x y = ring_0 r)
        ==> tr_matrix_approx_pi_kronecker r u mu nu a =
            rmatrix_0 r (cartesian_product u mu) (cartesian_product u nu)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_matrix_approx_pi_kronecker; rmatrix_0;
              RMATRIX_RESTRICTION_EQ; IN_CARTESIAN_PRODUCT] THEN
  ASM_SMT_TAC[RING_PRODUCT_ZERO]);;

let TR_MATRIX_APPROX_PI_KRONECKER_ONE = prove
 (`!(r:A ring) (u:I->bool) (mu:I->K->bool).
        FINITE u
        ==> tr_matrix_approx_pi_kronecker r u mu mu (\i. rmatrix_1 r (mu i)) =
            rmatrix_1 r (cartesian_product u mu)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_matrix_approx_pi_kronecker; rmatrix_1;
              RMATRIX_RESTRICTION_EQ] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_product r u (\i. RESTRICTION ((mu:I->K->bool) i)
       (\i'. RESTRICTION (mu i) (\j. if i' = j then ring_1 r else ring_0 r))
       ((x:I->K) i) ((y:I->K) i)) =
    ring_product r u (\i. if x i = y i then ring_1 r else ring_0 (r:A ring))`
  SUBST1_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[IN_CARTESIAN_PRODUCT]) THEN
    ASM_SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  ASM_CASES_TAC `x:I->K = y` THEN ASM_REWRITE_TAC[RING_PRODUCT_1] THEN
  MATCH_MP_TAC RING_PRODUCT_ZERO THEN
  ASM_SMT_TAC[CARTESIAN_PRODUCT_EQ_MEMBERS]);;

(* ------------------------------------------------------------------------- *)
(* Products, units and inverses.                                             *)
(* ------------------------------------------------------------------------- *)

let TR_MATRIX_APPROX_PI_KRONECKER_MUL = prove
 (`!(r:A ring) (u:I->bool) (mu:I->K->bool) (nu:I->L->bool) (ka:I->M->bool)
    a b.
        FINITE u /\
        (!i. i IN u
             ==> FINITE(nu i) /\ a i IN rmatrix r (mu i) (nu i) /\
                 b i IN rmatrix r (nu i) (ka i))
        ==> tr_matrix_approx_pi_kronecker r u mu ka
              (\i. rmatrix_mul r (mu i) (nu i) (ka i) (a i) (b i)) =
            rmatrix_mul r (cartesian_product u mu) (cartesian_product u nu)
              (cartesian_product u ka)
              (tr_matrix_approx_pi_kronecker r u mu nu a)
              (tr_matrix_approx_pi_kronecker r u nu ka b)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RMATRIX_EQ THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`; `cartesian_product (u:I->bool) (mu:I->K->bool)`;
    `cartesian_product (u:I->bool) (ka:I->M->bool)`] THEN
  REWRITE_TAC[TR_MATRIX_APPROX_PI_KRONECKER_IN_RMATRIX; RMATRIX_MUL] THEN
  MAP_EVERY X_GEN_TAC [`x:I->K`; `z:I->M`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[TR_MATRIX_APPROX_PI_KRONECKER_APPLY; RMATRIX_MUL_COMPONENT] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_CARTESIAN_PRODUCT]) THEN
  TRANS_TAC EQ_TRANS
   `ring_product r u (\i. ring_sum r ((nu:I->L->bool) i)
      (\l. ring_mul r ((a:I->K->L->A) i ((x:I->K) i) l)
                      ((b:I->L->M->A) i l ((z:I->M) i))))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RMATRIX_MUL_COMPONENT];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `u:I->bool`; `nu:I->L->bool`;
    `\i l. ring_mul r ((a:I->K->L->A) i ((x:I->K) i) l)
                      ((b:I->L->M->A) i l ((z:I->M) i))`]
   RING_SUM_PRODUCT_CARTESIAN_PRODUCT) THEN
  ASM_SMT_TAC[RING_MUL; RING_SUM_EQ; IN_CARTESIAN_PRODUCT; RING_PRODUCT_MUL;
    RMATRIX_ENTRY]);;

(* Helpers: finiteness of the product index set, and the product of the      *)
(* family with its inverses.                                                 *)

let TR_MATRIX_APPROX_PI_KRONECKER_MUL_RINV = prove
 (`!(r:A ring) (u:I->bool) (mu:I->K->bool) a.
        FINITE u /\
        (!i. i IN u
             ==> FINITE(mu i) /\ a i IN rmatrix r (mu i) (mu i) /\
                 ring_unit r (ring_det r (mu i) (a i)))
        ==> rmatrix_mul r (cartesian_product u mu) (cartesian_product u mu)
              (cartesian_product u mu)
              (tr_matrix_approx_pi_kronecker r u mu mu a)
              (tr_matrix_approx_pi_kronecker r u mu mu
                 (\i. rmatrix_inv r (mu i) (a i))) =
            rmatrix_1 r (cartesian_product u mu)`,
  ASM_SMT_TAC[TR_MATRIX_APPROX_PI_KRONECKER_MUL; RMATRIX_INV;
    TR_MATRIX_APPROX_PI_KRONECKER_ENTRIES_EQ; RMATRIX_MUL_RINV;
    TR_MATRIX_APPROX_PI_KRONECKER_ONE]);;

let TR_MATRIX_APPROX_IS_UNIT_PI_KRONECKER = prove
 (`!(r:A ring) (u:I->bool) (mu:I->K->bool) a.
        FINITE u /\
        (!i. i IN u
             ==> FINITE(mu i) /\ a i IN rmatrix r (mu i) (mu i) /\
                 ring_unit r (ring_det r (mu i) (a i)))
        ==> ring_unit r (ring_det r (cartesian_product u mu)
                                    (tr_matrix_approx_pi_kronecker r u mu mu a))`,
  ASM_SMT_TAC[RMATRIX_RINV_UNIQUE; FINITE_CARTESIAN_PRODUCT_FINITE;
    TR_MATRIX_APPROX_PI_KRONECKER_IN_RMATRIX;
    TR_MATRIX_APPROX_PI_KRONECKER_MUL_RINV]);;

(* ------------------------------------------------------------------------- *)
(* Multilinearity in the factors.                                            *)
(* ------------------------------------------------------------------------- *)

(* Helper: a product of sums of two terms expanded over the subsets of the   *)
(* index set.                                                                *)

let TR_MATRIX_APPROX_PI_KRONECKER_RING_PRODUCT_ADD = prove
 (`!(r:A ring) (u:I->bool) (f:I->A) g.
        FINITE u /\
        (!i. i IN u ==> f i IN ring_carrier r /\ g i IN ring_carrier r)
        ==> ring_product r u (\i. ring_add r (f i) (g i)) =
            ring_sum r {j | j SUBSET u}
              (\j. ring_product r u (\i. if i IN j then f i else g i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `u:I->bool`; `\i:I. {T,F}`;
    `\(i:I) b. if b then (f:I->A) i else g i`]
   RING_SUM_PRODUCT_CARTESIAN_PRODUCT) THEN
  ASM_SIMP_TAC[FINITE_INSERT; FINITE_EMPTY; FORALL_BOOL_THM] THEN
  SUBGOAL_THEN
   `cartesian_product (u:I->bool) (\i. {T,F}) =
    IMAGE (\j. RESTRICTION u (\i. i IN j)) {j | j SUBSET u}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM; IN_CARTESIAN_PRODUCT; IN_INSERT;
                NOT_IN_EMPTY; EXCLUDED_MIDDLE; EXTENSIONAL] THEN
    X_GEN_TAC `mu:I->bool` THEN EQ_TAC THENL
     [DISCH_TAC THEN EXISTS_TAC `{i:I | i IN u /\ mu i}` THEN
      REWRITE_TAC[FUN_EQ_THM; RESTRICTION; IN_ELIM_THM; SUBSET] THEN
      ASM_MESON_TAC[];
      STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION]];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM; FUN_EQ_THM; RESTRICTION] THEN SET_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC(MESON[] `a = a' /\ b = b' ==> a = b ==> b':A = a'`) THEN
  ASM_SMT_TAC[RING_SUM_EQ; o_THM; RING_PRODUCT_EQ; RESTRICTION;
    RING_SUM_2]);;

let TR_MATRIX_APPROX_PI_KRONECKER_MULTI_ADD_UNIV = prove
 (`!(r:A ring) (u:I->bool) (mu:I->K->bool) (nu:I->L->bool) a b.
        FINITE u /\
        (!i. i IN u
             ==> a i IN rmatrix r (mu i) (nu i) /\ b i IN rmatrix r (mu i) (nu i))
        ==> tr_matrix_approx_pi_kronecker r u mu nu
              (\i. rmatrix_add r (mu i) (nu i) (a i) (b i)) =
            rmatrix_sum r (cartesian_product u mu) (cartesian_product u nu)
              {j | j SUBSET u}
              (\j. tr_matrix_approx_pi_kronecker r u mu nu
                     (\i. if i IN j then a i else b i))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RMATRIX_EQ THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`; `cartesian_product (u:I->bool) (mu:I->K->bool)`;
    `cartesian_product (u:I->bool) (nu:I->L->bool)`] THEN
  REWRITE_TAC[TR_MATRIX_APPROX_PI_KRONECKER_IN_RMATRIX; RMATRIX_SUM] THEN
  MAP_EVERY X_GEN_TAC [`x:I->K`; `y:I->L`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RMATRIX_SUM_COMPONENT; TR_MATRIX_APPROX_PI_KRONECKER_APPLY] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_CARTESIAN_PRODUCT]) THEN
  SUBGOAL_THEN
   `!i. i IN u
        ==> (a:I->K->L->A) i ((x:I->K) i) ((y:I->L) i) IN ring_carrier r /\
            (b:I->K->L->A) i (x i) (y i) IN ring_carrier r`
  ASSUME_TAC THENL [ASM_SMT_TAC[RMATRIX_ENTRY]; ALL_TAC] THEN
  ASM_SIMP_TAC[RMATRIX_ADD_COMPONENT;
    TR_MATRIX_APPROX_PI_KRONECKER_RING_PRODUCT_ADD; COND_RATOR]);;
