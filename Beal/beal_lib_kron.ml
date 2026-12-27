(* ========================================================================= *)
(* Supplement to Tensor/tr_matrix_approx_pi_kronecker.ml: the Kronecker      *)
(* product of diagonal matrices and the action of a Kronecker product on a   *)
(* Kronecker product of vectors.                                             *)
(*                                                                           *)
(*   tr_matrix_approx_pi_kronecker r u mu nu a                               *)
(*                                    the Kronecker product of the family a  *)
(*                                    of matrices                            *)
(*                                    (Tensor/tr_matrix_approx_defs.ml)      *)
(*   beal_kron_vec r u mu v           the Kronecker product of the family v  *)
(*                                    of vectors                             *)
(*                                                                           *)
(* Encoding: that of Tensor/tr_matrix_approx_pi_kronecker.ml. A family of    *)
(* matrices is a:I->K->L->A over a finite index set u:I->bool, the factor i  *)
(* in rmatrix r (mu i) (nu i); the product is indexed by the sets            *)
(* cartesian_product u mu and cartesian_product u nu of extensional          *)
(* functions. A family of vectors is v:I->K->A; its Kronecker product is the *)
(* vector beal_kron_vec r u mu v of Library/rmatrix.ml (extensional on       *)
(* cartesian_product u mu). Diagonal matrices are rmatrix_diagonal, the      *)
(* action of a matrix on a vector is rmatrix_apply.                          *)
(* The other lemmas on the Kronecker product (products, the unit and units)  *)
(* are in Tensor/tr_matrix_approx_pi_kronecker.ml:                           *)
(* TR_MATRIX_APPROX_PI_KRONECKER_MUL, _ONE,                                  *)
(* TR_MATRIX_APPROX_IS_UNIT_PI_KRONECKER.                                    *)
(* Inputs: Tensor/tr_matrix_approx_pi_kronecker.ml through                   *)
(* Beal/beal_prelude.ml.                                                     *)
(* Used in Beal/beal_degree_action.ml. There the product index sets are      *)
(* coded in idx (ixpi); the proofs transport these statements along the      *)
(* bijection x |-> ixfun u x (TR_BASIC_IXPI_IMAGE).                          *)
(* BEAL_KRON_MUL_VEC uses RING_SUM_PRODUCT_CARTESIAN_PRODUCT (as             *)
(* TR_MATRIX_APPROX_PI_KRONECKER_MUL does).                                  *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 5 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let beal_kron_vec = new_definition
 `beal_kron_vec (r:A ring) (u:I->bool) (mu:I->K->bool) (v:I->K->A) =
    RESTRICTION (cartesian_product u mu)
      (\x. ring_product r u (\i. v i (x i)))`;;

let BEAL_KRON_VEC_APPLY = prove
 (`!(r:A ring) (u:I->bool) (mu:I->K->bool) (v:I->K->A) x.
        x IN cartesian_product u mu
        ==> beal_kron_vec r u mu v x = ring_product r u (\i. v i (x i))`,
  SIMP_TAC[beal_kron_vec; RESTRICTION]);;

let BEAL_KRON_DIAGONAL = prove
 (`!(r:A ring) (u:I->bool) (mu:I->K->bool) (v:I->K->A).
        FINITE u /\
        (!i x. i IN u /\ x IN mu i ==> v i x IN ring_carrier r)
        ==> tr_matrix_approx_pi_kronecker r u mu mu
              (\i. rmatrix_diagonal r (mu i) (v i)) =
            rmatrix_diagonal r (cartesian_product u mu)
              (beal_kron_vec r u mu v)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_matrix_approx_pi_kronecker; rmatrix_diagonal;
              RMATRIX_RESTRICTION_EQ] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_KRON_VEC_APPLY] THEN
  TRANS_TAC EQ_TRANS
   `ring_product r u
      (\i. if (x:I->K) i = y i then (v:I->K->A) i (y i) else ring_0 r)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_CARTESIAN_PRODUCT]) THEN
    ASM_SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  ASM_CASES_TAC `x:I->K = y` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_PRODUCT_ZERO THEN
  ASM_SMT_TAC[CARTESIAN_PRODUCT_EQ_MEMBERS]);;

let BEAL_KRON_MUL_VEC = prove
 (`!(r:A ring) (u:I->bool) (mu:I->K->bool) (nu:I->L->bool) a (v:I->L->A).
        FINITE u /\
        (!i. i IN u
             ==> FINITE (nu i) /\ a i IN rmatrix r (mu i) (nu i) /\
                 (!y. y IN nu i ==> v i y IN ring_carrier r))
        ==> rmatrix_apply r (cartesian_product u mu) (cartesian_product u nu)
              (tr_matrix_approx_pi_kronecker r u mu nu a)
              (beal_kron_vec r u nu v) =
            beal_kron_vec r u mu
              (\i. rmatrix_apply r (mu i) (nu i) (a i) (v i))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rmatrix_apply; beal_kron_vec; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `x:I->K` THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r (cartesian_product (u:I->bool) (nu:I->L->bool))
      (\y. ring_product r u
             (\i. (\i l. ring_mul r ((a:I->K->L->A) i ((x:I->K) i) l)
                                    ((v:I->L->A) i l)) i (y i)))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; TR_MATRIX_APPROX_PI_KRONECKER_APPLY; RESTRICTION;
     RING_PRODUCT_MUL; IN_CARTESIAN_PRODUCT; RMATRIX_ENTRY];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_PRODUCT_CARTESIAN_PRODUCT o
    lhand o snd) THEN
  ASM_SMT_TAC[IN_CARTESIAN_PRODUCT; RING_MUL; RING_PRODUCT_EQ; RESTRICTION;
    RMATRIX_ENTRY]);;

type_invention_error := false;;
