(* ========================================================================= *)
(* Tensor products of approximations: the rank bound of a finite Kronecker   *)
(* product (TR_MATRIX_APPROX_LOW_RANK_PI_KRONECKER).                         *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Families as in Tensor/tr_matrix_approx_pi_kronecker.ml (u:I->bool       *)
(*   finite, factor i over mu i and nu i), matrices as in                    *)
(*   Tensor/tr_matrix_approx_basic.ml. Products over the family are          *)
(*   product u (real).                                                       *)
(* - TR_MATRIX_APPROX_LOW_RANK_PI_KRONECKER is proved from the factorization *)
(*   of Tensor/tr_matrix_approx_defs.ml, over any ring.                      *)
(* Priority: prioritize_real, mostly real bounds.                            *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 15 theorems of this file are kept.   *)

type_invention_error := false;;
needs "Tensor/tr_matrix_approx_pi_kronecker.ml";;
needs "Tensor/tr_shared_kronecker_rank.ml";;
needs "Tensor/tr_matrix_approx_factor.ml";;
needs "Tensor/tr_matrix_approx_basic.ml";;
needs "Tensor/tr_mumford_tate_l_tape.ml";;
needs "Tensor/tr_shared_kronecker_rank.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Rank bounds of finite Kronecker products.                                 *)
(* ------------------------------------------------------------------------- *)

(* Helper: size of a finite cartesian product (the library's                 *)
(* FINITE_CARTESIAN_PRODUCT_FINITE and CARD_CARTESIAN_PRODUCT in one).       *)

let TR_MATRIX_APPROX_TENSOR_CARD_CARTESIAN_PRODUCT = prove
 (`!k (s:K->A->bool).
        FINITE k /\ (!i. i IN k ==> FINITE(s i))
        ==> FINITE(cartesian_product k s) /\
            CARD(cartesian_product k s) = nproduct k (\i. CARD(s i))`,
  SIMP_TAC[FINITE_CARTESIAN_PRODUCT_FINITE; CARD_CARTESIAN_PRODUCT]);;

let TR_MATRIX_APPROX_LOW_RANK_PI_KRONECKER = prove
 (`!(r:A ring) (u:I->bool) (mu:I->K->bool) (nu:I->L->bool) (rk:I->real) a.
        FINITE u /\
        (!i. i IN u ==> tr_matrix_approx_low_rank r (mu i) (nu i) (rk i) (a i))
        ==> tr_matrix_approx_low_rank r
              (cartesian_product u mu) (cartesian_product u nu) (product u rk)
              (tr_matrix_approx_pi_kronecker r u mu nu a)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o REWRITE_RULE[tr_matrix_approx_low_rank; RIGHT_IMP_EXISTS_THM;
                          SKOLEM_THM])) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(INST_TYPE [`:I->num`,`:M`]
    TR_MATRIX_APPROX_BASIC_LOW_RANK_FACTOR) THEN
  MAP_EVERY EXISTS_TAC
   [`cartesian_product u (\i. {k:num | k < (d:I->num) i})`;
    `tr_matrix_approx_pi_kronecker r u (mu:I->K->bool)
       (\i. {k:num | k < (d:I->num) i}) (b:I->K->num->A)`;
    `tr_matrix_approx_pi_kronecker r u (\i. {k:num | k < (d:I->num) i})
       (nu:I->L->bool) (c:I->num->L->A)`] THEN
  ASM_SIMP_TAC[TR_MATRIX_APPROX_PI_KRONECKER_IN_RMATRIX;
    TR_MATRIX_APPROX_TENSOR_CARD_CARTESIAN_PRODUCT; FINITE_NUMSEG_LT;
    CARD_NUMSEG_LT] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_OF_NUM_NPRODUCT; PRODUCT_LE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM TR_MATRIX_APPROX_PI_KRONECKER_MUL; FINITE_NUMSEG_LT] THEN
  ASM_SMT_TAC[TR_MATRIX_APPROX_PI_KRONECKER_ENTRIES_EQ]);;
