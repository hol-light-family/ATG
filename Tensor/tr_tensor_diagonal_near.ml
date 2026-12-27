(* ------------------------------------------------------------------------- *)
(* Scalar approximation modulo even integers (closeness modulo 2 with an     *)
(* absolute error), for the two-phase numerical diagonal.                    *)
(*                                                                           *)
(* Sums are over finite sets (FINITE hypotheses). The integer z in the       *)
(* definition of tr_tensor_diagonal_near is cast with real_of_int.           *)
(* Priority: prioritize_real.                                                *)
(* ------------------------------------------------------------------------- *)
(* Pruned for this repository: 17 of the 20 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let tr_tensor_diagonal_near = new_definition
 `tr_tensor_diagonal_near e (x:real) y <=> ?z:int. abs (x - y - &2 * real_of_int z) <= e`;;

let tr_tensor_diagonal_err = new_definition
 `tr_tensor_diagonal_err n = inv (&2 pow n)`;;

let TR_TENSOR_DIAGONAL_ERR_POS = prove
 (`!n. &0 < tr_tensor_diagonal_err n`,
  SIMP_TAC[tr_tensor_diagonal_err; REAL_LT_INV_EQ; REAL_POW_LT; REAL_OF_NUM_LT; ARITH]);;

let TR_TENSOR_DIAGONAL_ERR_NONNEG = prove
 (`!n. &0 <= tr_tensor_diagonal_err n`,
  SIMP_TAC[TR_TENSOR_DIAGONAL_ERR_POS; REAL_LT_IMP_LE]);;

let TR_TENSOR_DIAGONAL_ERR_ANTI = prove
 (`!m n. m <= n ==> tr_tensor_diagonal_err n <= tr_tensor_diagonal_err m`,
  ASM_SIMP_TAC[tr_tensor_diagonal_err; REAL_LE_INV2; REAL_POW_LT; REAL_POW_MONO; REAL_OF_NUM_LE;
    REAL_OF_NUM_LT; ARITH]);;

let TR_TENSOR_DIAGONAL_TWO_POW_MUL_ERR_ADD = prove
 (`!m n. &2 pow m * tr_tensor_diagonal_err (m + n) = tr_tensor_diagonal_err n`,
  REPEAT GEN_TAC THEN SIMP_TAC[tr_tensor_diagonal_err; REAL_POW_ADD; REAL_INV_MUL; REAL_MUL_ASSOC;
    REAL_MUL_RINV; REAL_POW_EQ_0; REAL_OF_NUM_EQ; ARITH; REAL_MUL_LID]);;

let TR_TENSOR_DIAGONAL_MUL_ERR_BUDGET = prove
 (`!n m k c. c <= 2 EXP k /\ k + m <= n ==> &c * tr_tensor_diagonal_err n <= tr_tensor_diagonal_err m`,
  ASM_SMT_TAC[REAL_LE_MUL2; TR_TENSOR_DIAGONAL_ERR_NONNEG;
    TR_TENSOR_DIAGONAL_ERR_ANTI; REAL_OF_NUM_POW; TR_TENSOR_DIAGONAL_TWO_POW_MUL_ERR_ADD]);;

let TR_TENSOR_DIAGONAL_NEAR_OF_ABS = prove
 (`!e x y. abs (x - y) <= e ==> tr_tensor_diagonal_near e x y`,
  ASM_SMT_TAC[tr_tensor_diagonal_near; int_of_num_th; REAL_SUB_RZERO]);;

let TR_TENSOR_DIAGONAL_NEAR_REFL = prove
 (`!x. tr_tensor_diagonal_near (&0) x x`,
  GEN_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_NEAR_OF_ABS THEN REAL_ARITH_TAC);;

let TR_TENSOR_DIAGONAL_NEAR_MONO = prove
 (`!e d x y. tr_tensor_diagonal_near e x y /\ e <= d ==> tr_tensor_diagonal_near d x y`,
  REWRITE_TAC[tr_tensor_diagonal_near] THEN MESON_TAC[REAL_LE_TRANS]);;

let TR_TENSOR_DIAGONAL_NEAR_RELAX = prove
 (`!n m x y. tr_tensor_diagonal_near (tr_tensor_diagonal_err n) x y /\ m <= n ==> tr_tensor_diagonal_near (tr_tensor_diagonal_err m) x y`,
  MESON_TAC[TR_TENSOR_DIAGONAL_NEAR_MONO; TR_TENSOR_DIAGONAL_ERR_ANTI]);;

let TR_TENSOR_DIAGONAL_NEAR_TRANS = prove
 (`!e d x y z. tr_tensor_diagonal_near e x y /\ tr_tensor_diagonal_near d y z ==> tr_tensor_diagonal_near (e + d) x z`,
  REWRITE_TAC[tr_tensor_diagonal_near] THEN ASM_SMT_TAC[int_add_th]);;

let TR_TENSOR_DIAGONAL_NEAR_TRANS_BUDGET = prove
 (`!m n k x y z.
     tr_tensor_diagonal_near (tr_tensor_diagonal_err m) x y /\ tr_tensor_diagonal_near (tr_tensor_diagonal_err n) y z /\ k < m /\ k < n
     ==> tr_tensor_diagonal_near (tr_tensor_diagonal_err k) x z`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_NEAR_MONO THEN
  EXISTS_TAC `tr_tensor_diagonal_err (k + 1) + tr_tensor_diagonal_err (k + 1)` THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_NEAR_TRANS; TR_TENSOR_DIAGONAL_NEAR_RELAX;
    TR_TENSOR_DIAGONAL_TWO_POW_MUL_ERR_ADD]);;

let TR_TENSOR_DIAGONAL_NEAR_ADD = prove
 (`!e d x y x' y'.
     tr_tensor_diagonal_near e x y /\ tr_tensor_diagonal_near d x' y' ==> tr_tensor_diagonal_near (e + d) (x + x') (y + y')`,
  REWRITE_TAC[tr_tensor_diagonal_near] THEN REPEAT GEN_TAC THEN
  ASM_SMT_TAC[int_add_th]);;

let TR_TENSOR_DIAGONAL_NEAR_SUM = prove
 (`!(s:K->bool) e f g.
     FINITE s /\ (!i. i IN s ==> tr_tensor_diagonal_near (e i) (f i) (g i))
     ==> tr_tensor_diagonal_near (sum s e) (sum s f) (sum s g)`,
  GEN_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  SPEC_TAC(`s:K->bool`,`s:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[SUM_CLAUSES; TR_TENSOR_DIAGONAL_NEAR_REFL; TR_TENSOR_DIAGONAL_NEAR_ADD; IN_INSERT]);;

let TR_TENSOR_DIAGONAL_NEAR_SUM_BUDGET = prove
 (`!(s:K->bool) f g n m k.
     FINITE s /\ (!i. i IN s ==> tr_tensor_diagonal_near (tr_tensor_diagonal_err n) (f i) (g i)) /\
     CARD s <= 2 EXP k /\ k + m <= n
     ==> tr_tensor_diagonal_near (tr_tensor_diagonal_err m) (sum s f) (sum s g)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_NEAR_MONO THEN
  EXISTS_TAC `sum (s:K->bool) (\i. tr_tensor_diagonal_err n)` THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_NEAR_SUM; SUM_CONST; TR_TENSOR_DIAGONAL_MUL_ERR_BUDGET]);;

let TR_TENSOR_DIAGONAL_NEAR_DIAG = prove
 (`!e x y. tr_tensor_diagonal_near e x y /\ x = &1 + y ==> &1 <= e`,
  ASM_SMT_TAC[tr_tensor_diagonal_near]);;
