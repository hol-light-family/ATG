(* ========================================================================= *)
(* The weight account after extraction. Weight bounds carry through the      *)
(* two operations on the formal expansion, keeping the terms of low          *)
(* increment weight and dividing by the extracted powers: any auxiliary      *)
(* weight saves the weights of the extracted base slots                      *)
(* (ABC_RESIDUAL_DEG_RESIDUAL); for the scaled slot weights the cost of      *)
(* the increment may be raised from c to c' after keeping the terms          *)
(* through increment weight rho, at the price (c' - c) rho                   *)
(* (ABC_RESIDUAL_DEG_RESIDUAL_SCALED).                                       *)
(*                                                                           *)
(* Encoding (conventions of ABC/abc_residual_formal.ml).                     *)
(* - The weight bound is abc_witt_deg r w d; the sums are over the FINITE    *)
(*   index set t; the weights saved are                                      *)
(*   sum t (\i. &(b i) * w (abc_residual_var_base i)).                       *)
(* - The prime p is odd: prime p /\ ~(p = 2) (the convention of the Witt     *)
(*   ring, ABC/abc_witt_vec.ml); the Witt length is not zero, ~(s = 0); the  *)
(*   hypothesis on f is ring_polynomial r f, which is all the proofs need.   *)
(* - The truncation weight is rho.                                           *)
(* - Proofs: the scaled weight with c' is the one with c plus (c' - c)       *)
(*   times abc_residual_inc_wt p (ABC_RESIDUAL_SCALED_WT_SPLIT_LEMMA); the   *)
(*   terms kept have weight at most rho (ABC_RESIDUAL_KEEP_DEG_LEMMA).       *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_residual_formal.ml";;
needs "ABC/abc_witt_weights_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Weight bounds for the residual.                                           *)
(* ------------------------------------------------------------------------- *)

let ABC_RESIDUAL_DEG_RESIDUAL = prove
 (`!p s (r:A ring) (t:I->bool) e f (w:(I)abc_residual_var#num->real) d rho b.
        prime p /\ ~(p = 2) /\ ~(s = 0) /\ FINITE t /\ ring_polynomial r f /\
        abc_witt_deg r w d (abc_residual_formal p s r t e f)
        ==> abc_witt_deg r w
              (d - sum t (\i. &(b i) * w (abc_residual_var_base i)))
              (abc_residual_residual p s r t rho e b f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_residual_residual] THEN
  MATCH_MP_TAC ABC_WITT_DEG_DIV_AXES THEN ASM_SMT_TAC[POLY_RING_IMP_POLYNOMIAL;
    abc_witt_wp; ABC_RESIDUAL_KEPT_IN_CARRIER; abc_residual_kept;
    ABC_WITT_DEG_KEEP]);;

let ABC_RESIDUAL_SCALED_WT_SPLIT_LEMMA = prove
 (`!p (g:I->real) c c' y.
        abc_witt_scaled_wt p (abc_residual_var_assign g c' y) =
        (\v. abc_witt_scaled_wt p (abc_residual_var_assign g c y) v +
             (c' - c) * abc_residual_inc_wt p v)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; abc_witt_scaled_wt;
              abc_residual_inc_wt] THEN
  MATCH_MP_TAC ABC_RESIDUAL_VAR_INDUCT THEN
  REWRITE_TAC[abc_residual_var_assign] THEN REAL_ARITH_TAC);;

let ABC_RESIDUAL_KEEP_DEG_LEMMA = prove
 (`!(r:A ring) (w:V->real) rho f.
        abc_witt_deg r w rho
          (abc_witt_keep r (\m. abc_witt_weight w m <= rho) f)`,
  ASM_SMT_TAC[abc_witt_deg; abc_witt_on_supp; abc_witt_keep]);;

let ABC_RESIDUAL_DEG_RESIDUAL_SCALED = prove
 (`!p s (r:A ring) (t:I->bool) e f (g:I->real) c c' y d rho b.
        prime p /\ ~(p = 2) /\ ~(s = 0) /\ FINITE t /\ ring_polynomial r f /\
        abc_witt_deg r (abc_witt_scaled_wt p (abc_residual_var_assign g c y))
          d (abc_residual_formal p s r t e f) /\
        c <= c'
        ==> abc_witt_deg r
              (abc_witt_scaled_wt p (abc_residual_var_assign g c' y))
              (d + (c' - c) * rho - sum t (\i. &(b i) * g i))
              (abc_residual_residual p s r t rho e b f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `sum t (\i. &(b i) * (g:I->real) i) =
    sum t (\i. &(b i) *
               abc_witt_scaled_wt p (abc_residual_var_assign g c' y)
                 (abc_residual_var_base i))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[SUM_EQ; abc_witt_scaled_wt; abc_residual_var_base;
     abc_residual_var_assign; abc_witt_wt; real_pow];
    ALL_TAC] THEN
  REWRITE_TAC[abc_residual_residual] THEN
  ONCE_REWRITE_TAC[REAL_ARITH `(x:real) + (y - z) = (x + y) - z`] THEN
  MATCH_MP_TAC ABC_WITT_DEG_DIV_AXES THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_polynomial r
      (abc_residual_kept p s (r:A ring) (t:I->bool) rho e f)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[POLY_RING_IMP_POLYNOMIAL; abc_witt_wp;
      ABC_RESIDUAL_KEPT_IN_CARRIER];
    ASM_REWRITE_TAC[]] THEN
  ONCE_REWRITE_TAC[ABC_RESIDUAL_SCALED_WT_SPLIT_LEMMA] THEN
  ASM_SIMP_TAC[ABC_WITT_DEG_ADD_WEIGHT; ETA_AX; abc_residual_kept;
    ABC_WITT_DEG_KEEP; ABC_WITT_DEG_SCALED; REAL_SUB_LE;
    ABC_RESIDUAL_KEEP_DEG_LEMMA]);;
