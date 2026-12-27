(* ========================================================================= *)
(* Beal's conjecture, the bridge: jet bounds for integers                    *)
(* (BEAL_JBOUND_NATCAST, BEAL_JBOUND_INTCAST, BEAL_JEXACT_SELF,              *)
(* BEAL_JEXACT_NATCAST, BEAL_JEXACT_INTCAST).                                *)
(*                                                                           *)
(* Representation: Beal/beal_cyclic_jets.ml. The p-adic valuation of a       *)
(* natural number n is index p n, that of an integer n is                    *)
(* index p (num_of_int(abs n)).                                              *)
(*                                                                           *)
(* Inputs: Beal/beal_cyclic_jets_valuation.ml,                               *)
(* Beal/beal_cyclic_jets_algebra.ml.                                         *)
(* Proofs: BEAL_JEXACT_NATCAST from n = p^m k with m = index p n: the power  *)
(* of p by BEAL_JEXACT_SELF and BEAL_JEXACT_POW_LOSS, the cofactor by        *)
(* BEAL_JBOUND_NATCAST, the product by BEAL_JBOUND_MUL_LOSS;                 *)
(* BEAL_JEXACT_INTCAST by the two signs.                                     *)
(* Priority: num (real and complex quantities are annotated).                *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_cyclic_jets.ml";;
needs "Beal/beal_cyclic_jets_valuation.ml";;
needs "Beal/beal_cyclic_jets_algebra.ml";;

prioritize_real();;
prioritize_num();;

let BEAL_JBOUND_NATCAST = prove
 (`!p f n. beal_pabs p f ==> beal_jbound p f (Cx(&n)) (&0) (&0)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  INDUCT_TAC THEN ASM_SMT_TAC[BEAL_JBOUND_ZERO; REAL_OF_NUM_SUC; CX_ADD;
    BEAL_JBOUND_ADD; BEAL_JEXACT_BOUND; BEAL_JEXACT_ONE]);;

let BEAL_JBOUND_INTCAST = prove
 (`!p f (n:int).
        beal_pabs p f ==> beal_jbound p f (Cx(real_of_int n)) (&0) (&0)`,
  ASM_SIMP_TAC[FORALL_INT_CASES; int_neg_th; int_of_num_th;
    CX_NEG; BEAL_JBOUND_NATCAST; BEAL_JBOUND_NEG]);;

let BEAL_JEXACT_SELF = prove
 (`!p f. beal_pabs p f ==> beal_jexact p f (Cx(&p)) (&1) (&1 - &1)`,
  ASM_SMT_TAC[BEAL_JBOUND_EXACT; BEAL_JBOUND_NATCAST;
    BEAL_VEXACT_SELF]);;

let BEAL_JEXACT_NATCAST = prove
 (`!p f n. beal_pabs p f /\ ~(n = 0)
           ==> beal_jexact p f (Cx(&n)) (&(index p n)) (&(index p n) - &1)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_JBOUND_EXACT THEN
  EXISTS_TAC `&(index p n) * &1 + &0` THEN
  ASM_SIMP_TAC[BEAL_VEXACT_NATCAST] THEN
  MP_TAC(SPEC_ALL INDEX_DECOMPOSITION) THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` (MP_TAC o CONJUNCT1)) THEN
  ABBREV_TAC `m = index p n` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW; CX_MUL; CX_POW] THEN
  SUBGOAL_THEN `&m - &1 = &m * &1 + &0 - &1` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC BEAL_JBOUND_MUL_LOSS THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_JEXACT_BOUND; BEAL_JEXACT_POW_LOSS; BEAL_JEXACT_SELF];
    ASM_SMT_TAC[BEAL_JBOUND_MONO; BEAL_JBOUND_NATCAST]]);;

let BEAL_JEXACT_INTCAST = prove
 (`!p f (n:int).
        beal_pabs p f /\ ~(n = &0)
        ==> beal_jexact p f (Cx(real_of_int n))
                        (&(index p (num_of_int(abs n))))
                        (&(index p (num_of_int(abs n))) - &1)`,
  ASM_SIMP_TAC[FORALL_INT_CASES; INT_ABS_NEG; INT_ABS_NUM; NUM_OF_INT_OF_NUM;
    INT_NEG_EQ_0; INT_OF_NUM_EQ; int_neg_th; int_of_num_th; CX_NEG;
    BEAL_JEXACT_NEG; BEAL_JEXACT_NATCAST]);;
