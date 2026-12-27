(* ========================================================================= *)
(* Coordinates of polynomials of total degree at most d: the number of       *)
(* monomials of degree at most d in a finite set s of variables is the       *)
(* binomial coefficient of d + CARD s over CARD s                            *)
(* (TR_POLY_ACTION_MON_CARD), and a polynomial of degree at most d is the    *)
(* polynomial with its coordinates (TR_POLY_ACTION_FROM_COEFFS_COEFF_VEC).   *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Polynomials, monomials and the set tr_poly_action_mon s d as in         *)
(*   Tensor/tr_shared_poly_action_defs.ml.                                   *)
(* - The coordinate vector of a polynomial p is the coefficient function p   *)
(*   itself, read on tr_poly_action_mon s d, so it has no HOL constant.      *)
(*   tr_poly_action_from_coeffs r s d c is the polynomial with coefficient   *)
(*   c m at the monomials m of tr_poly_action_mon s d and 0 elsewhere. It    *)
(*   is the sum of its monomials (TR_POLY_ACTION_FROM_COEFFS_APPLY, a        *)
(*   ring_sum in poly_ring r s of the tr_mv_polynomial_monomial r m (c m)).  *)
(* Priority: num, multi-indices and degrees are natural numbers.             *)
(* ========================================================================= *)
(* Pruned for this repository: 7 of the 10 theorems of this file are kept.   *)

type_invention_error := false;;
needs "Tensor/tr_shared_poly_action_defs.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

let TR_POLY_ACTION_MON_EMPTY = prove
 (`!d. tr_poly_action_mon ({}:V->bool) d = {monomial_1}`,
  REWRITE_TAC[tr_poly_action_mon; EXTENSION; IN_ELIM_THM; IN_SING; monomial;
              SUBSET_EMPTY; MONOMIAL_VARS_EQ_EMPTY] THEN
  MESON_TAC[MONOMIAL_VARS_EQ_EMPTY; FINITE_EMPTY; MONOMIAL_DEG_1; LE_0]);;

let TR_POLY_ACTION_MON_ZERO = prove
 (`!s:V->bool. tr_poly_action_mon s 0 = {monomial_1}`,
  GEN_TAC THEN
  REWRITE_TAC[tr_poly_action_mon; EXTENSION; IN_ELIM_THM; IN_SING; LE] THEN
  X_GEN_TAC `m:V->num` THEN EQ_TAC THENL
   [REWRITE_TAC[monomial] THEN STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; monomial_1] THEN X_GEN_TAC `i:V` THEN
    MP_TAC(ISPECL [`m:V->num`; `i:V`] MONOMIAL_DEG_GE_COORD) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[monomial; MONOMIAL_DEG_1] THEN
    MESON_TAC[MONOMIAL_VARS_EQ_EMPTY; FINITE_EMPTY; EMPTY_SUBSET]]);;

let TR_POLY_ACTION_MON_INSERT = prove
 (`!(x:V) t e.
        FINITE t /\ ~(x IN t)
        ==> tr_poly_action_mon (x INSERT t) (SUC e) =
            tr_poly_action_mon t (SUC e) UNION
            IMAGE (\m:V->num. monomial_mul m (monomial_var x))
                  (tr_poly_action_mon (x INSERT t) e)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EXTENSION; IN_UNION; IN_IMAGE] THEN
  X_GEN_TAC `m:V->num` THEN REWRITE_TAC[tr_poly_action_mon; IN_ELIM_THM] THEN
  REWRITE_TAC[monomial] THEN EQ_TAC THENL
   [STRIP_TAC THEN ASM_CASES_TAC `(m:V->num) x = 0` THENL
     [DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `monomial_vars (m:V->num) SUBSET x INSERT t` THEN
      REWRITE_TAC[SUBSET; IN_INSERT; monomial_vars; IN_ELIM_THM] THEN
      ASM_MESON_TAC[];
      DISJ2_TAC THEN
      EXISTS_TAC `monomial_div (m:V->num) (monomial_var x)` THEN
      SUBGOAL_THEN
       `monomial_mul (monomial_div (m:V->num) (monomial_var x))
                     (monomial_var x) = m`
      ASSUME_TAC THENL
       [ASM_SMT_TAC[monomial_mul; monomial_div; monomial_var; FUN_EQ_THM];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `monomial_vars (monomial_div (m:V->num) (monomial_var x)) SUBSET
        monomial_vars m`
      ASSUME_TAC THENL
       [REWRITE_TAC[SUBSET; monomial_vars; monomial_div; IN_ELIM_THM] THEN
        ARITH_TAC;
        ALL_TAC] THEN
      ASM_SMT_TAC[FINITE_SUBSET; MONOMIAL_DEG_MUL; MONOMIAL;
        MONOMIAL_VARS_VAR; FINITE_SING; MONOMIAL_DEG_VAR]];
    ASM_SMT_TAC[MONOMIAL_VARS_MUL; MONOMIAL_VARS_VAR; FINITE_UNION; FINITE_SING;
      MONOMIAL_DEG_MUL; MONOMIAL; MONOMIAL_DEG_VAR]]);;

let TR_POLY_ACTION_MON_CARD = prove
 (`!(s:V->bool) d.
        FINITE s
        ==> CARD (tr_poly_action_mon s d) = binom(d + CARD s,CARD s)`,
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[TR_POLY_ACTION_MON_EMPTY; CARD_SING; CARD_CLAUSES; binom];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:V`; `t:V->bool`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[CARD_CLAUSES] THEN INDUCT_TAC THENL
   [REWRITE_TAC[TR_POLY_ACTION_MON_ZERO; CARD_SING; ADD_CLAUSES; BINOM_REFL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_POLY_ACTION_MON_INSERT] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) CARD_UNION o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_POLY_ACTION_MON_FINITE; FINITE_INSERT; FINITE_IMAGE] THEN
    REWRITE_TAC[EXTENSION; IN_INTER; NOT_IN_EMPTY; IN_IMAGE] THEN
    X_GEN_TAC `m:V->num` THEN
    REWRITE_TAC[tr_poly_action_mon; IN_ELIM_THM; monomial] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
      (X_CHOOSE_THEN `n:V->num` (CONJUNCTS_THEN2 SUBST_ALL_TAC
        STRIP_ASSUME_TAC))) THEN
    UNDISCH_TAC
     `monomial_vars (monomial_mul (n:V->num) (monomial_var x)) SUBSET t` THEN
    REWRITE_TAC[SUBSET; monomial_vars; monomial_mul; monomial_var;
                IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `x:V`) THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[CARD_IMAGE_INJ; TR_POLY_ACTION_MON_FINITE; FINITE_INSERT;
    monomial_mul; FUN_EQ_THM; binom]);;

let tr_poly_action_from_coeffs = new_definition
 `tr_poly_action_from_coeffs (r:A ring) (s:V->bool) d (c:(V->num)->A) =
        \m. if m IN tr_poly_action_mon s d then c m else ring_0 r`;;

let TR_POLY_ACTION_FROM_COEFFS_APPLY = prove
 (`!(r:A ring) (s:V->bool) d (c:(V->num)->A).
        FINITE s /\
        (!m. m IN tr_poly_action_mon s d ==> c m IN ring_carrier r)
        ==> tr_poly_action_from_coeffs r s d c =
            ring_sum (poly_ring r s) (tr_poly_action_mon s d)
                     (\m. tr_mv_polynomial_monomial r m (c m))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `m:V->num` THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TR_MV_POLYNOMIAL_COEFF_SUM_APPLY o
    rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_POLY_ACTION_MON_FINITE] THEN X_GEN_TAC `n:V->num` THEN
    DISCH_TAC THEN MATCH_MP_TAC TR_MV_POLYNOMIAL_MONOMIAL_IN_POLY_RING THEN
    ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `(n:V->num) IN tr_poly_action_mon s d` THEN
    SIMP_TAC[tr_poly_action_mon; IN_ELIM_THM; monomial];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[TR_MV_POLYNOMIAL_COEFF_MONOMIAL_APPLY] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `ring_sum r (tr_poly_action_mon (s:V->bool) d)
                (\n:V->num. if n = m then (c:(V->num)->A) m else ring_0 r)` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[RING_SUM_EQ]] THEN
  REWRITE_TAC[RING_SUM_DELTA; tr_poly_action_from_coeffs] THEN
  ASM_MESON_TAC[]);;

let TR_POLY_ACTION_FROM_COEFFS_COEFF_VEC = prove
 (`!(r:A ring) (s:V->bool) d (p:(V->num)->A).
        p IN ring_carrier(poly_ring r s) /\ poly_deg r p <= d
        ==> tr_poly_action_from_coeffs r s d p = p`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!m. ~((p:(V->num)->A) m = ring_0 r) ==> m IN tr_poly_action_mon s d`
  ASSUME_TAC THENL
   [X_GEN_TAC `m:V->num` THEN DISCH_TAC THEN
    REWRITE_TAC[tr_poly_action_mon; IN_ELIM_THM] THEN CONJ_TAC THENL
     [UNDISCH_TAC `(p:(V->num)->A) IN ring_carrier(poly_ring r s)` THEN
      REWRITE_TAC[RING_CARRIER_POLY_RING; IN_ELIM_THM] THEN ASM_MESON_TAC[];
      TRANS_TAC LE_TRANS `poly_deg r (p:(V->num)->A)` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONOMIAL_DEG_LE_POLY_DEG THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(p:(V->num)->A) IN ring_carrier(poly_ring r s)` THEN
      SIMP_TAC[POLY_RING; IN_ELIM_THM]];
    REWRITE_TAC[FUN_EQ_THM; tr_poly_action_from_coeffs] THEN
    ASM_MESON_TAC[]]);;
