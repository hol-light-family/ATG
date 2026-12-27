(* ========================================================================= *)
(* The set tr_poly_action_mon s d of the monomials of degree at most d in    *)
(* the variables s, its finiteness and the bound (d + 1) to the power CARD s *)
(* on its size, and the column tr_poly_action_eval_vec of the values of the  *)
(* monomials at a point.                                                     *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Polynomials and monomials as in                                         *)
(*   Tensor/tr_shared_mv_polynomial_coefficient.ml. tr_poly_action_mon s d   *)
(*   is the set of the monomials m:V->num in the variables s:V->bool         *)
(*   (monomial s m: finite support inside s) with monomial_deg m at most d.  *)
(*   Its elements are the multi-indices themselves; the zero multi-index is  *)
(*   monomial_1. The set is finite for finite s (TR_POLY_ACTION_MON_FINITE). *)
(* - tr_poly_action_eval_vec r x is a function on monomials, the product of  *)
(*   the powers x i to the m i over the support of m, in the ring r; its     *)
(*   index set tr_poly_action_mon s d is given separately, so d is not an    *)
(*   argument.                                                               *)
(* Priority: num, multi-indices and degrees are natural numbers.             *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/tr_shared_mv_polynomial_coefficient.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

let tr_poly_action_mon = new_definition
 `tr_poly_action_mon (s:V->bool) d =
        {m:V->num | monomial s m /\ monomial_deg m <= d}`;;

let TR_POLY_ACTION_MON_SUBSET_FUNSPACE = prove
 (`!(s:V->bool) d.
        tr_poly_action_mon s d SUBSET
        {m | (!v. v IN s ==> m v IN {i | i < d + 1}) /\
             (!v. ~(v IN s) ==> m v = 0)}`,
  REWRITE_TAC[tr_poly_action_mon; SUBSET; IN_ELIM_THM; monomial;
              monomial_vars] THEN
  ASM_SMT_TAC[MONOMIAL_DEG_GE_COORD; monomial_vars]);;

let TR_POLY_ACTION_MON_FINITE = prove
 (`!(s:V->bool) d. FINITE s ==> FINITE (tr_poly_action_mon s d)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{m | (!v. v IN s ==> m v IN {i | i < d + 1}) /\
                   (!v:V. ~(v IN s) ==> m v = 0)}` THEN
  REWRITE_TAC[TR_POLY_ACTION_MON_SUBSET_FUNSPACE] THEN
  MATCH_MP_TAC FINITE_FUNSPACE THEN ASM_REWRITE_TAC[FINITE_NUMSEG_LT]);;

let TR_POLY_ACTION_MON_CARD_LE = prove
 (`!(s:V->bool) d.
        FINITE s ==> CARD (tr_poly_action_mon s d) <= (d + 1) EXP CARD s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`0`; `d + 1`; `{i | i < d + 1}`; `CARD(s:V->bool)`;
                 `s:V->bool`] HAS_SIZE_FUNSPACE) THEN
  ASM_REWRITE_TAC[HAS_SIZE_NUMSEG_LT; HAS_SIZE] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN MATCH_MP_TAC CARD_SUBSET THEN
  ASM_REWRITE_TAC[TR_POLY_ACTION_MON_SUBSET_FUNSPACE]);;

let tr_poly_action_eval_vec = new_definition
 `tr_poly_action_eval_vec (r:A ring) (x:V->A) (m:V->num) =
        ring_product r (monomial_vars m) (\i. ring_pow r (x i) (m i))`;;
