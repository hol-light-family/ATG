(* ========================================================================= *)
(* Coefficient extraction in multi-index order, with the coefficients of     *)
(* sums, products, constants, variables and monomials.                       *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Multivariate polynomials are those of Library/ringtheory.ml: over a     *)
(*   ring r with variables in a set s:V->bool, p:(V->num)->A in              *)
(*   ring_carrier(poly_ring r s); a multi-index is a function m:V->num (of   *)
(*   finite support, monomial_vars m). The coefficient of p at m is the      *)
(*   application p m, with no constant of its own; the variable i is         *)
(*   poly_var r i, the constant a is poly_const r a, 0 and 1 are poly_0 r    *)
(*   and poly_1 r, the multi-index that is 1 at i and 0 elsewhere is         *)
(*   monomial_var i, the zero multi-index is monomial_1, m lowered by 1 at   *)
(*   i is monomial_div m (monomial_var i) and the sum over the antidiagonal  *)
(*   is the sum over the pairs with monomial_mul m1 m2 = m. Most of the      *)
(*   theorems are then definitional.                                         *)
(* - The monomial with multi-index n and coefficient a is the constant       *)
(*   tr_mv_polynomial_monomial r n a.                                        *)
(* - Scalar actions: there is no general action on polynomials. The action   *)
(*   of a ring element a is multiplication by poly_const r a                 *)
(*   (TR_MV_POLYNOMIAL_COEFF_C_MUL_APPLY).                                   *)
(* - The image of p under a map f of the coefficients is f o p (a ring       *)
(*   homomorphism of the polynomial rings for a ring homomorphism f,         *)
(*   RING_HOMOMORPHISM_POLY_RINGS of Library/ringtheory.ml).                 *)
(* Priority: prioritize_num, multi-indices are natural numbers.              *)
(* ========================================================================= *)
(* Pruned for this repository: 13 of the 16 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Library/ringtheory.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

let tr_mv_polynomial_monomial = new_definition
 `tr_mv_polynomial_monomial (r:A ring) (n:V->num) a =
        \m. if m = n then a else ring_0 r`;;

let TR_MV_POLYNOMIAL_MONOMIAL_IN_POLY_RING = prove
 (`!(r:A ring) (s:V->bool) n a.
        a IN ring_carrier r /\ FINITE(monomial_vars n) /\
        monomial_vars n SUBSET s
        ==> tr_mv_polynomial_monomial r n a IN ring_carrier(poly_ring r s)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[RING_CARRIER_POLY_RING; IN_ELIM_THM;
              tr_mv_polynomial_monomial] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0];
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{n:V->num}` THEN
    REWRITE_TAC[FINITE_SING; SUBSET; IN_ELIM_THM; IN_SING] THEN MESON_TAC[];
    ASM_SMT_TAC[monomial]]);;

let TR_MV_POLYNOMIAL_COEFF_ADD_APPLY = prove
 (`!(r:A ring) p q (m:V->num).
        poly_add r p q m = ring_add r (p m) (q m)`,
  REWRITE_TAC[poly_add]);;

let TR_MV_POLYNOMIAL_COEFF_ZERO_APPLY = prove
 (`!(r:A ring) (m:V->num). poly_0 r m = ring_0 r`,
  REWRITE_TAC[poly_0; poly_const; COND_ID]);;

let TR_MV_POLYNOMIAL_COEFF_X_APPLY = prove
 (`!(r:A ring) (i:V) m.
        poly_var r i m = if monomial_var i = m then ring_1 r else ring_0 r`,
  REWRITE_TAC[poly_var] THEN REWRITE_TAC[EQ_SYM_EQ]);;

let TR_MV_POLYNOMIAL_COEFF_MONOMIAL_APPLY = prove
 (`!(r:A ring) (n:V->num) a m.
        tr_mv_polynomial_monomial r n a m = if n = m then a else ring_0 r`,
  REWRITE_TAC[tr_mv_polynomial_monomial] THEN REWRITE_TAC[EQ_SYM_EQ]);;

let TR_MV_POLYNOMIAL_COEFF_MUL_APPLY = prove
 (`!(r:A ring) p q (m:V->num).
        poly_mul r p q m =
        ring_sum r {(m1,m2) | monomial_mul m1 m2 = m}
                   (\(m1,m2). ring_mul r (p m1) (q m2))`,
  REWRITE_TAC[poly_mul]);;

let TR_MV_POLYNOMIAL_COEFF_SUB_APPLY = prove
 (`!(r:A ring) p q (m:V->num).
        poly_sub r p q m = ring_sub r (p m) (q m)`,
  REWRITE_TAC[poly_sub]);;

let TR_MV_POLYNOMIAL_COEFF_ONE_APPLY = prove
 (`!(r:A ring) (m:V->num).
        poly_1 r m = if monomial_1 = m then ring_1 r else ring_0 r`,
  REWRITE_TAC[poly_1; poly_const] THEN REWRITE_TAC[EQ_SYM_EQ]);;

let TR_MV_POLYNOMIAL_COEFF_SUM_APPLY = prove
 (`!(r:A ring) (s:V->bool) (k:I->bool) f m.
        FINITE k /\ (!i. i IN k ==> f i IN ring_carrier(poly_ring r s))
        ==> ring_sum (poly_ring r s) k f m = ring_sum r k (\i. f i m)`,
  SIMP_TAC[POLY_SUM]);;

let TR_MV_POLYNOMIAL_COEFF_C_APPLY = prove
 (`!(r:A ring) a (m:V->num).
        poly_const r a m = if monomial_1 = m then a else ring_0 r`,
  REWRITE_TAC[poly_const] THEN REWRITE_TAC[EQ_SYM_EQ]);;

let TR_MV_POLYNOMIAL_COEFF_C_MUL_APPLY = prove
 (`!(r:A ring) (s:V->bool) a p m.
        a IN ring_carrier r /\ p IN ring_carrier(poly_ring r s)
        ==> poly_mul r (poly_const r a) p m = ring_mul r a (p m)`,
  REWRITE_TAC[POLY_RING_CLAUSES; IN_ELIM_THM] THEN
  SIMP_TAC[POLY_MUL_CONST]);;

let TR_MV_POLYNOMIAL_COEFF_X_MUL_APPLY = prove
 (`!(r:A ring) (s:V->bool) i p m.
        p IN ring_carrier(poly_ring r s)
        ==> poly_mul r (poly_var r i) p m =
            if ~(m i = 0) then p (monomial_div m (monomial_var i))
            else ring_0 r`,
  REWRITE_TAC[POLY_RING_CLAUSES; IN_ELIM_THM] THEN
  SIMP_TAC[POLY_VAR_MUL] THEN ASM_SMT_TAC[monomial_divides; monomial_var]);;
