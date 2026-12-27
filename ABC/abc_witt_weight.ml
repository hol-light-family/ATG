(* ========================================================================= *)
(* Support conditions and real-weighted polynomials: the predicate           *)
(* abc_witt_on_supp (a condition on every monomial of the support), the      *)
(* weighted degree predicates abc_witt_deg (weight at most d), abc_witt_low  *)
(* (weight at least d), abc_witt_high (weight above d, vanishing through     *)
(* weight d) and abc_witt_homog (weight exactly d), the coefficient          *)
(* extraction abc_witt_coeff_l on the left block of variables and the        *)
(* projection abc_witt_keep onto the monomials satisfying a condition.       *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Polynomials as in Tensor/tr_shared_mv_polynomial_coefficient.ml: over a *)
(*   ring r with variables of type V, f:(V->num)->A, the coefficient of the  *)
(*   multi-index m being f m and the support the set of m with f m nonzero.  *)
(*   The predicates make sense for every function f; the lemmas of the       *)
(*   later files assume ring_polynomial r f.                                 *)
(* - The weight of a multi-index m for a real weight w is                    *)
(*   abc_witt_weight w m, the sum over monomial_vars m of the products       *)
(*   m i times w i (a junk value when the support of m is infinite, which    *)
(*   never happens for monomials of a polynomial).                           *)
(* - The ring r is an explicit argument of the predicates (it gives the      *)
(*   zero of the support test): abc_witt_on_supp r P f,                      *)
(*   abc_witt_deg r w d f, abc_witt_low r w d f, abc_witt_high r w d f,      *)
(*   abc_witt_homog r w d f.                                                 *)
(* - Sum types and renaming use the constants of                             *)
(*   Tensor/tr_shared_mv_polynomial_sum.ml: tr_sum_elim (also for weights on *)
(*   V+W), tr_mv_polynomial_rename and tr_mv_polynomial_sum_alg_equiv.       *)
(*   abc_witt_coeff_l m f is the coefficient m of                            *)
(*   tr_mv_polynomial_sum_alg_equiv f (the polynomial n giving f at          *)
(*   tr_sum_elim m n); it needs no ring argument.                            *)
(* - abc_witt_keep r P is defined coefficientwise.                           *)
(* Priority: real (weights).                                                 *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Library/ringtheory.ml";;
needs "Tensor/tr_shared_mv_polynomial_sum.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Weights of multi-indices.                                                 *)
(* ------------------------------------------------------------------------- *)

let abc_witt_weight = new_definition
 `abc_witt_weight (w:V->real) (m:V->num) =
        sum (monomial_vars m) (\i. &(m i) * w i)`;;

(* ------------------------------------------------------------------------- *)
(* Support predicates.                                                       *)
(* ------------------------------------------------------------------------- *)

let abc_witt_on_supp = new_definition
 `abc_witt_on_supp (r:A ring) (P:(V->num)->bool) (f:(V->num)->A) <=>
        !m. ~(f m = ring_0 r) ==> P m`;;

let abc_witt_deg = new_definition
 `abc_witt_deg (r:A ring) (w:V->real) (d:real) (f:(V->num)->A) <=>
        abc_witt_on_supp r (\m. abc_witt_weight w m <= d) f`;;

let abc_witt_low = new_definition
 `abc_witt_low (r:A ring) (w:V->real) (d:real) (f:(V->num)->A) <=>
        abc_witt_on_supp r (\m. d <= abc_witt_weight w m) f`;;

let abc_witt_high = new_definition
 `abc_witt_high (r:A ring) (w:V->real) (d:real) (f:(V->num)->A) <=>
        abc_witt_on_supp r (\m. d < abc_witt_weight w m) f`;;

let abc_witt_homog = new_definition
 `abc_witt_homog (r:A ring) (w:V->real) (d:real) (f:(V->num)->A) <=>
        abc_witt_on_supp r (\m. abc_witt_weight w m = d) f`;;

(* ------------------------------------------------------------------------- *)
(* The coefficient on the left block of two blocks of variables.             *)
(* ------------------------------------------------------------------------- *)

let abc_witt_coeff_l = new_definition
 `abc_witt_coeff_l (m:V->num) (f:((V+W)->num)->A) =
        tr_mv_polynomial_sum_alg_equiv f m`;;

(* ------------------------------------------------------------------------- *)
(* Projection onto the monomials satisfying a condition.                     *)
(* ------------------------------------------------------------------------- *)

let abc_witt_keep = new_definition
 `abc_witt_keep (r:A ring) (P:(V->num)->bool) (f:(V->num)->A) =
        \m. if P m then f m else ring_0 r`;;
