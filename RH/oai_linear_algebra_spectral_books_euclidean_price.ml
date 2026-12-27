(* ========================================================================= *)
(* The diagonal price laws on an embedded Euclidean patch C, the inputs of   *)
(* the geometric part of the flat diagonal law: monotonicity and             *)
(* intersecting submodularity on all finite sets of sites, and joint         *)
(* convexity, the wire law and the half-perimeter bound inside the patch.    *)
(*                                                                           *)
(* Encoding (the plane, real^2): the laws are the conjunction                *)
(* oai_linear_algebra_spectral_books_diagonal_price_laws_on c delta of       *)
(* five conditions, in the order above; monotonicity on all finite sets is   *)
(* (for all s t, FINITE t, s SUBSET t: delta s <= delta t).                  *)
(*                                                                           *)
(* Priority: real (prioritize_real).                                         *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 5 theorems of this file are kept.    *)

type_invention_error := false;;
needs "RH/oai_linear_algebra_spectral_books_increment.ml";;
needs "RH/oai_linear_algebra_spectral_books_patch_price.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The diagonal price laws on a patch.                                       *)
(* ------------------------------------------------------------------------- *)

let oai_linear_algebra_spectral_books_diagonal_price_laws_on = new_definition
 `oai_linear_algebra_spectral_books_diagonal_price_laws_on
    (c:real^2->bool) (delta:(real^2->bool)->real) <=>
    (!s t. FINITE t /\ s SUBSET t ==> delta s <= delta t) /\
    oai_linear_algebra_spectral_books_intersecting_submodular delta /\
    oai_linear_algebra_spectral_books_jointly_convex_price_on c delta /\
    (!a b. a IN c /\ b IN c ==> delta {a,b} = dist(a,b)) /\
    (!a b d. a IN c /\ b IN c /\ d IN c
             ==> delta {a,b,d} <= (dist(a,b) + dist(b,d) + dist(d,a)) / &2)`;;

(* ------------------------------------------------------------------------- *)
(* The price of a singleton; the price is not negative.                      *)
(* ------------------------------------------------------------------------- *)

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_DIAGONAL_PRICE_LAWS_ON_SINGLETON = prove
 (`!c delta (a:real^2).
        oai_linear_algebra_spectral_books_diagonal_price_laws_on c delta /\
        a IN c
        ==> delta {a} = &0`,
  REWRITE_TAC[oai_linear_algebra_spectral_books_diagonal_price_laws_on] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{a:real^2} = {a,a}` SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[DIST_REFL]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_DIAGONAL_PRICE_LAWS_ON_NONNEG = prove
 (`!c delta s:real^2->bool.
        oai_linear_algebra_spectral_books_diagonal_price_laws_on c delta /\
        FINITE s /\ ~(s = {}) /\ s SUBSET c
        ==> &0 <= delta s`,
  ASM_SMT_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_DIAGONAL_PRICE_LAWS_ON_SINGLETON;
    oai_linear_algebra_spectral_books_diagonal_price_laws_on]);;
