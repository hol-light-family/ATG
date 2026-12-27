(* ========================================================================= *)
(* Bounding the price of an insertion by its price on an inner patch:        *)
(* monotonicity extends the one-site inequality to sites already present,    *)
(* and points of the convex hull can be adjoined to the inner patch.         *)
(*                                                                           *)
(* Encoding: the monotonicity hypothesis on nonempty finite sets is          *)
(* (for all s t, FINITE t, s nonempty, s SUBSET t: delta s <= delta t).      *)
(* OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_PRICE_INCREMENT_LE_OF_SUBSET is for     *)
(* sets of any type, _PRICE_INCREMENT_LE_OF_HULL_PATCH for the plane,        *)
(* real^2.                                                                   *)
(*                                                                           *)
(* Priority: real (prioritize_real).                                         *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Multivariate/convex.ml";;
needs "RH/oai_linear_algebra_spectral_books_increment.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The increment of the price at z is at most its increment on a nonempty    *)
(* subset.                                                                   *)
(* ------------------------------------------------------------------------- *)

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_PRICE_INCREMENT_LE_OF_SUBSET = prove
 (`!delta:(A->bool)->real i a z.
        (!s t. FINITE t /\ ~(s = {}) /\ s SUBSET t ==> delta s <= delta t) /\
        oai_linear_algebra_spectral_books_intersecting_submodular delta /\
        FINITE a /\ ~(i = {}) /\ i SUBSET a
        ==> delta (z INSERT a) - delta a <= delta (z INSERT i) - delta i`,
  ASM_SMT_TAC[FINITE_INSERT; FINITE_SUBSET;
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_INTERSECTING_SUBMODULAR_IFF_DIMINISHING_INCREMENTS;
    oai_linear_algebra_spectral_books_diminishing_increments]);;

(* ------------------------------------------------------------------------- *)
(* The same for a nonempty finite set p in the convex hull of s, when        *)
(* adjoining points of the hull to s does not change the price.              *)
(* ------------------------------------------------------------------------- *)

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_PRICE_INCREMENT_LE_OF_HULL_PATCH = prove
 (`!delta s p (z:real^2).
        (!s t. FINITE t /\ ~(s = {}) /\ s SUBSET t ==> delta s <= delta t) /\
        oai_linear_algebra_spectral_books_intersecting_submodular delta /\
        FINITE s /\
        (!t. FINITE t /\ t SUBSET convex hull s ==> delta (s UNION t) = delta s) /\
        FINITE p /\ ~(p = {}) /\ p SUBSET convex hull s
        ==> delta (z INSERT s) - delta s <= delta (z INSERT p) - delta p`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`delta:(real^2->bool)->real`; `p:real^2->bool`;
                 `s UNION p:real^2->bool`; `z:real^2`]
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_PRICE_INCREMENT_LE_OF_SUBSET) THEN
  ASM_REWRITE_TAC[FINITE_UNION; SUBSET_UNION] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[]) THEN
  MATCH_MP_TAC(REAL_ARITH `a <= b ==> b - d <= e ==> a - d <= e`) THEN
  ASM_SMT_TAC[FINITE_INSERT; FINITE_UNION]);;
