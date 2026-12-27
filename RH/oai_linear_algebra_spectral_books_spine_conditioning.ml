(* ========================================================================= *)
(* Conditioning a finite family of tips on a spine: the price of adding all  *)
(* tips to a nonempty spine b is at most the price of b plus the sum of the  *)
(* individual increments at b (tips may coincide with each other or with     *)
(* points of the spine).                                                     *)
(*                                                                           *)
(* Encoding: the family of tips is a finite index set k:I->bool with         *)
(* tip:I->A; monotonicity on all finite sets is                              *)
(* (for all s t, FINITE t, s SUBSET t: delta s <= delta t).                  *)
(*                                                                           *)
(* Priority: real (prioritize_real).                                         *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/oai_linear_algebra_spectral_books_increment.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The conditioning bound, with monotonicity on nonempty sets only.          *)
(* ------------------------------------------------------------------------- *)

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_CONDITIONING_UNION_IMAGE_LE_OF_NONEMPTY =
 prove
 (`!delta:(A->bool)->real b k (tip:I->A).
        (!s t. FINITE t /\ ~(s = {}) /\ s SUBSET t ==> delta s <= delta t) /\
        oai_linear_algebra_spectral_books_intersecting_submodular delta /\
        FINITE b /\ ~(b = {}) /\ FINITE k
        ==> delta (b UNION IMAGE tip k) <=
            delta b + sum k (\i. delta (tip i INSERT b) - delta b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `FINITE (k:I->bool)` THEN SPEC_TAC(`k:I->bool`,`k:I->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[IMAGE_CLAUSES; UNION_EMPTY; SUM_CLAUSES; REAL_ADD_RID;
              REAL_LE_REFL] THEN
  MAP_EVERY X_GEN_TAC [`i:I`; `k:I->bool`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SUM_CLAUSES; SET_RULE `(b:A->bool) UNION (x INSERT s) = x INSERT (b UNION s)`]
    THEN
  ASM_CASES_TAC `(tip:I->A) i IN b UNION IMAGE tip k` THENL
   [ASM_SMT_TAC[FINITE_INSERT; FINITE_UNION; FINITE_IMAGE];
    ALL_TAC] THEN
  ASM_SMT_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_INTERSECTING_SUBMODULAR_IFF_DIMINISHING_INCREMENTS;
    oai_linear_algebra_spectral_books_diminishing_increments; SUBSET_UNION; FINITE_UNION;
      FINITE_IMAGE]);;

(* ------------------------------------------------------------------------- *)
(* The conditioning bound for a monotone price, and for the tips alone.      *)
(* ------------------------------------------------------------------------- *)

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_CONDITIONING_UNION_IMAGE_LE = prove
 (`!delta:(A->bool)->real b k (tip:I->A).
        (!s t. FINITE t /\ s SUBSET t ==> delta s <= delta t) /\
        oai_linear_algebra_spectral_books_intersecting_submodular delta /\
        FINITE b /\ ~(b = {}) /\ FINITE k
        ==> delta (b UNION IMAGE tip k) <=
            delta b + sum k (\i. delta (tip i INSERT b) - delta b)`,
  ASM_SMT_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_CONDITIONING_UNION_IMAGE_LE_OF_NONEMPTY]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_CONDITIONING_IMAGE_LE = prove
 (`!delta:(A->bool)->real b k (tip:I->A).
        (!s t. FINITE t /\ s SUBSET t ==> delta s <= delta t) /\
        oai_linear_algebra_spectral_books_intersecting_submodular delta /\
        FINITE b /\ ~(b = {}) /\ FINITE k
        ==> delta (IMAGE tip k) <=
            delta b + sum k (\i. delta (tip i INSERT b) - delta b)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `(delta:(A->bool)->real) (b UNION IMAGE (tip:I->A) k)` THEN
  ASM_SMT_TAC[FINITE_UNION; FINITE_IMAGE;
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_CONDITIONING_UNION_IMAGE_LE]);;
