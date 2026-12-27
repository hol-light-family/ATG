(* ========================================================================= *)
(* Intersecting submodularity of diagonal prices is equivalent to the        *)
(* one-site inequality of diminishing increments.                            *)
(*                                                                           *)
(* Encoding: a price is a function delta:(A->bool)->real whose values on     *)
(* infinite sets are irrelevant; every quantification over finite sets       *)
(* carries FINITE. The site type is a type variable.                         *)
(*                                                                           *)
(* Priority: real (prioritize_real).                                         *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 8 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Library/isum.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Diminishing increments and intersecting submodularity.                    *)
(* ------------------------------------------------------------------------- *)

let oai_linear_algebra_spectral_books_diminishing_increments = new_definition
 `oai_linear_algebra_spectral_books_diminishing_increments
    (delta:(A->bool)->real) <=>
    !i a z. FINITE a /\ ~(i = {}) /\ i SUBSET a /\ ~(z IN a)
            ==> delta (z INSERT a) - delta a <= delta (z INSERT i) - delta i`;;

let oai_linear_algebra_spectral_books_intersecting_submodular = new_definition
 `oai_linear_algebra_spectral_books_intersecting_submodular
    (delta:(A->bool)->real) <=>
    !a b. FINITE a /\ FINITE b /\ ~(a INTER b = {})
          ==> delta (a UNION b) + delta (a INTER b) <= delta a + delta b`;;

(* ------------------------------------------------------------------------- *)
(* Diminishing increments for the union with a disjoint finite set.          *)
(* ------------------------------------------------------------------------- *)

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_DIMINISHING_INCREMENTS_UNION = prove
 (`!delta:(A->bool)->real i a s.
        oai_linear_algebra_spectral_books_diminishing_increments delta /\
        FINITE a /\ ~(i = {}) /\ i SUBSET a /\ FINITE s /\ DISJOINT s a
        ==> delta (a UNION s) - delta a <= delta (i UNION s) - delta i`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `DISJOINT (s:A->bool) a` THEN
  UNDISCH_TAC `FINITE (s:A->bool)` THEN
  SPEC_TAC(`s:A->bool`,`s:A->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  CONJ_TAC THENL [REWRITE_TAC[UNION_EMPTY] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`z:A`; `t:A->bool`] THEN
  REWRITE_TAC[DISJOINT_INSERT] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(delta:(A->bool)->real) (a UNION t) - delta a <= delta (i UNION t) - delta i`
  MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i UNION t:A->bool`; `a UNION t:A->bool`; `z:A`] o
    REWRITE_RULE[oai_linear_algebra_spectral_books_diminishing_increments]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_UNION; IN_UNION] THEN ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[SET_RULE `(s:A->bool) UNION (z INSERT t) = z INSERT (s UNION t)`] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Intersecting submodularity is equivalent to diminishing increments.       *)
(* ------------------------------------------------------------------------- *)

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_INTERSECTING_SUBMODULAR_IFF_DIMINISHING_INCREMENTS =
 prove
 (`!delta:(A->bool)->real.
        oai_linear_algebra_spectral_books_intersecting_submodular delta <=>
        oai_linear_algebra_spectral_books_diminishing_increments delta`,
  GEN_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [REWRITE_TAC[oai_linear_algebra_spectral_books_diminishing_increments] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`a:A->bool`; `z INSERT i:A->bool`] o
      REWRITE_RULE[oai_linear_algebra_spectral_books_intersecting_submodular]) THEN
    SUBGOAL_THEN `(a:A->bool) INTER (z INSERT i) = i /\
                  a UNION (z INSERT i) = z INSERT a`
     (fun th -> REWRITE_TAC[th]) THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[FINITE_INSERT] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[FINITE_SUBSET]; REAL_ARITH_TAC];
    REWRITE_TAC[oai_linear_algebra_spectral_books_intersecting_submodular] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`delta:(A->bool)->real`; `a INTER b:A->bool`; `a:A->bool`;
                   `b DIFF a:A->bool`]
      OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_DIMINISHING_INCREMENTS_UNION) THEN
    ASM_SIMP_TAC[FINITE_DIFF; INTER_SUBSET] THEN
    ANTS_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(a INTER b) UNION (b DIFF a) = b:A->bool /\
                  a UNION (b DIFF a) = a UNION b`
     (fun th -> REWRITE_TAC[th]) THENL [SET_TAC[]; REAL_ARITH_TAC]]);;
