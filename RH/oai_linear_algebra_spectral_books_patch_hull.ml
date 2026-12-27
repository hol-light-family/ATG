(* ========================================================================= *)
(* Finite convex hulls inside a convex patch: adjoining points of the convex *)
(* hull of a configuration in the patch leaves a jointly convex, monotone    *)
(* price unchanged.                                                          *)
(*                                                                           *)
(* Encoding (the plane, real^2): the monotonicity hypothesis is for          *)
(* nonempty s, s SUBSET t, t finite and in the patch.                        *)
(*                                                                           *)
(* Priority: real (prioritize_real).                                         *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/oai_linear_algebra_spectral_books_patch_price.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Adjoining one point of the convex hull does not change the price.         *)
(* ------------------------------------------------------------------------- *)

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_JOINTLY_CONVEX_PRICE_ON_PRICE_INSERT_OF_MEM_CONVEX_HULL =
 prove
 (`!c delta s (z:real^2).
        oai_linear_algebra_spectral_books_jointly_convex_price_on c delta /\
        convex c /\
        (!s t. ~(s = {}) /\ s SUBSET t /\ FINITE t /\ t SUBSET c
               ==> delta s <= delta t) /\
        FINITE s /\ ~(s = {}) /\ s SUBSET c /\ z IN convex hull s
        ==> delta (z INSERT s) = delta s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `convex hull s SUBSET (c:real^2->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC HULL_MINIMAL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[FINITE_INSERT]] THEN
  SUBGOAL_THEN
   `convex hull s SUBSET
    (c INTER {w:real^2 | (delta:(real^2->bool)->real) (w INSERT s) <= delta s})`
  MP_TAC THENL [ALL_TAC; REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN ASM_MESON_TAC[]] THEN
  MATCH_MP_TAC HULL_MINIMAL THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[SUBSET; IN_INTER; IN_ELIM_THM; SET_RULE `(x:real^2) IN s ==> x INSERT s = s`]
      THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[convex; IN_INTER; IN_ELIM_THM] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [ASM_SMT_TAC[convex]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`(x:real^2,y:real^2) INSERT IMAGE (\w:real^2. (w,w)) s`; `u:real`; `v:real`] o
   REWRITE_RULE[oai_linear_algebra_spectral_books_jointly_convex_price_on]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE; NOT_INSERT_EMPTY] THEN
    REWRITE_TAC[FORALL_IN_INSERT; FORALL_IN_IMAGE] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[IMAGE_CLAUSES; GSYM IMAGE_o; o_DEF; GSYM VECTOR_ADD_RDISTRIB; VECTOR_MUL_LID;
    IMAGE_ID] THEN
  MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z`) THEN
  TRANS_TAC REAL_LE_TRANS `u * (delta:(real^2->bool)->real) s + v * delta s` THEN
  ASM_SMT_TAC[REAL_LE_ADD2; REAL_LE_LMUL; REAL_ADD_RDISTRIB; REAL_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* Adjoining finitely many points of the convex hull does not change the     *)
(* price.                                                                    *)
(* ------------------------------------------------------------------------- *)

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_JOINTLY_CONVEX_PRICE_ON_PRICE_UNION_OF_SUBSET_CONVEX_HULL =
 prove
 (`!c delta s t:real^2->bool.
        oai_linear_algebra_spectral_books_jointly_convex_price_on c delta /\
        convex c /\
        (!s t. ~(s = {}) /\ s SUBSET t /\ FINITE t /\ t SUBSET c
               ==> delta s <= delta t) /\
        FINITE s /\ ~(s = {}) /\ s SUBSET c /\
        FINITE t /\ t SUBSET convex hull s
        ==> delta (s UNION t) = delta s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `(t:real^2->bool) SUBSET convex hull s` THEN
  UNDISCH_TAC `FINITE(t:real^2->bool)` THEN
  SPEC_TAC(`t:real^2->bool`,`t:real^2->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN REWRITE_TAC[UNION_EMPTY] THEN
  MAP_EVERY X_GEN_TAC [`z:real^2`; `t:real^2->bool`] THEN
  REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[SET_RULE `(s:real^2->bool) UNION (z INSERT t) = z INSERT (s UNION t)`] THEN
  TRANS_TAC EQ_TRANS `(delta:(real^2->bool)->real) (s UNION t)` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
  MATCH_MP_TAC
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_JOINTLY_CONVEX_PRICE_ON_PRICE_INSERT_OF_MEM_CONVEX_HULL THEN
  EXISTS_TAC `c:real^2->bool` THEN
  ASM_SIMP_TAC[FINITE_UNION; EMPTY_UNION; UNION_SUBSET] THEN
  ASM_SMT_TAC[HULL_MONO; SUBSET_UNION; HULL_MINIMAL]);;
