(* ========================================================================= *)
(* Consequences of the joint convexity of placed diagonal prices: Minkowski  *)
(* subadditivity on a homogeneous flat, translation invariance, and          *)
(* invariance under adjoining points of the convex hull.                     *)
(*                                                                           *)
(* The statements are for the plane, real^2.                                 *)
(*                                                                           *)
(* Encoding: a set of endpoint pairs is a finite nonempty set                *)
(* p:(real^2#real^2)->bool; the pointwise sum of two finite sets s and t is  *)
(* the set of all x + y with x IN s and y IN t; the sum of s and a singleton *)
(* {v} is the image of s under translation by v (as in the conclusion of     *)
(* OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_PRICE_TRANSLATE_OF_ADD_LE). The         *)
(* monotonicity hypothesis on nonempty finite sets is: for all s t with      *)
(* FINITE t and s nonempty, s SUBSET t implies delta s <= delta t.           *)
(*                                                                           *)
(* Priority: real (prioritize_real).                                         *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Multivariate/convex.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Jointly convex prices.                                                    *)
(* ------------------------------------------------------------------------- *)

let oai_linear_algebra_spectral_books_jointly_convex_price = new_definition
 `oai_linear_algebra_spectral_books_jointly_convex_price
    (delta:(real^2->bool)->real) <=>
    !p a b. FINITE p /\ ~(p = {}) /\ &0 <= a /\ &0 <= b /\ a + b = &1
            ==> delta (IMAGE (\q:real^2#real^2. a % FST q + b % SND q) p) <=
                a * delta (IMAGE FST p) + b * delta (IMAGE SND p)`;;

(* ------------------------------------------------------------------------- *)
(* Minkowski subadditivity of a jointly convex, homogeneous price.           *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Minkowski sums of finite sets (auxiliary).                                *)
(* ------------------------------------------------------------------------- *)

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_PLACEMENT_CONVEXITY_SUMS_IMAGE = prove
 (`!s t:real^2->bool.
        {x + y | x IN s /\ y IN t} = IMAGE (\q. FST q + SND q) (s CROSS t)`,
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; IN_CROSS; EXISTS_PAIR_THM] THEN
  MESON_TAC[]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_PLACEMENT_CONVEXITY_FINITE_SUMS = prove
 (`!s t:real^2->bool.
        FINITE s /\ FINITE t ==> FINITE {x + y | x IN s /\ y IN t}`,
  SIMP_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_PLACEMENT_CONVEXITY_SUMS_IMAGE;
           FINITE_IMAGE; FINITE_CROSS]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_PLACEMENT_CONVEXITY_SUMS_EQ_EMPTY = prove
 (`!s t:real^2->bool.
        {x + y | x IN s /\ y IN t} = {} <=> s = {} \/ t = {}`,
  REWRITE_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_PLACEMENT_CONVEXITY_SUMS_IMAGE;
              IMAGE_EQ_EMPTY; CROSS_EQ_EMPTY]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_PLACEMENT_CONVEXITY_SUMS_SING = prove
 (`!s v:real^2. {x + y | x IN s /\ y IN {v}} = IMAGE (\x. x + v) s`,
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; IN_SING] THEN MESON_TAC[]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_PRICE_ADD_LE_OF_JOINT_CONVEX = prove
 (`!delta s t:real^2->bool.
        oai_linear_algebra_spectral_books_jointly_convex_price delta /\
        (!s r. FINITE s /\ ~(s = {}) /\ &0 < r
               ==> delta (IMAGE (\x:real^2. r % x) s) = r * delta s) /\
        FINITE s /\ ~(s = {}) /\ FINITE t /\ ~(t = {})
        ==> delta {x + y:real^2 | x IN s /\ y IN t} <= delta s + delta t`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`(s:real^2->bool) CROSS (t:real^2->bool)`;
                                `inv(&2)`; `inv(&2)`] o
    REWRITE_RULE[oai_linear_algebra_spectral_books_jointly_convex_price]) THEN
  ASM_REWRITE_TAC[CROSS_EQ_EMPTY; IMAGE_FST_CROSS; IMAGE_SND_CROSS] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_CROSS] THEN CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
  REWRITE_TAC[GSYM VECTOR_ADD_LDISTRIB] THEN
  SUBGOAL_THEN
   `IMAGE (\q:real^2#real^2. inv(&2) % (FST q + SND q)) (s CROSS t) =
    IMAGE (\x:real^2. inv(&2) % x) {x + y:real^2 | x IN s /\ y IN t}`
  SUBST1_TAC THENL
   [REWRITE_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_PLACEMENT_CONVEXITY_SUMS_IMAGE;
      GSYM IMAGE_o; o_DEF];
    ALL_TAC] THEN
  ASM_SMT_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_PLACEMENT_CONVEXITY_FINITE_SUMS;
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_PLACEMENT_CONVEXITY_SUMS_EQ_EMPTY]);;

(* ------------------------------------------------------------------------- *)
(* Translation invariance of a Minkowski subadditive price that is zero on   *)
(* singletons.                                                               *)
(* ------------------------------------------------------------------------- *)

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_PRICE_TRANSLATE_OF_ADD_LE = prove
 (`!delta s (v:real^2).
        (!s t. FINITE s /\ ~(s = {}) /\ FINITE t /\ ~(t = {})
               ==> delta {x + y:real^2 | x IN s /\ y IN t} <=
                   delta s + delta t) /\
        (!x. delta {x} = &0) /\
        FINITE s /\ ~(s = {})
        ==> delta (IMAGE (\x. x + v) s) = delta s`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_PLACEMENT_CONVEXITY_SUMS_SING;
    GSYM REAL_LE_ANTISYM] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[FINITE_SING; NOT_INSERT_EMPTY];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`{x + y:real^2 | x IN s /\ y IN {v}}`;
                                `{--v:real^2}`]) THEN
  ASM_SIMP_TAC[FINITE_SING; NOT_INSERT_EMPTY;
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_PLACEMENT_CONVEXITY_FINITE_SUMS;
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_PLACEMENT_CONVEXITY_SUMS_EQ_EMPTY;
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_PLACEMENT_CONVEXITY_SUMS_SING; GSYM IMAGE_o; o_DEF;
    VECTOR_ARITH `(x + v) + --v:real^N = x`; IMAGE_ID] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Adjoining points of the convex hull does not change the price.            *)
(* ------------------------------------------------------------------------- *)

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_PRICE_INSERT_OF_MEM_CONVEX_HULL = prove
 (`!delta s (z:real^2).
        oai_linear_algebra_spectral_books_jointly_convex_price delta /\
        (!s t. FINITE t /\ ~(s = {}) /\ s SUBSET t ==> delta s <= delta t) /\
        FINITE s /\ ~(s = {}) /\ z IN convex hull s
        ==> delta (z INSERT s) = delta s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN CONJ_TAC THENL
   [ALL_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[FINITE_INSERT] THEN SET_TAC[]] THEN
  SUBGOAL_THEN
   `convex hull s SUBSET
    {w:real^2 | (delta:(real^2->bool)->real) (w INSERT s) <= delta s}`
  MP_TAC THENL [ALL_TAC; REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[]] THEN
  MATCH_MP_TAC HULL_MINIMAL THEN CONJ_TAC THENL
   [SIMP_TAC[SUBSET; IN_ELIM_THM; SET_RULE `(x:real^2) IN s ==> x INSERT s = s`;
      REAL_LE_REFL];
    ALL_TAC] THEN
  REWRITE_TAC[convex; IN_ELIM_THM] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`(x:real^2,y:real^2) INSERT IMAGE (\w:real^2. (w,w)) s`; `u:real`; `v:real`] o
   REWRITE_RULE[oai_linear_algebra_spectral_books_jointly_convex_price]) THEN
  ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE; NOT_INSERT_EMPTY; IMAGE_CLAUSES;
    GSYM IMAGE_o; o_DEF; GSYM VECTOR_ADD_RDISTRIB; VECTOR_MUL_LID; IMAGE_ID] THEN
  MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z`) THEN
  TRANS_TAC REAL_LE_TRANS `u * (delta:(real^2->bool)->real) s + v * delta s` THEN
  ASM_SMT_TAC[REAL_LE_ADD2; REAL_LE_LMUL; REAL_ADD_RDISTRIB; REAL_MUL_LID]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_PRICE_UNION_OF_SUBSET_CONVEX_HULL = prove
 (`!delta s t:real^2->bool.
        oai_linear_algebra_spectral_books_jointly_convex_price delta /\
        (!s t. FINITE t /\ ~(s = {}) /\ s SUBSET t ==> delta s <= delta t) /\
        FINITE s /\ ~(s = {}) /\ FINITE t /\ t SUBSET convex hull s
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
  MATCH_MP_TAC OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_PRICE_INSERT_OF_MEM_CONVEX_HULL THEN
  ASM_SMT_TAC[FINITE_UNION; HULL_MONO; SUBSET_UNION]);;
