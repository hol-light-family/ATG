(* ========================================================================= *)
(* From the triangle decomposition to the homogeneous flat diagonal law:     *)
(* price minus mean width is unchanged by adding triangles, so it vanishes   *)
(* on every finite configuration of the plane.                               *)
(*                                                                           *)
(* Encoding (the plane, real^2). The names of the theorems begin with        *)
(* OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS.                                        *)
(*   - _PRICE_EQ_MEAN_WIDTH_OF_DENSE_TRIANGLE_SUPPORTS: in the plane the     *)
(*     triangle decomposition is exact (by the ear identity of               *)
(*     RH/oai_linear_algebra_spectral_books_triangle_span.ml), and the       *)
(*     statement assumes the triangle law, triangle additivity, and that     *)
(*     the price only depends on the convex hull (which joint convexity and  *)
(*     monotonicity give,                                                    *)
(*     RH/oai_linear_algebra_spectral_books_placement_convexity.ml).         *)
(*     Proof: by induction on the number of points, cutting off ears         *)
(*     (OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_TRIANGLE_SPAN_EAR) and dropping    *)
(*     points of the hull of the others.                                     *)
(*                                                                           *)
(* Priority: real (prioritize_real).                                         *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 3 theorems of this file are kept.    *)

type_invention_error := false;;
needs "RH/oai_linear_algebra_spectral_books_triangle_span.ml";;
needs "RH/oai_linear_algebra_spectral_books_triangle_width.ml";;
needs "RH/oai_linear_algebra_spectral_books_placement_convexity.ml";;
needs "RH/oai_linear_algebra_spectral_books_triangle_additivity.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A price with the triangle law and triangle additivity that only depends   *)
(* on the convex hull is the mean width.                                     *)
(* ------------------------------------------------------------------------- *)

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_PRICE_EQ_MEAN_WIDTH_OF_DENSE_TRIANGLE_SUPPORTS =
 prove
 (`!delta s:real^2->bool.
        (!a b c. delta {a,b,c} = (dist(a,b) + dist(b,c) + dist(c,a)) / &2) /\
        (!s a b c. FINITE s /\ ~(s = {})
                   ==> delta {p + q | p IN s /\ q IN {a,b,c}} =
                       delta s + delta {a,b,c}) /\
        (!s t. FINITE s /\ ~(s = {}) /\ FINITE t /\ ~(t = {}) /\
               convex hull s = convex hull t
               ==> delta s = delta t) /\
        FINITE s /\ ~(s = {})
        ==> delta s = oai_linear_algebra_spectral_books_mean_width s`,
  GEN_TAC THEN GEN_TAC THEN WF_INDUCT_TAC `CARD(s:real^2->bool)` THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `?x:real^2. x IN s /\ x IN convex hull (s DELETE x)` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `x:real^2` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `~(s DELETE (x:real^2) = {})` ASSUME_TAC THENL
     [ASM_SMT_TAC[CONVEX_HULL_EMPTY];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `(delta:(real^2->bool)->real) (s DELETE x)` THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[FINITE_DELETE] THEN
      MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_SMT_TAC[HULL_MINIMAL; CONVEX_CONVEX_HULL;
        HULL_INC];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `oai_linear_algebra_spectral_books_mean_width (s DELETE (x:real^2))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[FINITE_DELETE; CARD_DELETE; CARD_EQ_0];
      MP_TAC(ISPECL [`s DELETE (x:real^2)`; `{x:real^2}`]
        OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_MEAN_WIDTH_UNION_OF_SUBSET_CONVEX_HULL) THEN
      ASM_SIMP_TAC[FINITE_DELETE; FINITE_SING; SING_SUBSET] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  ASM_CASES_TAC `CARD(s:real^2->bool) <= 3` THENL
   [ASM_SMT_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_TRIANGLE_SPAN_CARD_LE_3;
     OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_MEAN_WIDTH_TRIANGLE];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_TRIANGLE_SPAN_EAR) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (s DELETE (p:real^2)) /\ ~(s DELETE p = {})`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FINITE_DELETE] THEN ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(delta:(real^2->bool)->real) (s DELETE p) =
    oai_linear_algebra_spectral_books_mean_width (s DELETE p)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[CARD_DELETE];
    ALL_TAC] THEN
  ABBREV_TAC `L = {x + y:real^2 | x IN s /\ y IN {a,b,b}}` THEN
  ABBREV_TAC `R = {x + y:real^2 | x IN s DELETE p /\ y IN {a,p,b}}` THEN
  SUBGOAL_THEN `FINITE (L:real^2->bool) /\ ~(L = {}) /\
                FINITE (R:real^2->bool) /\ ~(R = {})`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["L"; "R"] THEN
    ASM_SIMP_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_MINKOWSKI_SUPPORT_SUMS;
                 FINITE_INSERT; FINITE_EMPTY; NOT_INSERT_EMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `oai_linear_algebra_spectral_books_support L =
    oai_linear_algebra_spectral_books_support R`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `u:real^2` THEN
    MAP_EVERY EXPAND_TAC ["L"; "R"] THEN
    ASM_SIMP_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SUPPORT_ADD; FINITE_INSERT; FINITE_EMPTY;
      NOT_INSERT_EMPTY; SET_RULE `{a,b,b} = {a,b:real^2}`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(delta:(real^2->bool)->real) L = delta R` MP_TAC THENL
   [ASM_SMT_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SUPPORT_EQ_IMP_CONVEX_HULL_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `oai_linear_algebra_spectral_books_mean_width L =
    oai_linear_algebra_spectral_books_mean_width R`
  MP_TAC THENL
   [ASM_SIMP_TAC[oai_linear_algebra_spectral_books_mean_width];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(delta:(real^2->bool)->real) L = delta s + delta {a,b,b} /\
    delta R = delta (s DELETE p) + delta {a,p,b}`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXPAND_TAC ["L"; "R"] THEN
  SIMP_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_MEAN_WIDTH_ADD;
           ASSUME `FINITE(s:real^2->bool)`; ASSUME `~(s:real^2->bool = {})`;
           ASSUME `FINITE(s DELETE (p:real^2))`;
           ASSUME `~(s DELETE (p:real^2) = {})`;
           FINITE_INSERT; FINITE_EMPTY; NOT_INSERT_EMPTY] THEN
  ASM_REWRITE_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_MEAN_WIDTH_TRIANGLE] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The homogeneous flat law from the triangle inequality: a jointly convex,  *)
(* monotone, intersecting submodular and positively homogeneous price with   *)
(* delta {a,b} = dist(a,b) and delta {a,b,c} at most half the perimeter is   *)
(* the mean width.                                                           *)
(* ------------------------------------------------------------------------- *)

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_HOMOGENEOUS_FLAT_LAW_OF_TRIANGLE_LE =
 prove
 (`!delta s:real^2->bool.
        oai_linear_algebra_spectral_books_jointly_convex_price delta /\
        (!s t. FINITE t /\ ~(s = {}) /\ s SUBSET t ==> delta s <= delta t) /\
        oai_linear_algebra_spectral_books_intersecting_submodular delta /\
        (!s r. FINITE s /\ ~(s = {}) /\ &0 < r
               ==> delta (IMAGE (\x. r % x) s) = r * delta s) /\
        (!a b. delta {a,b} = dist(a,b)) /\
        (!a b c. delta {a,b,c} <= (dist(a,b) + dist(b,c) + dist(c,a)) / &2) /\
        FINITE s /\ ~(s = {})
        ==> delta s = oai_linear_algebra_spectral_books_mean_width s`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 5 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tri") STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!x:real^2. delta {x} = &0` ASSUME_TAC THENL
   [ASM_SMT_TAC[INSERT_INSERT; DIST_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s t:real^2->bool. FINITE s /\ ~(s = {}) /\ FINITE t /\ ~(t = {})
        ==> (delta:(real^2->bool)->real) {x + y | x IN s /\ y IN t} <=
            delta s + delta t`
  (LABEL_TAC "sub") THENL
   [ASM_SMT_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_PRICE_ADD_LE_OF_JOINT_CONVEX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s v:real^2. FINITE s /\ ~(s = {})
        ==> (delta:(real^2->bool)->real) (IMAGE (\x. x + v) s) = delta s`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_PRICE_TRANSLATE_OF_ADD_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s v:real^2. FINITE s /\ ~(s = {})
        ==> (delta:(real^2->bool)->real) {x + y | x IN s /\ y IN {vec 0, v}} =
            delta s + norm v`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_PRICE_ADD_SEGMENT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b c:real^2. (delta:(real^2->bool)->real) {a,b,c} =
                   (dist(a,b) + dist(b,c) + dist(c,a)) / &2`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "sub" (MP_TAC o SPECL
     [`{a,b,c}:real^2->bool`; `{--a,--b,--c}:real^2->bool`]) THEN
    REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; NOT_INSERT_EMPTY;
      OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_TRIANGLE_ADD_NEG_EQ_SEGMENTS] THEN
    ASM_SIMP_TAC[FINITE_INSERT; FINITE_EMPTY; NOT_INSERT_EMPTY; DIST_0;
      OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_MINKOWSKI_SUPPORT_SUMS] THEN
    USE_THEN "tri" (MP_TAC o SPECL [`--a:real^2`; `--b:real^2`; `--c:real^2`]) THEN
    REWRITE_TAC[dist; VECTOR_ARITH `--x - --y:real^2 = --(x - y)`; NORM_NEG] THEN
    ASM_SMT_TAC[NORM_SUB];
    ALL_TAC] THEN
  MATCH_MP_TAC
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_PRICE_EQ_MEAN_WIDTH_OF_DENSE_TRIANGLE_SUPPORTS THEN
  ASM_SMT_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_PRICE_ADD_TRIANGLE; HULL_SUBSET;
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_PRICE_UNION_OF_SUBSET_CONVEX_HULL; UNION_COMM]);;
