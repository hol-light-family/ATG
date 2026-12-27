(* ========================================================================= *)
(* Adding a triangle to a polytope: a triangle plus its negative is the sum  *)
(* of the segments along its three oriented edges, so segment additivity     *)
(* and the planar triangle law force exact additivity for the addition of a  *)
(* triangle.                                                                 *)
(*                                                                           *)
(* The statements are for the plane, real^2. The sum of s and t is the set   *)
(* {p + q | p IN s /\ q IN t}; a sum of three sets associates to the left.   *)
(*                                                                           *)
(* Priority: real (prioritize_real).                                         *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/oai_linear_algebra_spectral_books_placement_convexity.ml";;
needs "RH/oai_linear_algebra_spectral_books_segment_additivity.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A triangle plus its negative is the sum of the segments along its three   *)
(* oriented edges.                                                           *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Minkowski sums of explicit finite sets (internal).                        *)
(* ------------------------------------------------------------------------- *)

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_TRIANGLE_ADDITIVITY_SUMS_INSERT_LEFT = prove
 (`!a s t:real^2->bool.
        {p + q | p IN (a INSERT s) /\ q IN t} =
        IMAGE (\q. a + q) t UNION {p + q | p IN s /\ q IN t}`,
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; IN_UNION; IN_IMAGE] THEN
  MESON_TAC[]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_TRIANGLE_ADDITIVITY_SUMS_EMPTY_LEFT = prove
 (`!t:real^2->bool. {p + q | p IN {} /\ q IN t} = {}`,
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_TRIANGLE_ADDITIVITY_SUMS_UNION_LEFT = prove
 (`!s s' t:real^2->bool.
        {p + q | p IN (s UNION s') /\ q IN t} =
        {p + q | p IN s /\ q IN t} UNION {p + q | p IN s' /\ q IN t}`,
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_UNION] THEN MESON_TAC[]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_TRIANGLE_ADDITIVITY_SUMS_ASSOC = prove
 (`!s t u:real^2->bool.
        {p + q | p IN {a + b | a IN s /\ b IN t} /\ q IN u} =
        {p + q | p IN s /\ q IN {a + b | a IN t /\ b IN u}}`,
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN MESON_TAC[VECTOR_ADD_ASSOC]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_TRIANGLE_ADD_NEG_EQ_SEGMENTS = prove
 (`!x y z:real^2.
        {p + q | p IN {x,y,z} /\ q IN {--x,--y,--z}} =
        {p + q | p IN {p + q | p IN {vec 0,y - x} /\ q IN {vec 0,z - y}} /\
                 q IN {vec 0,x - z}}`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_TRIANGLE_ADDITIVITY_SUMS_UNION_LEFT; OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_TRIANGLE_ADDITIVITY_SUMS_INSERT_LEFT; OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_TRIANGLE_ADDITIVITY_SUMS_EMPTY_LEFT;
              IMAGE_CLAUSES; UNION_EMPTY] THEN
  REWRITE_TAC[GSYM VECTOR_SUB; VECTOR_SUB_REFL; VECTOR_ADD_LID; VECTOR_ADD_RID;
              VECTOR_ARITH `(y - x) + (x - z):real^N = y - z`;
              VECTOR_ARITH `(y - x) + (z - y):real^N = z - x`] THEN
  SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Exact additivity for the addition of a triangle.                          *)
(* ------------------------------------------------------------------------- *)

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_PRICE_ADD_TRIANGLE = prove
 (`!delta s (x:real^2) y z.
        (!s t. FINITE s /\ ~(s = {}) /\ FINITE t /\ ~(t = {})
               ==> delta {p + q:real^2 | p IN s /\ q IN t} <=
                   delta s + delta t) /\
        (!s v. FINITE s /\ ~(s = {})
               ==> delta {p + q | p IN s /\ q IN {vec 0, v}} =
                   delta s + norm v) /\
        (!a b c. delta {a,b,c} = (dist(a,b) + dist(b,c) + dist(c,a)) / &2) /\
        FINITE s /\ ~(s = {})
        ==> delta {p + q | p IN s /\ q IN {x,y,z}} = delta s + delta {x,y,z}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sub") STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(delta:(real^2->bool)->real)
      {p + q | p IN {p + q | p IN s /\ q IN {x,y,z}} /\ q IN {--x,--y,--z}} =
    delta s + (dist(x,y) + dist(y,z) + dist(z,x))`
  ASSUME_TAC THENL
   [REWRITE_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_TRIANGLE_ADDITIVITY_SUMS_ASSOC] THEN
    REWRITE_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_TRIANGLE_ADD_NEG_EQ_SEGMENTS] THEN
    REWRITE_TAC[GSYM OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_TRIANGLE_ADDITIVITY_SUMS_ASSOC] THEN
    ASM_SIMP_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_PLACEMENT_CONVEXITY_FINITE_SUMS;
                 OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_PLACEMENT_CONVEXITY_SUMS_EQ_EMPTY;
                 FINITE_INSERT; FINITE_EMPTY; NOT_INSERT_EMPTY] THEN
    REWRITE_TAC[dist] THEN CONV_TAC NORM_ARITH;
    ALL_TAC] THEN
  REMOVE_THEN "sub" (fun th -> MAP_EVERY (fun l -> MP_TAC(SPECL l th))
   [[`s:real^2->bool`; `{x:real^2,y,z}`];
    [`{p + q:real^2 | p IN s /\ q IN {x,y,z}}`; `{--x:real^2,--y,--z}`]]) THEN
  ASM_SIMP_TAC[FINITE_INSERT; FINITE_EMPTY; NOT_INSERT_EMPTY;
                  NORM_ARITH `dist(--x:real^N,--y) = dist(x,y)`;
                    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_PLACEMENT_CONVEXITY_FINITE_SUMS;
                    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_PLACEMENT_CONVEXITY_SUMS_EQ_EMPTY] THEN
  REAL_ARITH_TAC);;
