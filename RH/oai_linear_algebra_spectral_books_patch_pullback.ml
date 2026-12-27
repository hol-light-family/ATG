(* ========================================================================= *)
(* Restricting finite prices along maps of sites: intersecting               *)
(* submodularity pulls back along injections, monotonicity along any map,    *)
(* joint convexity along affine maps carrying one patch into the other, and  *)
(* all the diagonal price laws along affine isometric embeddings.            *)
(*                                                                           *)
(* Encoding (the plane, real^2): an affine map is x |-> g x + b with g       *)
(* linear; an affine isometric embedding is such a map with                  *)
(* norm (g x) = norm x (every affine isometry has this form). The preimage   *)
(* of c is the set of x with g x + b IN c. Monotonicity on all finite sets   *)
(* is as in RH/oai_linear_algebra_spectral_books_euclidean_price.ml.         *)
(*                                                                           *)
(* Priority: real (prioritize_real).                                         *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/oai_linear_algebra_spectral_books_euclidean_price.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Intersecting submodularity pulls back along injections, monotonicity      *)
(* along any map.                                                            *)
(* ------------------------------------------------------------------------- *)

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_INTERSECTING_SUBMODULAR_PULLBACK = prove
 (`!delta:(B->bool)->real f:A->B.
        oai_linear_algebra_spectral_books_intersecting_submodular delta /\
        (!x y. f x = f y ==> x = y)
        ==> oai_linear_algebra_spectral_books_intersecting_submodular
              (\s. delta (IMAGE f s))`,
  ASM_SMT_TAC[oai_linear_algebra_spectral_books_intersecting_submodular;
    IMAGE_INTER_INJ; IMAGE_UNION; FINITE_IMAGE; IMAGE_EQ_EMPTY]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_MONOTONE_PRICE_IMAGE = prove
 (`!delta:(B->bool)->real f:A->B.
        (!s t. FINITE t /\ s SUBSET t ==> delta s <= delta t)
        ==> (!s t. FINITE t /\ s SUBSET t
                   ==> delta (IMAGE f s) <= delta (IMAGE f t))`,
  ASM_SMT_TAC[FINITE_IMAGE; IMAGE_SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* Joint convexity pulls back along affine maps carrying one patch into the  *)
(* other.                                                                    *)
(* ------------------------------------------------------------------------- *)

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_JOINTLY_CONVEX_PRICE_ON_PULLBACK = prove
 (`!c (c':real^2->bool) delta (g:real^2->real^2) b.
        oai_linear_algebra_spectral_books_jointly_convex_price_on c' delta /\
        linear g /\ (!x. x IN c ==> g x + b IN c')
        ==> oai_linear_algebra_spectral_books_jointly_convex_price_on c
              (\s. delta (IMAGE (\x. g x + b) s))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[oai_linear_algebra_spectral_books_jointly_convex_price_on] THEN
  STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`p:real^2#real^2->bool`; `u:real`; `v:real`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`IMAGE (\q:real^2#real^2. ((g:real^2->real^2)(FST q) + b,
                                g(SND q) + b)) p`;
    `u:real`; `v:real`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM IMAGE_o; o_DEF] THEN
  SUBGOAL_THEN
   `!q:real^2#real^2.
       u % ((g:real^2->real^2)(FST q) + b) + v % (g(SND q) + b) =
       g(u % FST q + v % SND q) + b`
   (fun th -> REWRITE_TAC[th]) THEN
  GEN_TAC THEN ASM_SIMP_TAC[LINEAR_ADD; LINEAR_CMUL] THEN
  SUBGOAL_THEN `v = &1 - u` SUBST1_TAC THENL
   [ASM_REAL_ARITH_TAC; CONV_TAC VECTOR_ARITH]);;

(* ------------------------------------------------------------------------- *)
(* The diagonal price laws pull back along affine isometric embeddings.      *)
(* ------------------------------------------------------------------------- *)

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_DIAGONAL_PRICE_LAWS_ON_COMP_AFFINE_ISOMETRY =
 prove
 (`!c delta (g:real^2->real^2) b.
        oai_linear_algebra_spectral_books_diagonal_price_laws_on c delta /\
        linear g /\ (!x. norm(g x) = norm x)
        ==> oai_linear_algebra_spectral_books_diagonal_price_laws_on
              {x | g x + b IN c} (\s. delta (IMAGE (\x. g x + b) s))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[oai_linear_algebra_spectral_books_diagonal_price_laws_on] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!x y:real^2. (g:real^2->real^2) x + b = g y + b ==> x = y`
  ASSUME_TAC THENL
   [REWRITE_TAC[VECTOR_ARITH `x + b:real^N = y + b <=> x = y`] THEN
    MATCH_MP_TAC PRESERVES_NORM_INJECTIVE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_MONOTONE_PRICE_IMAGE];
    MATCH_MP_TAC OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_INTERSECTING_SUBMODULAR_PULLBACK THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_JOINTLY_CONVEX_PRICE_ON_PULLBACK THEN
    EXISTS_TAC `c:real^2->bool` THEN ASM_SIMP_TAC[IN_ELIM_THM];
    REWRITE_TAC[IN_ELIM_THM; IMAGE_CLAUSES] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[dist; VECTOR_ARITH `(x + b) - (y + b):real^N = x - y`;
      GSYM LINEAR_SUB];
    REWRITE_TAC[IN_ELIM_THM; IMAGE_CLAUSES] THEN REPEAT STRIP_TAC THEN
    TRANS_TAC REAL_LE_TRANS `(dist((g:real^2->real^2) a + b,g b' + b) + dist(g b' + b,g
      d + b) + dist(g d + b,g a + b)) / &2` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[dist; VECTOR_ARITH `(x + b) - (y + b):real^N = x - y`; GSYM LINEAR_SUB;
      REAL_LE_REFL]]);;
