(* ========================================================================= *)
(* The flat diagonal law on an arbitrary convex patch of the plane: if a     *)
(* price satisfies the diagonal price laws on a convex set c, then the price *)
(* of every nonempty finite configuration in c is its normalized Gaussian    *)
(* mean width (OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_FLAT_DIAGONAL_LAW).         *)
(*                                                                           *)
(* Proof (the plane, real^2; the names have the prefix                       *)
(* OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS): if the configuration is collinear,    *)
(* the hull argument                                                         *)
(* (_JOINTLY_CONVEX_PRICE_ON_PRICE_UNION_OF_SUBSET_CONVEX_HULL,              *)
(* _MEAN_WIDTH_UNION_OF_SUBSET_CONVEX_HULL) reduces it to its two extreme    *)
(* points and the wire law and _MEAN_WIDTH_PAIR give the price; otherwise a  *)
(* point y of the interior of its convex hull, hence of the interior of c,   *)
(* is translated to the origin                                               *)
(* (_DIAGONAL_PRICE_LAWS_ON_COMP_AFFINE_ISOMETRY with the identity,          *)
(* _MEAN_WIDTH_TRANSLATE) and _CENTERED_FLAT_DIAGONAL_LAW applies, followed  *)
(* by the hull argument for the adjoined point y                             *)
(* (_JOINTLY_CONVEX_PRICE_ON_PRICE_INSERT_OF_MEM_CONVEX_HULL).               *)
(*                                                                           *)
(* Priority: real (prioritize_real).                                         *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/oai_linear_algebra_spectral_books_angular_width.ml";;
needs "RH/oai_linear_algebra_spectral_books_centered_flat_law.ml";;
needs "RH/oai_linear_algebra_spectral_books_patch_pullback.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The flat diagonal law.                                                    *)
(* ------------------------------------------------------------------------- *)

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_FLAT_DIAGONAL_LAW = prove
 (`!c delta s:real^2->bool.
        oai_linear_algebra_spectral_books_diagonal_price_laws_on c delta /\
        convex c /\ FINITE s /\ ~(s = {}) /\ s SUBSET c
        ==> delta s = oai_linear_algebra_spectral_books_mean_width s`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [oai_linear_algebra_spectral_books_diagonal_price_laws_on]) THEN
  SUBGOAL_THEN `convex hull s SUBSET (c:real^2->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC HULL_MINIMAL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!s t. ~(s = {}) /\ s SUBSET t /\ FINITE t /\ t SUBSET c
          ==> (delta:(real^2->bool)->real) s <= delta t`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `interior(convex hull s):real^2->bool = {}` THENL
   [SUBGOAL_THEN `collinear (s:real^2->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[COLLINEAR_AFF_DIM; AFF_DIM_NONEMPTY_INTERIOR_EQ; CONVEX_CONVEX_HULL;
     AFF_DIM_CONVEX_HULL; DIMINDEX_2; AFF_DIM_LE_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?a b:real^2. a IN s /\ b IN s /\
                 !x y. x IN s /\ y IN s ==> dist(x,y) <= dist(a,b)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[dist; COMPACT_SUP_MAXDISTANCE; FINITE_IMP_COMPACT];
    ALL_TAC] THEN
  SUBGOAL_THEN `s SUBSET convex hull {a:real^2,b}` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; GSYM SEGMENT_CONVEX_HULL; GSYM BETWEEN_IN_SEGMENT] THEN
    X_GEN_TAC `x:real^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN `collinear {a:real^2,b,x}` MP_TAC THENL
     [MATCH_MP_TAC COLLINEAR_SUBSET THEN EXISTS_TAC `s:real^2->bool` THEN
      ASM SET_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[COLLINEAR_BETWEEN_CASES; between] THEN
    ASM_SMT_TAC[DIST_POS_LE; DIST_SYM];
    ALL_TAC] THEN
    MP_TAC(ISPECL [`c:real^2->bool`; `delta:(real^2->bool)->real`;
                 `{a:real^2,b}`; `s:real^2->bool`]
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_JOINTLY_CONVEX_PRICE_ON_PRICE_UNION_OF_SUBSET_CONVEX_HULL) THEN
  ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; NOT_INSERT_EMPTY;
                  INSERT_SUBSET; EMPTY_SUBSET] THEN
  ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `{a:real^2,b} UNION s = s` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_MEAN_WIDTH_UNION_OF_SUBSET_CONVEX_HULL;
    FINITE_INSERT; FINITE_EMPTY; OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_MEAN_WIDTH_PAIR];
    FIRST_X_ASSUM(X_CHOOSE_TAC `y:real^2` o REWRITE_RULE[GSYM MEMBER_NOT_EMPTY]) THEN
  SUBGOAL_THEN `(y:real^2) IN convex hull s` ASSUME_TAC THENL
   [ASM_MESON_TAC[INTERIOR_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(y:real^2) IN interior c` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET_INTERIOR; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `{x:real^2 | x + y IN c} = IMAGE (\x. --y + x) c`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN
    MESON_TAC[VECTOR_ARITH `x:real^2 = --y + z <=> z = x + y`];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:real^2->bool`; `delta:(real^2->bool)->real`;
                 `\x:real^2. x`; `y:real^2`]
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_DIAGONAL_PRICE_LAWS_ON_COMP_AFFINE_ISOMETRY) THEN
  ASM_REWRITE_TAC[LINEAR_ID] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`IMAGE (\x:real^2. --y + x) c`;
                 `\s. (delta:(real^2->bool)->real) (IMAGE (\x. x + y) s)`;
                 `vec 0 INSERT IMAGE (\x:real^2. x - y) s`]
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_CENTERED_FLAT_DIAGONAL_LAW) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CONVEX_TRANSLATION; INTERIOR_TRANSLATION; FINITE_INSERT;
                 FINITE_IMAGE; IN_INSERT; INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE;
                 IN_IMAGE; UNWIND_THM2;
                 VECTOR_ARITH `vec 0 = --y + x <=> x:real^2 = y`;
                 VECTOR_ARITH `x - y = --y + z <=> z:real^2 = x`] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `IMAGE (\x:real^2. x + y) (vec 0 INSERT IMAGE (\x. x - y) s) = y INSERT s`
  ASSUME_TAC THENL
   [REWRITE_TAC[IMAGE_CLAUSES; VECTOR_ADD_LID; GSYM IMAGE_o; o_DEF;
                VECTOR_ARITH `(x - y) + y:real^2 = x`; IMAGE_ID];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`c:real^2->bool`; `delta:(real^2->bool)->real`;
                 `s:real^2->bool`; `y:real^2`]
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_JOINTLY_CONVEX_PRICE_ON_PRICE_INSERT_OF_MEM_CONVEX_HULL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`vec 0 INSERT IMAGE (\x:real^2. x - y) s`; `y:real^2`]
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_MEAN_WIDTH_TRANSLATE) THEN
  ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE; NOT_INSERT_EMPTY] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`s:real^2->bool`; `{y:real^2}`]
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_MEAN_WIDTH_UNION_OF_SUBSET_CONVEX_HULL) THEN
  ASM_REWRITE_TAC[FINITE_SING; SING_SUBSET] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN SET_TAC[]]);;
