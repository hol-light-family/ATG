(* ========================================================================= *)
(* Centered polytopes of the plane (cells). A cell is the convex hull of a   *)
(* finite set and contains the origin; cells are ordered by inclusion and    *)
(* have finitely many vertices (extreme points) spanning them. The supremum  *)
(* is the convex hull of the union, rh_cell_hull s is the cell spanned by s  *)
(* and the origin, rh_cell_seg x the segment from the origin to x; addition  *)
(* is the Minkowski sum and real scalars dilate from the origin.             *)
(*                                                                           *)
(*   rh_cell K               K is a cell                                     *)
(*   rh_cell_vertices K      the vertices of K (a finite set)                *)
(*   rh_cell_zero, rh_cell_sup K L, rh_cell_add K L, rh_cell_smul r K        *)
(*                           the zero, the supremum, the sum, the dilation   *)
(*   rh_cell_hull s, rh_cell_seg x   the cell spanned by s, the segment to x *)
(*                                                                           *)
(* Encoding: the plane is real^2. A cell is a set K:real^2->bool with the    *)
(* predicate rh_cell K, and the order of cells is SUBSET. The operations are *)
(* constants; that they give cells is RH_CELL_ZERO (the zero, also the       *)
(* bottom), RH_CELL_SUP (the supremum, with its laws _LE_SUP, _SUP_LE),      *)
(* RH_CELL_ADD (the Minkowski sum) and RH_CELL_SMUL (the dilation by a real  *)
(* scalar).                                                                  *)
(* Theorems about cells assume rh_cell of the cells involved; theorems true  *)
(* for all sets have no such hypothesis.                                     *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 40 of the 72 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Multivariate/polytope.ml";;
needs "RH/rh_price_geometry_axis.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Cells.                                                                    *)
(* ------------------------------------------------------------------------- *)

let rh_cell = new_definition
 `rh_cell (K:real^2->bool) <=>
    vec 0 IN K /\ ?s. FINITE s /\ convex hull s = K`;;

let RH_CELL_ZERO_MEM = prove
 (`!K:real^2->bool. rh_cell K ==> vec 0 IN K`,
  SIMP_TAC[rh_cell]);;

let RH_CELL_NONEMPTY = prove
 (`!K:real^2->bool. rh_cell K ==> ~(K = {})`,
  REWRITE_TAC[rh_cell] THEN SET_TAC[]);;

let RH_CELL_CONVEX = prove
 (`!K:real^2->bool. rh_cell K ==> convex K`,
  REWRITE_TAC[rh_cell] THEN MESON_TAC[CONVEX_CONVEX_HULL]);;

let RH_CELL_IS_COMPACT = prove
 (`!K:real^2->bool. rh_cell K ==> compact K`,
  REWRITE_TAC[rh_cell] THEN
  MESON_TAC[COMPACT_CONVEX_HULL; FINITE_IMP_COMPACT]);;

let RH_CELL_IS_CLOSED = prove
 (`!K:real^2->bool. rh_cell K ==> closed K`,
  MESON_TAC[RH_CELL_IS_COMPACT; COMPACT_IMP_CLOSED]);;

(* ------------------------------------------------------------------------- *)
(* Vertices.                                                                 *)
(* ------------------------------------------------------------------------- *)

let RH_CELL_FINITE_EXTREME_POINTS = prove
 (`!K:real^2->bool. rh_cell K ==> FINITE {x | x extreme_point_of K}`,
  REWRITE_TAC[rh_cell] THEN ASM_SMT_TAC[FINITE_SUBSET;
    EXTREME_POINTS_OF_CONVEX_HULL]);;

let rh_cell_vertices = new_definition
 `rh_cell_vertices (K:real^2->bool) = {x | x extreme_point_of K}`;;

let RH_CELL_FINITE_VERTICES = prove
 (`!K:real^2->bool. rh_cell K ==> FINITE (rh_cell_vertices K)`,
  REWRITE_TAC[rh_cell_vertices; RH_CELL_FINITE_EXTREME_POINTS]);;

let RH_CELL_VERTICES_SUBSET = prove
 (`!K:real^2->bool. rh_cell K ==> rh_cell_vertices K SUBSET K`,
  ASM_SIMP_TAC[rh_cell_vertices; SUBSET; IN_ELIM_THM; extreme_point_of]);;

let RH_CELL_CONVEX_HULL_VERTICES = prove
 (`!K:real^2->bool. rh_cell K ==> convex hull (rh_cell_vertices K) = K`,
  ASM_SMT_TAC[rh_cell_vertices; KREIN_MILMAN_MINKOWSKI; RH_CELL_CONVEX;
    RH_CELL_IS_COMPACT]);;

let RH_CELL_VERTICES_NONEMPTY = prove
 (`!K:real^2->bool. rh_cell K ==> ~(rh_cell_vertices K = {})`,
  MESON_TAC[RH_CELL_CONVEX_HULL_VERTICES; RH_CELL_NONEMPTY;
            CONVEX_HULL_EQ_EMPTY]);;

let RH_CELL_VERTICES_MIN = prove
 (`!(K:real^2->bool) s. convex hull s = K ==> rh_cell_vertices K SUBSET s`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[rh_cell_vertices; EXTREME_POINTS_OF_CONVEX_HULL]);;

let RH_CELL_VERTICES_SUBSET_IFF = prove
 (`!K (S:real^2->bool).
        rh_cell K /\ convex S
        ==> (rh_cell_vertices K SUBSET S <=> K SUBSET S)`,
  ASM_SMT_TAC[RH_CELL_CONVEX_HULL_VERTICES; HULL_MINIMAL;
              RH_CELL_VERTICES_SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* Zero (the bottom) and the supremum.                                       *)
(* ------------------------------------------------------------------------- *)

let rh_cell_zero = new_definition
 `rh_cell_zero = {vec 0:real^2}`;;

let RH_CELL_ZERO = prove
 (`rh_cell rh_cell_zero`,
  ASM_SMT_TAC[rh_cell; rh_cell_zero; FINITE_SING; CONVEX_HULL_SING]);;

let RH_CELL_MEM_ZERO = prove
 (`!x:real^2. x IN rh_cell_zero <=> x = vec 0`,
  REWRITE_TAC[rh_cell_zero; IN_SING]);;

let RH_CELL_MERGE_VERTICES = prove
 (`!K L:real^2->bool.
        rh_cell K /\ rh_cell L
        ==> convex hull (rh_cell_vertices K UNION rh_cell_vertices L) =
            convex hull (K UNION L)`,
  ASM_SMT_TAC[HULL_UNION; RH_CELL_CONVEX_HULL_VERTICES]);;

let rh_cell_sup = new_definition
 `rh_cell_sup (K:real^2->bool) L = convex hull (K UNION L)`;;

let RH_CELL_SUP = prove
 (`!K L:real^2->bool.
        rh_cell K /\ rh_cell L ==> rh_cell (rh_cell_sup K L)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_cell; rh_cell_sup] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RH_CELL_ZERO_MEM; HULL_SUBSET];
    EXISTS_TAC `rh_cell_vertices K UNION rh_cell_vertices (L:real^2->bool)` THEN
    ASM_SIMP_TAC[FINITE_UNION; RH_CELL_FINITE_VERTICES; RH_CELL_MERGE_VERTICES]]);;

let RH_CELL_LE_SUP = prove
 (`!K L:real^2->bool. K SUBSET rh_cell_sup K L /\ L SUBSET rh_cell_sup K L`,
  REWRITE_TAC[rh_cell_sup] THEN
  MESON_TAC[HULL_SUBSET; SUBSET_UNION; SUBSET_TRANS]);;

let RH_CELL_SUP_LE = prove
 (`!K L M:real^2->bool.
        rh_cell M /\ K SUBSET M /\ L SUBSET M ==> rh_cell_sup K L SUBSET M`,
  ASM_SMT_TAC[rh_cell_sup; HULL_MINIMAL; RH_CELL_CONVEX]);;

let RH_CELL_VERTICES_SUP_SUBSET = prove
 (`!K L:real^2->bool.
        rh_cell K /\ rh_cell L
        ==> rh_cell_vertices (rh_cell_sup K L) SUBSET
            rh_cell_vertices K UNION rh_cell_vertices L`,
  ASM_SMT_TAC[RH_CELL_VERTICES_MIN; RH_CELL_MERGE_VERTICES; rh_cell_sup]);;

(* ------------------------------------------------------------------------- *)
(* Cells generated by finite sets; segments.                                 *)
(* ------------------------------------------------------------------------- *)

let rh_cell_hull = new_definition
 `rh_cell_hull (s:real^2->bool) = convex hull (vec 0 INSERT s)`;;

let RH_CELL_HULL = prove
 (`!s:real^2->bool. FINITE s ==> rh_cell (rh_cell_hull s)`,
  ASM_SMT_TAC[rh_cell; rh_cell_hull; HULL_SUBSET; FINITE_INSERT]);;

let RH_CELL_MEM_HULL = prove
 (`!(s:real^2->bool) x. x IN s ==> x IN rh_cell_hull s`,
  REWRITE_TAC[rh_cell_hull] THEN
  MESON_TAC[HULL_SUBSET; SUBSET; IN_INSERT]);;

let RH_CELL_HULL_LE = prove
 (`!(s:real^2->bool) K.
        rh_cell K ==> (rh_cell_hull s SUBSET K <=> !x. x IN s ==> x IN K)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [MESON_TAC[RH_CELL_MEM_HULL; SUBSET];
    DISCH_TAC THEN REWRITE_TAC[rh_cell_hull] THEN MATCH_MP_TAC HULL_MINIMAL THEN
    ASM_SIMP_TAC[RH_CELL_CONVEX; INSERT_SUBSET; RH_CELL_ZERO_MEM; SUBSET]]);;

let RH_CELL_HULL_VERTICES = prove
 (`!K:real^2->bool. rh_cell K ==> rh_cell_hull (rh_cell_vertices K) = K`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM SUBSET_ANTISYM_EQ] THEN
  ASM_SMT_TAC[RH_CELL_HULL_LE; RH_CELL_VERTICES_SUBSET;
    RH_CELL_CONVEX_HULL_VERTICES; rh_cell_hull; HULL_MONO]);;

let rh_cell_seg = new_definition
 `rh_cell_seg (x:real^2) = rh_cell_hull {x}`;;

let RH_CELL_SEG = prove
 (`!x:real^2. rh_cell (rh_cell_seg x)`,
  SIMP_TAC[rh_cell_seg; RH_CELL_HULL; FINITE_SING]);;

let RH_CELL_SEG_LE = prove
 (`!(x:real^2) K. rh_cell K ==> (rh_cell_seg x SUBSET K <=> x IN K)`,
  SIMP_TAC[rh_cell_seg; RH_CELL_HULL_LE; IN_SING] THEN MESON_TAC[]);;

let RH_CELL_HULL_INSERT = prove
 (`!(x:real^2) s.
        rh_cell_hull (x INSERT s) = rh_cell_sup (rh_cell_seg x) (rh_cell_hull s)`,
  REWRITE_TAC[rh_cell_hull; rh_cell_sup; rh_cell_seg; GSYM HULL_UNION] THEN
  REPEAT GEN_TAC THEN AP_TERM_TAC THEN
  SET_TAC[]);;

let RH_CELL_HULL_EMPTY = prove
 (`rh_cell_hull {} = rh_cell_zero`,
  REWRITE_TAC[rh_cell_hull; rh_cell_zero; CONVEX_HULL_SING]);;

(* ------------------------------------------------------------------------- *)
(* Minkowski sum and dilation.                                               *)
(* ------------------------------------------------------------------------- *)

let rh_cell_add = new_definition
 `rh_cell_add (K:real^2->bool) L = {x + y | x IN K /\ y IN L}`;;

let RH_CELL_SUM_VERTICES = prove
 (`!K L:real^2->bool.
        rh_cell K /\ rh_cell L
        ==> convex hull {x + y | x IN rh_cell_vertices K /\
                                 y IN rh_cell_vertices L} =
            rh_cell_add K L`,
  ASM_SIMP_TAC[CONVEX_HULL_SUMS; rh_cell_add; RH_CELL_CONVEX_HULL_VERTICES]);;

let RH_CELL_ADD = prove
 (`!K L:real^2->bool.
        rh_cell K /\ rh_cell L ==> rh_cell (rh_cell_add K L)`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [rh_cell] THEN CONJ_TAC THENL
   [REWRITE_TAC[rh_cell_add; IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC [`vec 0:real^2`; `vec 0:real^2`] THEN
    ASM_SIMP_TAC[RH_CELL_ZERO_MEM; VECTOR_ADD_LID];
    EXISTS_TAC `{x + y:real^2 | x IN rh_cell_vertices K /\
                                y IN rh_cell_vertices L}` THEN
    ASM_SIMP_TAC[RH_CELL_SUM_VERTICES; FINITE_PRODUCT_DEPENDENT;
      RH_CELL_FINITE_VERTICES]]);;

let rh_cell_smul = new_definition
 `rh_cell_smul r (K:real^2->bool) = IMAGE (\x. r % x) K`;;

let RH_CELL_SCALED_VERTICES = prove
 (`!(K:real^2->bool) r.
        rh_cell K
        ==> convex hull (IMAGE (\x. r % x) (rh_cell_vertices K)) =
            rh_cell_smul r K`,
  ASM_SMT_TAC[CONVEX_HULL_SCALING; rh_cell_smul; RH_CELL_CONVEX_HULL_VERTICES]);;

let RH_CELL_SMUL = prove
 (`!(K:real^2->bool) r. rh_cell K ==> rh_cell (rh_cell_smul r K)`,
  ASM_SMT_TAC[rh_cell; rh_cell_smul; IN_IMAGE; VECTOR_MUL_RZERO;
    RH_CELL_SCALED_VERTICES; FINITE_IMAGE; RH_CELL_FINITE_VERTICES]);;

let RH_CELL_COE_SMUL = prove
 (`!(K:real^2->bool) r. rh_cell_smul r K = IMAGE (\x. r % x) K`,
  REWRITE_TAC[rh_cell_smul]);;
