(* ========================================================================= *)
(* Lattice and Minkowski operations on the cells spanned by sets of points.  *)
(* The hull of a union is the supremum of the hulls (RH_CELL_HULL_UNION),    *)
(* the hull of a dilated set is the dilated hull (RH_CELL_HULL_IMAGE_SMUL),  *)
(* the hull of a set containing the origin is its convex hull                *)
(* (RH_CELL_COE_HULL_OF_ZERO_MEM), and the hull of a pointwise sum of two    *)
(* sets containing the origin is the Minkowski sum of the hulls              *)
(* (RH_CELL_HULL_ADD).                                                       *)
(*                                                                           *)
(* Encoding (conventions of RH/rh_price_geometry_base.ml): cells are sets    *)
(* of real^2 with rh_cell, the hull of s is rh_cell_hull s, the supremum is  *)
(* rh_cell_sup K L, the Minkowski sum rh_cell_add K L and the dilation       *)
(* rh_cell_smul r K. The dilated set is IMAGE (\x. r % x) s and the          *)
(* pointwise sum of s and t is the set of all x + y with x in s and y in t.  *)
(* The sets of points are arbitrary: the four identities hold without        *)
(* finiteness (convex hulls of any sets).                                    *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_price_geometry_base.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_CELL_HULL_UNION = prove
 (`!s t:real^2->bool.
        rh_cell_hull (s UNION t) = rh_cell_sup (rh_cell_hull s) (rh_cell_hull t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_cell_hull; rh_cell_sup; GSYM HULL_UNION] THEN
  AP_TERM_TAC THEN SET_TAC[]);;

let RH_CELL_HULL_IMAGE_SMUL = prove
 (`!r (s:real^2->bool).
        rh_cell_hull (IMAGE (\x. r % x) s) = rh_cell_smul r (rh_cell_hull s)`,
  ASM_SMT_TAC[rh_cell_hull; rh_cell_smul; CONVEX_HULL_LINEAR_IMAGE;
    LINEAR_SCALING; IMAGE_CLAUSES; VECTOR_MUL_RZERO]);;

let RH_CELL_COE_HULL_OF_ZERO_MEM = prove
 (`!s:real^2->bool. vec 0 IN s ==> rh_cell_hull s = convex hull s`,
  SIMP_TAC[rh_cell_hull; SET_RULE `(a:real^2) IN s ==> a INSERT s = s`]);;

let RH_CELL_HULL_ADD = prove
 (`!s t:real^2->bool.
        vec 0 IN s /\ vec 0 IN t
        ==> rh_cell_hull {x + y | x IN s /\ y IN t} =
            rh_cell_add (rh_cell_hull s) (rh_cell_hull t)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `vec 0 IN {x + y:real^2 | x IN s /\ y IN t}` ASSUME_TAC THENL
   [ASM_SMT_TAC[VECTOR_ADD_LID];
    ASM_SIMP_TAC[RH_CELL_COE_HULL_OF_ZERO_MEM; rh_cell_add; CONVEX_HULL_SUMS]]);;
