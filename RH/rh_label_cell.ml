(* ========================================================================= *)
(* Holding a signal on a cell. By the convexity of holding, a centered view  *)
(* holds a signal on the hull of a set iff it holds it on the set, and       *)
(* copies of a signal at the points of a finite set make the signal hold on  *)
(* their hull.                                                               *)
(*                                                                           *)
(* Encoding: views and holding as in RH/rh_label_holds.ml (V:(real^2)view,   *)
(* signals x:idx->A of any type A, used on the carrier of V); hulls as in    *)
(* RH/rh_price_geometry_base.ml (the hull of a set is rh_cell_hull). The     *)
(* copies of a signal x at the points of s are rh_view_copies D s x for any  *)
(* carrier D: the lemma holds for every D.                                   *)
(* RH_VIEW_HOLDS_ON_HULL_IFF has no hypothesis (the set is arbitrary); the   *)
(* copies lemma RH_VIEW_HOLDS_ON_OF_COPIES assumes FINITE s.                 *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 7 theorems of this file are kept.    *)

type_invention_error := false;;
needs "RH/rh_label_holds.ml";;
needs "RH/rh_price_geometry_base.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_VIEW_HOLDS_ON_HULL_IFF = prove
 (`!(V:(real^2)view) (s:real^2->bool) (x:idx->A).
        rh_view_holds_on (rh_view_center V) (rh_cell_hull s) x <=>
        rh_view_holds_on (rh_view_center V) s x`,
  ASM_SMT_TAC[RH_VIEW_HOLDS_ON_SUBSET; RH_CELL_MEM_HULL; rh_cell_hull;
    RH_VIEW_HOLDS_ON_CONVEX_HULL; RH_VIEW_HOLDS_ON_INSERT_ZERO]);;

let RH_VIEW_HOLDS_ON_OF_COPIES = prove
 (`!(V:(real^2)view) D (s:real^2->bool) (x:idx->A).
        FINITE s /\ rh_view_le (rh_view_copies D s x) (rh_view_center V)
        ==> rh_view_holds_on (rh_view_center V) (rh_cell_hull s) x`,
  ASM_SMT_TAC[RH_VIEW_HOLDS_ON_HULL_IFF; rh_view_holds_on; RH_VIEW_HAS_HOLDS;
    rh_view_has; rh_view_le; RH_VIEW_REL_COPIES]);;
