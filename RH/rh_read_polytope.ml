(* ========================================================================= *)
(* Copies held on a polytope give free knowledge: a signal held (in the      *)
(* centered view) on a cell is known on the support function of the cell     *)
(* (RH_VIEW_HOLDS_ON_KNOWS).                                                 *)
(*                                                                           *)
(* Encoding (RH/rh_read_certificates.ml). Views have sites in the plane,     *)
(* V:(real^2)view, and the labels are the carrier of V; the group of the     *)
(* signal is an abelian group G:A group (Library/grouptheory.ml), and the    *)
(* signal is x:idx->A with values in the group on the carrier of V (an       *)
(* explicit hypothesis). That x is known on f is rh_view_knows V q G x f     *)
(* (polymorphic in the carrier type A of G), that x is held on U is          *)
(* rh_view_holds_on, and the centered view is rh_view_center V. The cell U   *)
(* is a set with rh_cell U and its support is the function                   *)
(* rh_pl_fun (rh_cell_support U).                                            *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_read_certificates.ml";;
needs "RH/rh_price_geometry_cell.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_VIEW_HOLDS_ON_KNOWS = prove
 (`!(V:(real^2)view) q (G:A group) (x:idx->A) (U:real^2->bool).
        abelian_group G /\
        (!e. e IN rh_view_carrier V ==> x e IN group_carrier G) /\
        rh_cell U /\ rh_view_holds_on (rh_view_center V) U x
        ==> rh_view_knows V q G x (rh_pl_fun (rh_cell_support U))`,
  ASM_SMT_TAC[RH_VIEW_KNOWS_OF_HOLDS; RH_CELL_FINITE_VERTICES;
    rh_view_holds_on; RH_CELL_VERTICES_SUBSET; RH_CELL_SUPPORT_APPLY_LEMMA;
    SUP_FINITE; FINITE_IMAGE; IMAGE_EQ_EMPTY; RH_CELL_VERTICES_NONEMPTY;
    IN_IMAGE]);;
