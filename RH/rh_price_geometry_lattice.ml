(* ========================================================================= *)
(* Cell intersections via infimal convolution. The supports of two cells     *)
(* have a finite infimal convolution (RH_CELL_FINITE_CONV_SUPPORT); the      *)
(* intersection of two cells is again a cell (RH_CELL_INF), and its support  *)
(* is the infimal convolution of the supports (RH_CELL_SUPPORT_INF; derived  *)
(* from the PL results on convolution, with no polytope duality).            *)
(*                                                                           *)
(* Encoding (conventions of RH/rh_price_geometry_base.ml and                 *)
(* RH/rh_price_geometry_cell.ml): a cell is a set K:real^2->bool with        *)
(* rh_cell K, ordered by SUBSET; supports are PL functions (type pl); that   *)
(* f and g have a finite infimal convolution is rh_pl_finite_conv f g, and   *)
(* the convolution is rh_pl_conv f g (RH/rh_pressure_pl_basic.ml).           *)
(* - The lattice of cells: the infimum of K and L is K INTER L, so no new    *)
(*   constant is defined; RH_CELL_INF states that the intersection of two    *)
(*   cells is a cell. The laws of the infimum are INTER_SUBSET and           *)
(*   SUBSET_INTER of the library, and membership is IN_INTER. The supremum   *)
(*   is rh_cell_sup of RH/rh_price_geometry_base.ml.                         *)
(* - The infimal convolution of the supports of K and L is                   *)
(*   rh_pl_conv (rh_cell_support K) (rh_cell_support L).                     *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 5 theorems of this file are kept.    *)

type_invention_error := false;;
needs "RH/rh_price_geometry_decompose.ml";;
needs "RH/rh_pressure_pl_conv.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Infimal convolution of supports and intersections of cells.               *)
(* ------------------------------------------------------------------------- *)

let RH_CELL_FINITE_CONV_SUPPORT = prove
 (`!K L:real^2->bool.
        rh_cell K /\ rh_cell L
        ==> rh_pl_finite_conv (rh_cell_support K) (rh_cell_support L)`,
  SIMP_TAC[RH_PL_FINITE_CONV_OF_NONNEG; RH_CELL_SUPPORT_NONNEG]);;

let RH_PRICE_GEOMETRY_LATTICE_INTERSECTION = prove
 (`!K L:real^2->bool.
        rh_cell K /\ rh_cell L
        ==> ?M. rh_cell M /\ M = K INTER L /\
                rh_cell_support M =
                rh_pl_conv (rh_cell_support K) (rh_cell_support L)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `rh_pl_finite_conv (rh_cell_support K) (rh_cell_support L)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RH_CELL_FINITE_CONV_SUPPORT]; ALL_TAC] THEN
  MP_TAC(ISPEC `rh_pl_conv (rh_cell_support K) (rh_cell_support L)`
         RH_PL_CVX_EXISTS_CELL) THEN
  ASM_SIMP_TAC[RH_PL_CVX_CONV; RH_CELL_CVX_SUPPORT; RH_PL_HOMOG_CONV;
               RH_CELL_HOMOG_SUPPORT; RH_PL_CONV_NONNEG;
               RH_CELL_SUPPORT_NONNEG] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:real^2->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `M:real^2->bool` THEN ASM_REWRITE_TAC[EXTENSION; IN_INTER] THEN
  X_GEN_TAC `x:real^2` THEN
  ASM_SIMP_TAC[RH_CELL_MEM_IFF] THEN EQ_TAC THENL
   [ASM_SMT_TAC[RH_PL_FINITE_CONV_LE_ADD; VECTOR_ADD_RID; VECTOR_ADD_LID;
     RH_CELL_SUPPORT_AT_ZERO];
    ASM_SMT_TAC[RH_PL_FINITE_CONV_ATTAIN; DOT_RADD]]);;

let RH_CELL_INF = prove
 (`!K L:real^2->bool. rh_cell K /\ rh_cell L ==> rh_cell (K INTER L)`,
  ASM_SMT_TAC[RH_PRICE_GEOMETRY_LATTICE_INTERSECTION]);;

let RH_CELL_SUPPORT_INF = prove
 (`!K L:real^2->bool.
        rh_cell K /\ rh_cell L
        ==> rh_cell_support (K INTER L) =
            rh_pl_conv (rh_cell_support K) (rh_cell_support L)`,
  ASM_SMT_TAC[RH_PRICE_GEOMETRY_LATTICE_INTERSECTION]);;
