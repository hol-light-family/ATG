(* ========================================================================= *)
(* The width of a cell (the Gaussian mean width of its vertices) as the      *)
(* angular integral of its support (RH_CELL_WIDTH_EQ_ANGULAR). Hence the     *)
(* width is intrinsic (it is the flat width of any finite set spanning the   *)
(* cell: RH_CELL_WIDTH_OF_CONVEX_HULL), and it inherits the monotonicity and *)
(* additivity of the support; the width of a segment is its length; the      *)
(* increments of the width on joining a cell or a segment are angular        *)
(* integrals (RH_CELL_WIDTH_SUP_SUB, RH_CELL_WIDTH_SUP_SEG_SUB).             *)
(*                                                                           *)
(* Encoding (conventions of RH/rh_price_geometry_base.ml,                    *)
(* RH/rh_price_geometry_cell.ml and RH/rh_angular_defs.ml):                  *)
(* - A cell is a set K:real^2->bool with rh_cell K (a hypothesis of the      *)
(*   lemmas about cells); its width is rh_cell_width K and the value of its  *)
(*   support at P is rh_pl_fun (rh_cell_support K) P. The zero, the          *)
(*   Minkowski sum, the scaling, the supremum, hulls and segments are        *)
(*   rh_cell_zero, rh_cell_add, rh_cell_smul, rh_cell_sup, rh_cell_hull,     *)
(*   rh_cell_seg; the order is SUBSET                                        *)
(*   (monotonicity, RH_CELL_WIDTH_MONO, is stated for two cells).            *)
(* - The angular integral is rh_angular_integral, with integrability         *)
(*   rh_angular_integrable f; the inner product is dot.                      *)
(* - The flat width of a FINITE set s of points is tr_tensor_flat_width s;   *)
(*   the set s with the origin is vec 0 INSERT s.                            *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 10 of the 17 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_price_geometry_cell.ml";;
needs "RH/rh_angular_width.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The angular formula and independence of the spanning set.                 *)
(* ------------------------------------------------------------------------- *)

let RH_PRICE_GEOMETRY_WIDTH_PL_INTEGRABLE = prove
 (`!f:pl. rh_angular_integrable (\P. rh_pl_fun f P)`,
  ASM_SMT_TAC[RH_CONTINUOUS_INTEGRABLE_ANGULAR; ETA_AX; RH_PL_CONTINUOUS]);;

let RH_CELL_WIDTH_EQ_ANGULAR = prove
 (`!K:real^2->bool.
        rh_cell K
        ==> rh_cell_width K =
            rh_angular_integral (\P. rh_pl_fun (rh_cell_support K) P)`,
  ASM_SIMP_TAC[rh_cell_width; RH_WIDTH_EQ_ANGULAR; RH_CELL_FINITE_VERTICES;
    RH_CELL_VERTICES_NONEMPTY; RH_CELL_SUPPORT_APPLY_LEMMA]);;

let RH_CELL_WIDTH_OF_CONVEX_HULL = prove
 (`!(K:real^2->bool) s.
        rh_cell K /\ FINITE s /\ convex hull s = K
        ==> rh_cell_width K = tr_tensor_flat_width s`,
  REPEAT STRIP_TAC THEN
  ASM_SMT_TAC[CONVEX_HULL_EMPTY; RH_CELL_ZERO_MEM; RH_CELL_WIDTH_EQ_ANGULAR;
    RH_WIDTH_EQ_ANGULAR; FUN_EQ_THM;
    RH_CELL_SUPPORT_OF_CONVEX_HULL]);;

let RH_CELL_WIDTH_HULL = prove
 (`!s:real^2->bool.
        FINITE s
        ==> rh_cell_width (rh_cell_hull s) =
            tr_tensor_flat_width (vec 0 INSERT s)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_CELL_WIDTH_OF_CONVEX_HULL THEN
  ASM_SIMP_TAC[RH_CELL_HULL; FINITE_INSERT; rh_cell_hull]);;

(* ------------------------------------------------------------------------- *)
(* Order and additivity.                                                     *)
(* ------------------------------------------------------------------------- *)

let RH_CELL_WIDTH_MONO = prove
 (`!K L:real^2->bool.
        rh_cell K /\ rh_cell L /\ K SUBSET L
        ==> rh_cell_width K <= rh_cell_width L`,
  ASM_SMT_TAC[RH_CELL_WIDTH_EQ_ANGULAR; RH_ANGULAR_INTEGRAL_MONO_AE;
    RH_PRICE_GEOMETRY_WIDTH_PL_INTEGRABLE; RH_CELL_SUPPORT_MONO; rh_pl_le]);;

let RH_CELL_WIDTH_ADD = prove
 (`!K L:real^2->bool.
        rh_cell K /\ rh_cell L
        ==> rh_cell_width (rh_cell_add K L) = rh_cell_width K + rh_cell_width L`,
  ASM_SIMP_TAC[RH_CELL_WIDTH_EQ_ANGULAR; RH_CELL_ADD; RH_CELL_SUPPORT_ADD;
    RH_PL_ADD_APPLY; RH_ANGULAR_INTEGRAL_ADD;
    RH_PRICE_GEOMETRY_WIDTH_PL_INTEGRABLE]);;

let RH_CELL_WIDTH_SUP_LE = prove
 (`!K L:real^2->bool.
        rh_cell K /\ rh_cell L
        ==> rh_cell_width (rh_cell_sup K L) <= rh_cell_width K + rh_cell_width L`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM RH_CELL_WIDTH_ADD] THEN
  MATCH_MP_TAC RH_CELL_WIDTH_MONO THEN
  ASM_SIMP_TAC[RH_CELL_SUP; RH_CELL_ADD] THEN
  MATCH_MP_TAC RH_CELL_SUP_LE THEN ASM_SIMP_TAC[RH_CELL_ADD; rh_cell_add; SUBSET;
    IN_ELIM_THM] THEN ASM_SMT_TAC[RH_CELL_ZERO_MEM; VECTOR_ADD_RID;
    VECTOR_ADD_LID]);;

(* ------------------------------------------------------------------------- *)
(* Segments, increments.                                                     *)
(* ------------------------------------------------------------------------- *)

let RH_CELL_WIDTH_SEG = prove
 (`!x:real^2. rh_cell_width (rh_cell_seg x) = norm x`,
  ASM_SIMP_TAC[RH_CELL_WIDTH_EQ_ANGULAR; RH_CELL_SEG; RH_CELL_SUPPORT_SEG;
    RH_INTEGRAL_POS_PART_INNER_ANGULAR]);;

let RH_CELL_WIDTH_SUP_SUB = prove
 (`!K L:real^2->bool.
        rh_cell K /\ rh_cell L
        ==> rh_cell_width (rh_cell_sup K L) - rh_cell_width K =
            rh_angular_integral
              (\P. max (rh_pl_fun (rh_cell_support L) P -
                        rh_pl_fun (rh_cell_support K) P) (&0))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_CELL_WIDTH_EQ_ANGULAR; RH_CELL_SUP] THEN
  MP_TAC(ISPECL
   [`\P. rh_pl_fun (rh_cell_support (rh_cell_sup K (L:real^2->bool))) P`;
    `\P. rh_pl_fun (rh_cell_support (K:real^2->bool)) P`]
   RH_ANGULAR_INTEGRAL_SUB) THEN
  REWRITE_TAC[RH_PRICE_GEOMETRY_WIDTH_PL_INTEGRABLE] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  AP_TERM_TAC THEN ASM_SMT_TAC[RH_CELL_SUPPORT_SUP; RH_PL_SUP_APPLY]);;

let RH_CELL_WIDTH_SUP_SEG_SUB = prove
 (`!(K:real^2->bool) x.
        rh_cell K
        ==> rh_cell_width (rh_cell_sup K (rh_cell_seg x)) - rh_cell_width K =
            rh_angular_integral
              (\P. max (x dot P - rh_pl_fun (rh_cell_support K) P) (&0))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_CELL_WIDTH_SUP_SUB; RH_CELL_SEG] THEN
  AP_TERM_TAC THEN ASM_SMT_TAC[RH_CELL_SUPPORT_SEG;
    RH_CELL_SUPPORT_NONNEG_APPLY]);;
