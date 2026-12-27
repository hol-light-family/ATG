(* ========================================================================= *)
(* The profile of a cell (its support function as a read profile), the mass  *)
(* of a profile (its angular integral), the span of a finite site set (the   *)
(* profile of its hull with the origin), and the profile of a mask (the      *)
(* minimum of the spans of a finite nonempty family of site sets).           *)
(*                                                                           *)
(*   rh_cell_profile K          the profile of the cell K                    *)
(*   rh_profile_mass f          the mass of the profile f                    *)
(*   rh_profile_span s          the span of the site set s                   *)
(*   rh_profile_mask J s        the profile of the mask of the s i, i IN J   *)
(*                                                                           *)
(* Encoding. Cells are sets K:real^2->bool with rh_cell K                    *)
(* (RH/rh_price_geometry_base.ml, RH/rh_price_geometry_cell.ml); profiles    *)
(* are the type rh_profile of RH/rh_read_profile.ml (the PL function of a    *)
(* profile is rh_profile_to_pl, the profile as a function rh_profile_fun,    *)
(* the order rh_profile_le; zero, sup, sum and scaling are rh_profile_zero,  *)
(* _sup, _add, _scale; the minimum of a family is rh_profile_finset_inf).    *)
(* The order of cells is SUBSET, and the hull, zero, sup, sum and dilation   *)
(* of cells are rh_cell_hull, rh_cell_zero, rh_cell_sup, rh_cell_add,        *)
(* rh_cell_smul. The index set of a mask is a finite nonempty set J:I->bool  *)
(* of any type. The angular integral is rh_angular_integral                  *)
(* (RH/rh_angular_defs.ml).                                                  *)
(* rh_cell_profile K is the profile of K only for cells (theorems assume     *)
(* rh_cell K; the definition uses rh_profile_mk). The mask lemmas hold for   *)
(* any family of site sets (finiteness of the s i is not needed).            *)
(* Monotonicity of the span (RH_PROFILE_SPAN_MONO) is stated for s SUBSET t  *)
(* with FINITE t.                                                            *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 19 of the 21 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_price_geometry_cell.ml";;
needs "RH/rh_read_profile.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The profile of a cell.                                                    *)
(* ------------------------------------------------------------------------- *)

let rh_cell_profile = new_definition
 `rh_cell_profile (K:real^2->bool) = rh_profile_mk (rh_cell_support K)`;;

let RH_CELL_PROFILE_TO_PL = prove
 (`!K:real^2->bool.
        rh_cell K ==> rh_profile_to_pl (rh_cell_profile K) = rh_cell_support K`,
  SIMP_TAC[rh_cell_profile; RH_PROFILE_MK_TO_PL; RH_CELL_HOMOG_SUPPORT;
           RH_CELL_SUPPORT_NONNEG]);;

let RH_CELL_PROFILE_APPLY = prove
 (`!(K:real^2->bool) P.
        rh_cell K
        ==> rh_profile_fun (rh_cell_profile K) P = rh_pl_fun (rh_cell_support K) P`,
  SIMP_TAC[rh_profile_fun; RH_CELL_PROFILE_TO_PL]);;

let RH_CELL_PROFILE_LE_PROFILE = prove
 (`!K L:real^2->bool.
        rh_cell K /\ rh_cell L
        ==> (rh_profile_le (rh_cell_profile K) (rh_cell_profile L) <=> K SUBSET L)`,
  SIMP_TAC[rh_profile_le; RH_CELL_PROFILE_APPLY; GSYM RH_CELL_SUPPORT_LE_SUPPORT;
    rh_pl_le]);;

let RH_CELL_PROFILE_ZERO = prove
 (`rh_cell_profile rh_cell_zero = rh_profile_zero`,
  REWRITE_TAC[rh_cell_profile; RH_CELL_SUPPORT_ZERO; rh_profile_zero]);;

let RH_CELL_PROFILE_SUP = prove
 (`!K L:real^2->bool.
        rh_cell K /\ rh_cell L
        ==> rh_cell_profile (rh_cell_sup K L) =
            rh_profile_sup (rh_cell_profile K) (rh_cell_profile L)`,
  ASM_SIMP_TAC[rh_profile_sup; RH_CELL_PROFILE_TO_PL; RH_CELL_SUPPORT_SUP;
    rh_cell_profile]);;

let RH_CELL_PROFILE_ADD = prove
 (`!K L:real^2->bool.
        rh_cell K /\ rh_cell L
        ==> rh_cell_profile (rh_cell_add K L) =
            rh_profile_add (rh_cell_profile K) (rh_cell_profile L)`,
  ASM_SIMP_TAC[rh_profile_add; RH_CELL_PROFILE_TO_PL; RH_CELL_SUPPORT_ADD;
    rh_cell_profile]);;

let RH_CELL_PROFILE_SMUL = prove
 (`!(K:real^2->bool) a.
        rh_cell K /\ &0 <= a
        ==> rh_cell_profile (rh_cell_smul a K) =
            rh_profile_scale a (rh_cell_profile K)`,
  ASM_SMT_TAC[rh_profile_scale; RH_CELL_PROFILE_TO_PL; RH_CELL_SUPPORT_SMUL;
    rh_cell_profile]);;

(* ------------------------------------------------------------------------- *)
(* Mass and span.                                                            *)
(* ------------------------------------------------------------------------- *)

let rh_profile_mass = new_definition
 `rh_profile_mass (f:rh_profile) = rh_angular_integral (rh_profile_fun f)`;;

let RH_PROFILE_MASS_ZERO = prove
 (`rh_profile_mass rh_profile_zero = &0`,
  REWRITE_TAC[rh_profile_mass] THEN
  ASM_SMT_TAC[FUN_EQ_THM; RH_PROFILE_ZERO_APPLY; rh_angular_integral;
    REAL_INTEGRAL_0]);;

let rh_profile_span = new_definition
 `rh_profile_span (s:real^2->bool) = rh_cell_profile (rh_cell_hull s)`;;

let RH_PROFILE_SPAN_EMPTY = prove
 (`rh_profile_span {} = rh_profile_zero`,
  REWRITE_TAC[rh_profile_span; RH_CELL_HULL_EMPTY; RH_CELL_PROFILE_ZERO]);;

let RH_PROFILE_SPAN_VERTICES = prove
 (`!K:real^2->bool.
        rh_cell K ==> rh_profile_span (rh_cell_vertices K) = rh_cell_profile K`,
  SIMP_TAC[rh_profile_span; RH_CELL_HULL_VERTICES]);;

let RH_PROFILE_SPAN_LE_SPAN = prove
 (`!s t:real^2->bool.
        FINITE s /\ FINITE t
        ==> (rh_profile_le (rh_profile_span s) (rh_profile_span t) <=>
             rh_cell_hull s SUBSET rh_cell_hull t)`,
  SIMP_TAC[rh_profile_span; RH_CELL_PROFILE_LE_PROFILE; RH_CELL_HULL]);;

let RH_PROFILE_SPAN_MONO = prove
 (`!s t:real^2->bool.
        FINITE t /\ s SUBSET t
        ==> rh_profile_le (rh_profile_span s) (rh_profile_span t)`,
  ASM_SMT_TAC[RH_PROFILE_SPAN_LE_SPAN; FINITE_SUBSET; rh_cell_hull; HULL_MONO]);;

(* ------------------------------------------------------------------------- *)
(* The profile of a mask.                                                    *)
(* ------------------------------------------------------------------------- *)

let rh_profile_mask = new_definition
 `rh_profile_mask (J:I->bool) (s:I->real^2->bool) =
    rh_profile_finset_inf J (\i. rh_profile_span (s i))`;;

let RH_PROFILE_MASK_LE = prove
 (`!(J:I->bool) (s:I->real^2->bool) i.
        FINITE J /\ i IN J
        ==> rh_profile_le (rh_profile_mask J s) (rh_profile_span (s i))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(J:I->bool = {})` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[rh_profile_le; rh_profile_mask; RH_PROFILE_FINSET_INF_APPLY] THEN
  X_GEN_TAC `P:real^2` THEN
  MP_TAC(ISPEC
   `IMAGE (\i. rh_profile_fun (rh_profile_span ((s:I->real^2->bool) i)) P) J`
   INF_FINITE) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; FORALL_IN_IMAGE]);;

let RH_PROFILE_LE_MASK_APPLY = prove
 (`!(J:I->bool) (s:I->real^2->bool) p a.
        FINITE J /\ ~(J = {})
        ==> (a <= rh_profile_fun (rh_profile_mask J s) p <=>
             !i. i IN J ==> a <= rh_profile_fun (rh_profile_span (s i)) p)`,
  ASM_SIMP_TAC[rh_profile_mask; RH_PROFILE_FINSET_INF_APPLY; REAL_LE_INF_FINITE;
    FINITE_IMAGE; IMAGE_EQ_EMPTY; FORALL_IN_IMAGE]);;

let RH_PROFILE_EXISTS_MASK_EQ = prove
 (`!(J:I->bool) (s:I->real^2->bool) p.
        FINITE J /\ ~(J = {})
        ==> ?i. i IN J /\
                rh_profile_fun (rh_profile_mask J s) p =
                rh_profile_fun (rh_profile_span (s i)) p`,
  ASM_SMT_TAC[rh_profile_mask; RH_PROFILE_FINSET_INF_APPLY; INF_FINITE;
    FINITE_IMAGE; IMAGE_EQ_EMPTY; IN_IMAGE]);;
