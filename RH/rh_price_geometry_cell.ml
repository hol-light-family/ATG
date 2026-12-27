(* ========================================================================= *)
(* The support function of a cell (centered polytope of the plane) as a      *)
(* piecewise linear function, and the width of a cell (the flat width of its *)
(* vertices). The support is the max of the linear forms of the vertices; it *)
(* is convex, nonnegative, monotone, bounded by the radius times the norm,   *)
(* determines the cell (separation), and is compatible with sup, Minkowski   *)
(* sum, scaling, hulls and segments.                                         *)
(*                                                                           *)
(*   rh_cell_support K      the support function of K, a PL function         *)
(*   rh_cell_width K        the width of K                                   *)
(*                                                                           *)
(* Encoding (conventions of RH/rh_price_geometry_base.ml and                 *)
(* RH/rh_pressure_pl_basic.ml): a cell is a set K:real^2->bool with          *)
(* rh_cell K (a hypothesis of the theorems about cells), the order of cells  *)
(* is SUBSET; PL functions are the type pl, evaluated by rh_pl_fun, ordered  *)
(* by rh_pl_le; the linear form of x as a PL function is                     *)
(* rh_pair_pl (rh_pair_mk x (&0)); the inner product of the plane is dot; a  *)
(* maximum of reals over a finite set is sup of the image. Finite sets of    *)
(* points have the hypothesis FINITE (and nonempty where it is needed).      *)
(* - The Minkowski sum, the scaling, the sup, the zero, hulls and segments   *)
(*   are rh_cell_add, rh_cell_smul, rh_cell_sup, rh_cell_zero, rh_cell_hull, *)
(*   rh_cell_seg.                                                            *)
(* - Monotonicity (RH_CELL_SUPPORT_MONO) is stated for two cells with        *)
(*   K SUBSET L.                                                             *)
(* - The convexity of a half plane is CONVEX_HALFSPACE_LE of the library     *)
(*   (no theorem of this file).                                              *)
(* The file also loads RH/rh_angular_defs.ml (the angular measure) for the   *)
(* files that need this one.                                                 *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 23 of the 24 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_price_geometry_base.ml";;
needs "RH/rh_pressure_pl_basic.ml";;
needs "RH/rh_angular_defs.ml";;
needs "Tensor/tr_tensor_flat_defs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Support and width.                                                        *)
(* ------------------------------------------------------------------------- *)

let rh_cell_support = new_definition
 `rh_cell_support (K:real^2->bool) =
    rh_pl_finset_sup (rh_cell_vertices K) (\x. rh_pair_pl (rh_pair_mk x (&0)))`;;

let rh_cell_width = new_definition
 `rh_cell_width (K:real^2->bool) = tr_tensor_flat_width (rh_cell_vertices K)`;;

let RH_CELL_SUPPORT_APPLY_LEMMA = prove
 (`!(K:real^2->bool) P.
        rh_cell K
        ==> rh_pl_fun (rh_cell_support K) P =
            sup (IMAGE (\x. x dot P) (rh_cell_vertices K))`,
  SIMP_TAC[rh_cell_support; RH_PL_SUP_PRIME_APPLY; RH_CELL_FINITE_VERTICES;
           RH_CELL_VERTICES_NONEMPTY; RH_PAIR_PL_APPLY; RH_PAIR_MK_APPLY;
           REAL_ADD_RID]);;

let RH_CELL_CVX_SUPPORT = prove
 (`!K:real^2->bool. rh_cell K ==> rh_pl_cvx (rh_cell_support K)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_pl_cvx] THEN
  EXISTS_TAC `IMAGE (\x. rh_pair_mk x (&0)) (rh_cell_vertices K)` THEN
  ASM_SIMP_TAC[FINITE_IMAGE; RH_CELL_FINITE_VERTICES; IMAGE_EQ_EMPTY;
               RH_CELL_VERTICES_NONEMPTY] THEN
  MATCH_MP_TAC RH_PL_EXT THEN X_GEN_TAC `P:real^2` THEN
  ASM_SIMP_TAC[RH_CELL_SUPPORT_APPLY_LEMMA; RH_PL_SUP_PRIME_APPLY; FINITE_IMAGE;
    RH_CELL_FINITE_VERTICES; IMAGE_EQ_EMPTY; RH_CELL_VERTICES_NONEMPTY;
    GSYM IMAGE_o; o_DEF; RH_PAIR_PL_APPLY; RH_PAIR_MK_APPLY; REAL_ADD_RID]);;

let RH_CELL_SUPPORT_LE = prove
 (`!(K:real^2->bool) P r.
        rh_cell K
        ==> (rh_pl_fun (rh_cell_support K) P <= r <=>
             !x. x IN K ==> x dot P <= r)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RH_CELL_SUPPORT_APPLY_LEMMA; REAL_SUP_LE_FINITE; FINITE_IMAGE;
               RH_CELL_FINITE_VERTICES; IMAGE_EQ_EMPTY;
               RH_CELL_VERTICES_NONEMPTY; FORALL_IN_IMAGE] THEN
  MP_TAC(ISPECL [`K:real^2->bool`; `{x:real^2 | x dot P <= r}`]
         RH_CELL_VERTICES_SUBSET_IFF) THEN
  ONCE_REWRITE_TAC[DOT_SYM] THEN
  ASM_REWRITE_TAC[CONVEX_HALFSPACE_LE; SUBSET; IN_ELIM_THM]);;

let RH_CELL_INNER_LE_SUPPORT = prove
 (`!(K:real^2->bool) x P.
        rh_cell K /\ x IN K ==> x dot P <= rh_pl_fun (rh_cell_support K) P`,
  MESON_TAC[RH_CELL_SUPPORT_LE; REAL_LE_REFL]);;

let RH_CELL_SUPPORT_ATTAINED = prove
 (`!(K:real^2->bool) P.
        rh_cell K ==> ?x. x IN K /\ rh_pl_fun (rh_cell_support K) P = x dot P`,
  ASM_SMT_TAC[RH_CELL_SUPPORT_APPLY_LEMMA; SUP_FINITE; FINITE_IMAGE;
    RH_CELL_FINITE_VERTICES; IMAGE_EQ_EMPTY; RH_CELL_VERTICES_NONEMPTY; IN_IMAGE;
    RH_CELL_VERTICES_SUBSET]);;

let RH_CELL_SUPPORT_NONNEG = prove
 (`!K:real^2->bool. rh_cell K ==> rh_pl_le rh_pl_zero (rh_cell_support K)`,
  REPEAT STRIP_TAC THEN ASM_SMT_TAC[rh_pl_le; RH_PL_ZERO_APPLY;
    RH_CELL_INNER_LE_SUPPORT; RH_CELL_ZERO_MEM; DOT_LZERO]);;

let RH_CELL_SUPPORT_NONNEG_APPLY = prove
 (`!(K:real^2->bool) P. rh_cell K ==> &0 <= rh_pl_fun (rh_cell_support K) P`,
  MESON_TAC[RH_CELL_SUPPORT_NONNEG; rh_pl_le; RH_PL_ZERO_APPLY]);;

let RH_CELL_SUPPORT_MONO = prove
 (`!K L:real^2->bool.
        rh_cell K /\ rh_cell L /\ K SUBSET L
        ==> rh_pl_le (rh_cell_support K) (rh_cell_support L)`,
  ASM_SMT_TAC[rh_pl_le; RH_CELL_SUPPORT_LE]);;

let RH_CELL_MEM_IFF = prove
 (`!(K:real^2->bool) x.
        rh_cell K
        ==> (x IN K <=> !P. x dot P <= rh_pl_fun (rh_cell_support K) P)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [ASM_MESON_TAC[RH_CELL_INNER_LE_SUPPORT]; ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`K:real^2->bool`; `x:real^2`]
         SEPARATING_HYPERPLANE_CLOSED_POINT) THEN
  ASM_SIMP_TAC[RH_CELL_CONVEX; RH_CELL_IS_CLOSED] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:real^2` (X_CHOOSE_THEN `b:real`
    STRIP_ASSUME_TAC)) THEN
  REWRITE_TAC[NOT_FORALL_THM; REAL_NOT_LE] THEN EXISTS_TAC `--a:real^2` THEN
  TRANS_TAC REAL_LET_TRANS `--b` THEN
  ASM_SMT_TAC[RH_CELL_SUPPORT_LE; DOT_RNEG; DOT_SYM]);;

let RH_CELL_SUPPORT_LE_SUPPORT = prove
 (`!K L:real^2->bool.
        rh_cell K /\ rh_cell L
        ==> (rh_pl_le (rh_cell_support K) (rh_cell_support L) <=> K SUBSET L)`,
  ASM_SMT_TAC[rh_pl_le; RH_CELL_MEM_IFF; RH_CELL_SUPPORT_MONO]);;

let RH_CELL_SUPPORT_ZERO = prove
 (`rh_cell_support rh_cell_zero = rh_pl_zero`,
  ASM_SMT_TAC[RH_PL_EXT; RH_PL_ZERO_APPLY; RH_CELL_ZERO; RH_CELL_SUPPORT_LE;
    RH_CELL_MEM_ZERO; DOT_LZERO]);;

let RH_CELL_SUPPORT_AT_ZERO = prove
 (`!K:real^2->bool. rh_cell K ==> rh_pl_fun (rh_cell_support K) (vec 0) = &0`,
  ASM_SMT_TAC[RH_CELL_SUPPORT_NONNEG_APPLY; RH_CELL_SUPPORT_LE;
    DOT_RZERO]);;

let RH_CELL_FORALL_SUBSET_LEMMA = prove
 (`!(s:real^2->bool) (P:real^2->bool).
        (!x. x IN s ==> P x) <=> s SUBSET {x | P x}`,
  SET_TAC[]);;

let RH_CELL_SUPPORT_SUP = prove
 (`!K L:real^2->bool.
        rh_cell K /\ rh_cell L
        ==> rh_cell_support (rh_cell_sup K L) =
            rh_pl_sup (rh_cell_support K) (rh_cell_support L)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_PL_EXT THEN X_GEN_TAC `P:real^2` THEN
  REWRITE_TAC[RH_PL_SUP_APPLY; GSYM REAL_LE_ANTISYM] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_CELL_SUPPORT_LE; RH_CELL_SUP; rh_cell_sup;
      RH_CELL_FORALL_SUBSET_LEMMA] THEN
    MATCH_MP_TAC HULL_MINIMAL THEN
    ONCE_REWRITE_TAC[DOT_SYM] THEN ASM_SMT_TAC[CONVEX_HALFSPACE_LE; DOT_SYM;
      RH_CELL_INNER_LE_SUPPORT];
    ASM_SMT_TAC[RH_CELL_LE_SUP; RH_CELL_SUPPORT_MONO; RH_CELL_SUP;
      rh_pl_le]]);;

let RH_CELL_SUPPORT_ADD = prove
 (`!K L:real^2->bool.
        rh_cell K /\ rh_cell L
        ==> rh_cell_support (rh_cell_add K L) =
            rh_pl_add (rh_cell_support K) (rh_cell_support L)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_PL_EXT THEN X_GEN_TAC `P:real^2` THEN
  REWRITE_TAC[RH_PL_ADD_APPLY; GSYM REAL_LE_ANTISYM] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_CELL_SUPPORT_LE; RH_CELL_ADD; rh_cell_add; IN_ELIM_THM] THEN
    ASM_SMT_TAC[DOT_LADD; RH_CELL_INNER_LE_SUPPORT];
    MP_TAC(SPEC_ALL RH_CELL_SUPPORT_ATTAINED) THEN
    MP_TAC(ISPECL [`L:real^2->bool`; `P:real^2`] RH_CELL_SUPPORT_ATTAINED) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:real^2` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `x:real^2` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[GSYM DOT_LADD] THEN
    MATCH_MP_TAC RH_CELL_INNER_LE_SUPPORT THEN
    ASM_SIMP_TAC[RH_CELL_ADD; rh_cell_add; IN_ELIM_THM] THEN
    ASM_MESON_TAC[]]);;

let RH_CELL_SUPPORT_SMUL_EVAL = prove
 (`!(K:real^2->bool) a P.
        rh_cell K
        ==> rh_pl_fun (rh_cell_support (rh_cell_smul a K)) P =
            rh_pl_fun (rh_cell_support K) (a % P)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN
  ASM_SMT_TAC[RH_CELL_SUPPORT_LE; RH_CELL_SMUL; RH_CELL_COE_SMUL;
    DOT_LMUL; DOT_RMUL; RH_CELL_INNER_LE_SUPPORT; IN_IMAGE]);;

let RH_CELL_HOMOG_SUPPORT = prove
 (`!K:real^2->bool. rh_cell K ==> rh_pl_homog (rh_cell_support K)`,
  ASM_SMT_TAC[rh_pl_homog; REAL_LE_ANTISYM; DOT_RMUL;
    REAL_LE_LMUL; RH_CELL_INNER_LE_SUPPORT; RH_CELL_SUPPORT_ATTAINED]);;

let RH_CELL_SUPPORT_SMUL = prove
 (`!(K:real^2->bool) a.
        rh_cell K /\ &0 <= a
        ==> rh_cell_support (rh_cell_smul a K) =
            rh_pl_smul a (rh_cell_support K)`,
  ASM_SMT_TAC[RH_PL_EXT; RH_CELL_SUPPORT_SMUL_EVAL; RH_PL_SMUL_APPLY;
    RH_CELL_HOMOG_SUPPORT; rh_pl_homog]);;

let RH_CELL_SUPPORT_HULL_LE = prove
 (`!(s:real^2->bool) P r.
        FINITE s
        ==> (rh_pl_fun (rh_cell_support (rh_cell_hull s)) P <= r <=>
             &0 <= r /\ !x. x IN s ==> x dot P <= r)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_CELL_SUPPORT_LE; RH_CELL_HULL;
    rh_cell_hull; RH_CELL_FORALL_SUBSET_LEMMA] THEN
  ONCE_REWRITE_TAC[DOT_SYM] THEN
  SIMP_TAC[SUBSET_HULL; CONVEX_HALFSPACE_LE; INSERT_SUBSET; IN_ELIM_THM;
    DOT_RZERO]);;

let RH_CELL_SUPPORT_SEG = prove
 (`!x P:real^2.
        rh_pl_fun (rh_cell_support (rh_cell_seg x)) P = max (x dot P) (&0)`,
  REPEAT GEN_TAC THEN
  ASM_SMT_TAC[REAL_LE_ANTISYM; rh_cell_seg;
    RH_CELL_SUPPORT_HULL_LE; FINITE_SING]);;

let RH_CELL_SUPPORT_OF_CONVEX_HULL = prove
 (`!(K:real^2->bool) s P.
        rh_cell K /\ FINITE s /\ ~(s = {}) /\ convex hull s = K
        ==> rh_pl_fun (rh_cell_support K) P = sup (IMAGE (\x. x dot P) s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_CELL_SUPPORT_LE] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[RH_CELL_FORALL_SUBSET_LEMMA] THEN
    MATCH_MP_TAC HULL_MINIMAL THEN ONCE_REWRITE_TAC[DOT_SYM] THEN
    REWRITE_TAC[CONVEX_HALFSPACE_LE; SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `x:real^2` THEN DISCH_TAC THEN ONCE_REWRITE_TAC[DOT_SYM] THEN
    MP_TAC(ISPEC `IMAGE (\x:real^2. x dot P) s` SUP_FINITE) THEN
    ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; FORALL_IN_IMAGE];
    ASM_SIMP_TAC[REAL_SUP_LE_FINITE; FINITE_IMAGE; IMAGE_EQ_EMPTY;
                 FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[RH_CELL_INNER_LE_SUPPORT; HULL_INC]]);;
