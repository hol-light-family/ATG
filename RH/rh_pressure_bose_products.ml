(* ========================================================================= *)
(* The basic Bose pressure laws derived from the sector calculus:            *)
(* relabeling (RH_BOSE_PRESS_COMAP), the empty system (RH_BOSE_PRESS_EMPTY), *)
(* a single wire (RH_BOSE_WIRE), products of systems (RH_BOSE_PRESS_PROD),   *)
(* and the invariance under adding rows (RH_BOSE_PRESS_ADD_ROWS).            *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_bose_mono.ml, RH/rh_pressure_bose_basic.ml,      *)
(* RH/rh_pressure_split.ml).                                                 *)
(*  - The statements are the corresponding conjuncts of rh_bose_law_at       *)
(*    (RH/rh_pressure_bose_law.ml) with the hypothesis rh_pricing r k pr     *)
(*    (RH_BOSE_WIRE and RH_BOSE_PRESS_ADD_ROWS also with &0 < t); the graded *)
(*    law is not a hypothesis (the laws at a pricing are RH_BOSE_MONO_LAWS,  *)
(*    from the theorem RH_GRADED_LAW). A relabeling is e with                *)
(*    BIJ e Ms (rh_bose_l TT); in RH_BOSE_PRESS_EMPTY the carrier of the     *)
(*    label view is not empty; the product of the weights w and v is         *)
(*    rh_bose_weight_prod k (ixprod (rh_bose_l TT) (rh_bose_l UU)) ixfst     *)
(*    ixsnd ixinl ixinr w v.                                                 *)
(*  - In RH_BOSE_POWERS_PROD the tap degrees of the product are              *)
(*    rh_graded_sum_elim (rh_bose_i TT) (rh_bose_i UU) i j, and the signals  *)
(*    of the first factor are pulled back to the pairs of labels by          *)
(*    rh_signal_comap (ixprod (rh_bose_l TT) (rh_bose_l UU)) ixfst.          *)
(*  - In RH_BOSE_WIRE the argument of log is positive whenever the factor    *)
(*    norm is nonzero (the product is 0 otherwise); the wire conjunct of     *)
(*    rh_bose_law_at has the same form.                                      *)
(*  - The table of a product system (rh_bose_table) and the product of the   *)
(*    tables (rh_graded_prod) agree only on the row, tap, label and degree   *)
(*    sets (the record components are normalized differently), so their      *)
(*    equality is not stated; RH_BOSE_PRESS_PROD is proved through the laws. *)
(*  - Internal: RH_BOSE_PRODUCTS_... (projections of the operations, the     *)
(*    score and the entries of products, the entries of added rows,          *)
(*    coefficients of products of series renamed into the two blocks of      *)
(*    ixsum, the seat comparisons).                                          *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 44 of the 46 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_pressure_bose_mono.ml";;
needs "RH/rh_pressure_bose_basic.ml";;
needs "RH/rh_pressure_split.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Relabeling, the empty system, a wire.                                     *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_PRODUCTS_SERIES_COMAP = prove
 (`!(pr:pricing)
    (Ms:M->bool) (f:M->L) (z:L->(X->num)->A) l.
        l IN Ms
        ==> rh_bose_series pr l (rh_signal_comap Ms f z) =
            rh_bose_series pr (f l) z`,
  SIMP_TAC[rh_bose_series; RH_SIGNAL_COMAP_APPLY]);;

let RH_BOSE_PRODUCTS_BIJ_I = prove
 (`!s:A->bool. BIJ I s s`,
  REWRITE_TAC[BIJ; INJ; SURJ; I_THM] THEN MESON_TAC[]);;

let RH_BOSE_PRODUCTS_CENTER_COMAP = prove
 (`!(V:(real^2)view) Ms e.
        (!x y. x IN Ms /\ y IN Ms /\ e x = e y ==> x = y)
        ==> rh_view_center (rh_view_comap Ms V e) =
            rh_view_comap Ms (rh_view_center V) e`,
  ASM_SMT_TAC[RH_VIEW_EXT; RH_VIEW_REL_CENTER; RH_VIEW_REL_COMAP]);;

let RH_BOSE_PRODUCTS_COMAP = prove
 (`!(TT:(A)rh_bose) Ms e.
        rh_bose_label (rh_bose_comap TT Ms e) =
          rh_view_comap Ms (rh_bose_label TT) e /\
        rh_bose_x (rh_bose_comap TT Ms e) = rh_bose_x TT /\
        rh_bose_row (rh_bose_comap TT Ms e) = rh_bose_row TT /\
        rh_bose_i (rh_bose_comap TT Ms e) = rh_bose_i TT /\
        rh_bose_loc (rh_bose_comap TT Ms e) = rh_bose_loc TT`,
  REWRITE_TAC[rh_bose_comap; rh_bose_label; rh_bose_x; rh_bose_row;
              rh_bose_i; rh_bose_loc]);;

let RH_BOSE_PRODUCTS_SCORE_COMAP = prove
 (`!(TT:(A)rh_bose) Ms e t.
        rh_bose_score (rh_bose_comap TT Ms e) t = rh_bose_score TT t`,
  REWRITE_TAC[FUN_EQ_THM; rh_bose_score; RH_BOSE_PRODUCTS_COMAP]);;

let RH_BOSE_PRESS_COMAP = prove
 (`!(r:A ring) (k:B ring) TT pr t Ms e w.
        rh_pricing r k pr /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE Ms /\
        FINITE (rh_bose_x TT) /\ BIJ e Ms (rh_bose_l TT) /\
        w IN ring_carrier (rh_bose_weights k TT)
        ==> rh_bose_press k (rh_bose_comap TT Ms e) pr t
              (rh_bose_weight_comap Ms e w) =
            rh_bose_press k TT pr t w`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `TT:(A)rh_bose`; `Ms:idx->bool`; `e:idx->idx`]
         RH_BOSE_COMAP) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[BIJ; INJ]; STRIP_TAC] THEN
  ASM_SIMP_TAC[GSYM RH_BOSE_TABLE_PRESSURE; RH_BOSE_PRODUCTS_COMAP] THEN
  MP_TAC(SPEC_ALL RH_BOSE_MONO_LAWS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP RH_BOSE_MONO_REINDEX_FIELD) THEN
  MAP_EVERY EXISTS_TAC [`e:idx->idx`; `I:(idx->num)#(idx->num)->(idx->num)#(idx->num)`] THEN
  ASM_SIMP_TAC[RH_BOSE_MONO_TABLE_GRADED; RH_BOSE_PRODUCTS_COMAP; RH_BOSE_MONO_TABLE;
               I_THM; RH_BOSE_PRODUCTS_SCORE_COMAP] THEN
  ASM_SMT_TAC[BIJ; INJ; rh_bose_degrees; RH_BOSE_PRODUCTS_COMAP; RH_BOSE_PRODUCTS_BIJ_I;
    RH_BOSE_PRODUCTS_CENTER_COMAP; rh_graded_deg_rel; RH_BOSE_MONO_TABLE; rh_bose_entry;
    RH_BOSE_WEIGHT_COMAP_APPLY; RH_BOSE_POWERS_COMAP; RH_BOSE_PRODUCTS_SERIES_COMAP]);;

let RH_BOSE_PRODUCTS_FIELD = prove
 (`!(r:A ring) (k:B ring) pr. rh_pricing r k pr ==> field k`,
  ASM_SMT_TAC[rh_pricing; rh_plane_price; rh_price; RH_FLEX_PRICE_FIELD]);;

let RH_BOSE_PRODUCTS_MAP_POLY_1 = prove
 (`!(r:A ring) (k:B ring) h.
        ring_homomorphism (r,k) h ==> h o (poly_1 r:(V->num)->A) = poly_1 k`,
  ASM_SMT_TAC[FUN_EQ_THM; o_THM; poly_1; poly_const; RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_0]);;

let RH_BOSE_PRODUCTS_EMPTY = prove
 (`!(r:A ring) V.
        rh_bose r (rh_bose_empty V) /\
        rh_bose_l (rh_bose_empty V:(A)rh_bose) = rh_view_carrier V /\
        rh_bose_x (rh_bose_empty V:(A)rh_bose) = {} /\
        rh_bose_i (rh_bose_empty V:(A)rh_bose) = {} /\
        rh_bose_label (rh_bose_empty V:(A)rh_bose) = V`,
  ASM_SIMP_TAC[RH_BOSE_EMPTY; rh_bose_empty; rh_bose_l; rh_bose_x; rh_bose_i; rh_bose_label]);;

let RH_BOSE_PRODUCTS_EMPTY_ENTRY = prove
 (`!(r:A ring) (k:B ring) pr V l.
        rh_pricing r k pr /\ l IN rh_view_carrier V
        ==> rh_bose_entry r k (rh_bose_empty V:(A)rh_bose) pr
              (ring_1 (rh_bose_weights k (rh_bose_empty V:(A)rh_bose))) l
              rh_graded_deg_zero = ring_1 k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (r:A ring,k:B ring) (rh_pricing_map pr)`
  ASSUME_TAC THENL [ASM_SMT_TAC[rh_pricing]; ALL_TAC] THEN
  ASM_SIMP_TAC[rh_bose_entry; rh_bose_series; rh_bose_powers; rh_bose_weights; rh_bose_signals;
    RH_BOSE_PRODUCTS_EMPTY; RING_PRODUCT_CLAUSES; RH_SIGNAL_RING; RH_BOSE_WEIGHT_RING; RESTRICTION;
    RH_BOSE_PRODUCTS_MAP_POLY_1; POLY_MUL_LID; RING_POWERSERIES_1] THEN
  REWRITE_TAC[rh_graded_deg_zero; poly_1; poly_const; monomial_1]);;

let RH_BOSE_PRESS_EMPTY = prove
 (`!(r:A ring) (k:B ring) pr t V.
        rh_pricing r k pr /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {})
        ==> rh_bose_press k (rh_bose_empty V:(A)rh_bose) pr t
              (ring_1 (rh_bose_weights k (rh_bose_empty V:(A)rh_bose))) =
            lib_ereal (rh_price_center k (rh_pricing_price pr) V)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_BOSE_PRODUCTS_EMPTY) THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM RH_BOSE_TABLE_PRESSURE; FINITE_EMPTY] THEN
  MP_TAC(SPEC_ALL RH_BOSE_MONO_LAWS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RH_BOSE_MONO_FINITE_FIELD) THEN
  DISCH_THEN(MP_TAC o SPEC
    `rh_bose_table (r:A ring) (k:B ring) (rh_bose_empty V) pr t
       (ring_1 (rh_bose_weights k (rh_bose_empty V:(A)rh_bose)))`) THEN
  ASM_SIMP_TAC[RH_BOSE_MONO_TABLE_GRADED; RH_BOSE_MONO_TABLE; FINITE_EMPTY] THEN
  ANTS_TAC THENL
   [FIRST_X_ASSUM(X_CHOOSE_TAC `l:idx` o GEN_REWRITE_RULE I
      [GSYM MEMBER_NOT_EMPTY]) THEN
    MAP_EVERY EXISTS_TAC [`l:idx`; `rh_graded_deg_zero:(idx->num)#(idx->num)`] THEN
    ASM_SIMP_TAC[RH_BOSE_PRODUCTS_EMPTY_ENTRY; rh_bose_degrees; rh_graded_degs; IN_ELIM_THM;
      rh_graded_deg_zero; RH_BOSE_PRODUCTS_FIELD; FIELD_NONTRIVIAL];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[rh_price_center; LIB_EREAL_INJ] THEN ASM_SMT_TAC[RH_PRICE_VIEW_API_COST_CONGR;
    RH_VIEW_REL_CENTER; RH_BOSE_PRODUCTS_EMPTY_ENTRY]);;

let RH_BOSE_PRODUCTS_POLY_MUL_1 = prove
 (`!(k:B ring) (Xs:V->bool) p.
        p IN ring_carrier (poly_ring k Xs) ==> poly_mul k (poly_1 k) p = p`,
  ASM_SMT_TAC[POLY_RING_CLAUSES; RING_MUL_LID]);;

let RH_BOSE_PRODUCTS_WIRE_TAP = prove
 (`!(r:A ring) rp ap.
        rh_bose_tap (rh_bose_model r {ixunit} (\x. rp) {ixunit} (\i. ap)
                       (\i x. ring_1 r)) ixunit =
        rh_signal_var r {ixunit} ixunit`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_bose_model; rh_bose_tap; RESTRICTION; IN_SING] THEN
  REWRITE_TAC[rh_signal_lin; rh_signal_var; RESTRICTION_EXTENSION; IN_SING] THEN
  X_GEN_TAC `l:idx` THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[RESTRICTION; IN_SING; RING_SUM_SING; POLY_CONST_1] THEN
  ASM_SMT_TAC[POLY_VAR; RH_BOSE_PRODUCTS_POLY_MUL_1]);;

let RH_BOSE_PRODUCTS_WIRE_ENTRY = prove
 (`!(r:A ring) (k:B ring) pr rp ap d.
        rh_pricing r k pr /\ d IN rh_graded_degs {ixunit} {ixunit}
        ==> rh_bose_entry r k
              (rh_bose_model r {ixunit} (\x. rp) {ixunit} (\i. ap)
                 (\i x. ring_1 r)) pr
              (ring_1 (rh_bose_weight_ring k {ixunit} {ixunit})) ixunit d =
            if FST d ixunit = SND d ixunit then ring_1 k else ring_0 k`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `M = rh_bose_model (r:A ring) {ixunit} (\x. rp) {ixunit} (\i. ap)
                    (\i x. ring_1 r)` THEN
  SUBGOAL_THEN `rh_bose_l (M:(A)rh_bose) = {ixunit} /\ rh_bose_x M = {ixunit} /\
                rh_bose_i M = {ixunit} /\
                rh_bose_tap M ixunit = rh_signal_var r {ixunit} ixunit`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "M" THEN REWRITE_TAC[RH_BOSE_PRODUCTS_WIRE_TAP; rh_bose_model; rh_bose_l;
      rh_bose_label; rh_bose_x; rh_bose_i; RH_VIEW_REL_BOT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[rh_bose_entry; rh_bose_series; rh_bose_powers; rh_bose_signals; RING_PRODUCT_SING;
    RING_POW; RH_SIGNAL_VAR; IN_SING] THEN
  REWRITE_TAC[rh_signal_ring; RING_POW_PRODUCT_RING; RH_BOSE_WEIGHT_RING;
              RESTRICTION; IN_SING] THEN
  REWRITE_TAC[rh_signal_var; RESTRICTION; IN_SING; POLY_RING_VAR_POW] THEN
  SUBGOAL_THEN
   `rh_pricing_map (pr:pricing) o
    (\m. if m = (\j. if j = ixunit then SND (d:(idx->num)#(idx->num)) ixunit else 0)
         then ring_1 (r:A ring) else ring_0 r) =
    ring_pow (poly_ring (k:B ring) {ixunit}) (poly_var k ixunit) (SND d ixunit)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[POLY_RING_VAR_POW; FUN_EQ_THM; o_THM; RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_0;
      rh_pricing];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow (poly_ring (k:B ring) {ixunit}) (poly_var k ixunit)
                  (SND (d:(idx->num)#(idx->num)) ixunit) IN
                ring_carrier (poly_ring k {ixunit})` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_POW THEN REWRITE_TAC[POLY_VAR; IN_SING]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RH_BOSE_PRODUCTS_POLY_MUL_1 th]) THEN
  REWRITE_TAC[POLY_RING_VAR_POW] THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  UNDISCH_TAC `d IN rh_graded_degs {ixunit} {ixunit}` THEN
  REWRITE_TAC[rh_graded_degs; IN_ELIM_THM; IN_SING] THEN ASM_SMT_TAC[]);;

let RH_BOSE_WIRE = prove
 (`!(r:A ring) (k:B ring) pr t rp ap.
        rh_pricing r k pr /\ &0 < t /\
        rh_pair_b ap < rh_pair_b rp
        ==> rh_bose_press k
              (rh_bose_model r {ixunit} (\x. rp) {ixunit} (\i. ap)
                 (\i x. ring_1 r)) pr t
              (ring_1 (rh_bose_weight_ring k {ixunit} {ixunit})) =
            lib_ereal (norm (rh_pair_site ap - rh_pair_site rp) *
                       log (&1 / (&1 - exp (((rh_pair_b ap - rh_pair_b rp) / t) /
                                            norm (rh_pair_site ap -
                                                  rh_pair_site rp)))))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `M = rh_bose_model (r:A ring) {ixunit} (\x. rp) {ixunit} (\i. ap)
                    (\i x. ring_1 r)` THEN
  SUBGOAL_THEN `rh_bose (r:A ring) M /\ rh_bose_l (M:(A)rh_bose) = {ixunit} /\
                rh_bose_x M = {ixunit} /\ rh_bose_i M = {ixunit} /\
                rh_bose_row M ixunit = rp /\ rh_bose_loc M ixunit = ap`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "M" THEN SIMP_TAC[RH_BOSE_MODEL; FINITE_SING; rh_bose_model; rh_bose_x; rh_bose_i;
      rh_bose_row; rh_bose_loc; RESTRICTION; IN_SING];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RH_BOSE_TABLE_PRESSURE; FINITE_SING] THEN
  MP_TAC(SPEC_ALL RH_BOSE_MONO_LAWS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RH_BOSE_MONO_WIRE_FIELD) THEN
  DISCH_THEN(MP_TAC o SPECL
    [`rh_bose_table (r:A ring) (k:B ring) M pr t
        (ring_1 (rh_bose_weight_ring k {ixunit} {ixunit}))`;
     `ixunit`; `ixunit`; `(rh_pair_b ap - rh_pair_b rp) / t`]) THEN
  ASM_SIMP_TAC[RH_BOSE_MONO_TABLE_GRADED; RH_BOSE_MONO_TABLE; FINITE_SING;
               IN_SING; NOT_INSERT_EMPTY] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN EXPAND_TAC "M" THEN
      MATCH_MP_TAC RH_BOSE_PRODUCTS_WIRE_ENTRY THEN
      UNDISCH_TAC `d IN rh_bose_degrees (M:(A)rh_bose)` THEN
      ASM_REWRITE_TAC[rh_bose_degrees];
      ASM_SIMP_TAC[REAL_LT_LDIV_EQ; REAL_MUL_LZERO] THEN ASM_REAL_ARITH_TAC;
      ASM_SMT_TAC[FINITE_SING; RH_BOSE_SCORE_FINITE; SUM_SING; real_div]];
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Products.                                                                 *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_PRODUCTS_HOM_LEFT = prove
 (`!(r:A ring) Ls Ms Xs Ys.
        ring_homomorphism
          (rh_signal_ring r Ls Xs,rh_signal_ring r (ixprod Ls Ms) (ixsum Xs Ys))
          (rh_signal_comap (ixprod Ls Ms) ixfst o rh_signal_rename r Ls ixinl)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `rh_signal_ring (r:A ring) (Ls:idx->bool) (ixsum Xs Ys)` THEN
  ASM_SMT_TAC[RH_SIGNAL_RENAME; TR_BASIC_IXINL_IN_IXSUM; RH_SIGNAL_COMAP; TR_BASIC_IN_IXPROD;
    TR_BASIC_IXPAIR]);;

let RH_BOSE_PRODUCTS_HOM_RIGHT = prove
 (`!(r:A ring) Ls Ms Xs Ys.
        ring_homomorphism
          (rh_signal_ring r Ms Ys,rh_signal_ring r (ixprod Ls Ms) (ixsum Xs Ys))
          (rh_signal_comap (ixprod Ls Ms) ixsnd o rh_signal_rename r Ms ixinr)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `rh_signal_ring (r:A ring) (Ms:idx->bool) (ixsum Xs Ys)` THEN
  ASM_SMT_TAC[RH_SIGNAL_RENAME; TR_BASIC_IXINL_IN_IXSUM; RH_SIGNAL_COMAP; TR_BASIC_IN_IXPROD;
    TR_BASIC_IXPAIR]);;

let RH_BOSE_PRODUCTS_PROD_PROJ = prove
 (`!(r:A ring) TT UU.
        rh_bose_label (rh_bose_prod r TT UU) =
          rh_view_prod (rh_bose_label TT) (rh_bose_label UU) /\
        rh_bose_x (rh_bose_prod r TT UU) = ixsum (rh_bose_x TT) (rh_bose_x UU) /\
        rh_bose_row (rh_bose_prod r TT UU) =
          RESTRICTION (ixsum (rh_bose_x TT) (rh_bose_x UU))
            (ixcase (rh_bose_row TT) (rh_bose_row UU)) /\
        rh_bose_i (rh_bose_prod r TT UU) = ixsum (rh_bose_i TT) (rh_bose_i UU) /\
        rh_bose_loc (rh_bose_prod r TT UU) =
          RESTRICTION (ixsum (rh_bose_i TT) (rh_bose_i UU))
            (ixcase (rh_bose_loc TT) (rh_bose_loc UU)) /\
        rh_bose_tap (rh_bose_prod r TT UU) =
          RESTRICTION (ixsum (rh_bose_i TT) (rh_bose_i UU))
            (ixcase
              (\i. rh_signal_comap (ixprod (rh_bose_l TT) (rh_bose_l UU)) ixfst
                     (rh_signal_rename r (rh_bose_l TT) ixinl (rh_bose_tap TT i)))
              (\i. rh_signal_comap (ixprod (rh_bose_l TT) (rh_bose_l UU)) ixsnd
                     (rh_signal_rename r (rh_bose_l UU) ixinr (rh_bose_tap UU i))))`,
  REWRITE_TAC[rh_bose_prod; rh_bose_label; rh_bose_x; rh_bose_row; rh_bose_i;
              rh_bose_loc; rh_bose_tap]);;

let RH_BOSE_POWERS_PROD = prove
 (`!(r:A ring) TT UU i j.
        rh_bose r TT /\ rh_bose r UU
        ==> rh_bose_powers r (rh_bose_prod r TT UU)
              (rh_graded_sum_elim (rh_bose_i TT) (rh_bose_i UU) i j) =
            ring_mul
              (rh_signal_ring r (ixprod (rh_bose_l TT) (rh_bose_l UU))
                 (ixsum (rh_bose_x TT) (rh_bose_x UU)))
              (rh_signal_comap (ixprod (rh_bose_l TT) (rh_bose_l UU)) ixfst
                 (rh_signal_rename r (rh_bose_l TT) ixinl (rh_bose_powers r TT i)))
              (rh_signal_comap (ixprod (rh_bose_l TT) (rh_bose_l UU)) ixsnd
                 (rh_signal_rename r (rh_bose_l UU) ixinr
                    (rh_bose_powers r UU j)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (rh_bose_i (TT:(A)rh_bose)) /\
                FINITE (rh_bose_i (UU:(A)rh_bose)) /\
                (!i. i IN rh_bose_i TT
                     ==> rh_bose_tap TT i IN ring_carrier (rh_bose_signals r TT)) /\
                (!i. i IN rh_bose_i UU
                     ==> rh_bose_tap UU i IN ring_carrier (rh_bose_signals r UU))`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[rh_bose]; ALL_TAC] THEN
  ASM_SIMP_TAC[rh_bose_powers; rh_bose_signals; RH_BOSE_PRODUCTS_PROD_PROJ; RH_BOSE_PROD;
    RH_BOSE_RING_PRODUCT_IXSUM] THEN
  REWRITE_TAC[RESTRICTION; TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXCASE;
              RH_BOSE_SUM_ELIM_IXCASE] THEN
  BINOP_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `rh_bose_l (TT:(A)rh_bose)`;
                   `rh_bose_l (UU:(A)rh_bose)`; `rh_bose_x (TT:(A)rh_bose)`;
                   `rh_bose_x (UU:(A)rh_bose)`] RH_BOSE_PRODUCTS_HOM_LEFT);
    MP_TAC(ISPECL [`r:A ring`; `rh_bose_l (TT:(A)rh_bose)`;
                   `rh_bose_l (UU:(A)rh_bose)`; `rh_bose_x (TT:(A)rh_bose)`;
                   `rh_bose_x (UU:(A)rh_bose)`] RH_BOSE_PRODUCTS_HOM_RIGHT)] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(fun th -> W(MP_TAC o PART_MATCH (lhand o rand)
    (REWRITE_RULE[o_THM] (MATCH_MP RING_HOMOMORPHISM_PRODUCT th)) o rand o snd)) THEN
  ASM_SMT_TAC[rh_bose_signals; RING_POW; RING_PRODUCT_EQ; o_THM; RING_HOMOMORPHISM_POW]);;

let RH_BOSE_PRODUCTS_JOIN_APPLY = prove
 (`(!s t x. rh_graded_sum_elim (:idx) (:idx) s t (ixinl x) = s x) /\
   (!s t y. rh_graded_sum_elim (:idx) (:idx) s t (ixinr y) = t y)`,
  REWRITE_TAC[RH_BOSE_SUM_ELIM_IXCASE; IN_UNIV]);;

let RH_BOSE_PRODUCTS_JOIN_EQ = prove
 (`!s t s' t'. rh_graded_sum_elim (:idx) (:idx) s t =
               rh_graded_sum_elim (:idx) (:idx) s' t' <=> s = s' /\ t = t'`,
  REPEAT GEN_TAC THEN EQ_TAC THEN SIMP_TAC[] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN ASM_SMT_TAC[RH_BOSE_PRODUCTS_JOIN_APPLY]);;

let RH_BOSE_PRODUCTS_JOIN_MUL = prove
 (`!i j i' j'.
        monomial_mul (rh_graded_sum_elim (:idx) (:idx) i j)
                     (rh_graded_sum_elim (:idx) (:idx) i' j') =
        rh_graded_sum_elim (:idx) (:idx) (monomial_mul i i') (monomial_mul j j')`,
  REWRITE_TAC[FUN_EQ_THM; monomial_mul; rh_graded_sum_elim] THEN
  ASM_SMT_TAC[TR_BASIC_IN_IXSUM; TR_BASIC_IXCASE]);;

let RH_BOSE_PRODUCTS_JOIN_SPLIT = prove
 (`!m1 m2 s t.
        monomial_mul m1 m2 = rh_graded_sum_elim (:idx) (:idx) s t
        ==> m1 = rh_graded_sum_elim (:idx) (:idx) (\x. m1 (ixinl x))
                                    (\y. m1 (ixinr y)) /\
            m2 = rh_graded_sum_elim (:idx) (:idx) (\x. m2 (ixinl x))
                                    (\y. m2 (ixinr y))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; monomial_mul] THEN DISCH_TAC THEN
  CONJ_TAC THEN X_GEN_TAC `c:idx` THEN REWRITE_TAC[rh_graded_sum_elim] THEN
  (COND_CASES_TAC THENL
    [FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [TR_BASIC_IN_IXSUM]) THEN
     ASM_REWRITE_TAC[TR_BASIC_IXCASE];
     FIRST_X_ASSUM(MP_TAC o SPEC `c:idx`) THEN
     ASM_SIMP_TAC[rh_graded_sum_elim; ADD_EQ_0]]));;

let RH_BOSE_PRODUCTS_PUSH_INL = prove
 (`!m. rh_mv_push ixinl m = rh_graded_sum_elim (:idx) (:idx) m monomial_1`,
  GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; rh_mv_push; rh_graded_sum_elim] THEN
  X_GEN_TAC `c:idx` THEN COND_CASES_TAC THENL
   [FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [TR_BASIC_IN_IXSUM]) THEN
    ASM_REWRITE_TAC[TR_BASIC_IXCASE; TR_BASIC_IXSUM_INJ; monomial_1] THENL
     [ASM_CASES_TAC `(m:idx->num) x = 0` THENL
       [SUBGOAL_THEN `{x':idx | x' = x /\ ~(m x' = 0)} = {}` SUBST1_TAC THENL
         [ASM SET_TAC[]; ASM_REWRITE_TAC[NSUM_CLAUSES]];
        SUBGOAL_THEN `{x':idx | x' = x /\ ~(m x' = 0)} = {x}` SUBST1_TAC THENL
         [ASM SET_TAC[]; REWRITE_TAC[NSUM_SING]]];
      REWRITE_TAC[EMPTY_GSPEC; NSUM_CLAUSES]];
    SUBGOAL_THEN `{x:idx | ixinl x = c /\ ~(m x = 0)} = {}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
      ASM_MESON_TAC[TR_BASIC_IXINL_IN_IXSUM; IN_UNIV];
      REWRITE_TAC[NSUM_CLAUSES]]]);;

let RH_BOSE_PRODUCTS_PUSH_INR = prove
 (`!m. rh_mv_push ixinr m = rh_graded_sum_elim (:idx) (:idx) monomial_1 m`,
  GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; rh_mv_push; rh_graded_sum_elim] THEN
  X_GEN_TAC `c:idx` THEN COND_CASES_TAC THENL
   [FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [TR_BASIC_IN_IXSUM]) THEN
    ASM_REWRITE_TAC[TR_BASIC_IXCASE; TR_BASIC_IXSUM_INJ; monomial_1] THENL
     [REWRITE_TAC[EMPTY_GSPEC; NSUM_CLAUSES];
      ASM_CASES_TAC `(m:idx->num) y = 0` THENL
       [SUBGOAL_THEN `{x:idx | x = y /\ ~(m x = 0)} = {}` SUBST1_TAC THENL
         [ASM SET_TAC[]; ASM_REWRITE_TAC[NSUM_CLAUSES]];
        SUBGOAL_THEN `{x:idx | x = y /\ ~(m x = 0)} = {y}` SUBST1_TAC THENL
         [ASM SET_TAC[]; REWRITE_TAC[NSUM_SING]]]];
    SUBGOAL_THEN `{x:idx | ixinr x = c /\ ~(m x = 0)} = {}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
      ASM_MESON_TAC[TR_BASIC_IXINL_IN_IXSUM; IN_UNIV];
      REWRITE_TAC[NSUM_CLAUSES]]]);;

let RH_BOSE_PRODUCTS_RENAME_INL_COEFF = prove
 (`!(k:B ring) a s t.
        ring_powerseries k a
        ==> rh_mv_rename k ixinl a (rh_graded_sum_elim (:idx) (:idx) s t) =
            if t = monomial_1 then a s else ring_0 k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_powerseries] THEN STRIP_TAC THEN
  REWRITE_TAC[rh_mv_rename; RH_BOSE_PRODUCTS_PUSH_INL; RH_BOSE_PRODUCTS_JOIN_EQ] THEN
  ASM_CASES_TAC `t:idx->num = monomial_1` THEN ASM_REWRITE_TAC[] THENL
   [ASM_CASES_TAC `FINITE(monomial_vars(s:idx->num))` THENL
     [SUBGOAL_THEN `{m:idx->num | FINITE(monomial_vars m) /\ m = s} = {s}`
      SUBST1_TAC THENL [ASM SET_TAC[]; ASM_REWRITE_TAC[RING_SUM_SING]];
      SUBGOAL_THEN `{m:idx->num | FINITE(monomial_vars m) /\ m = s} = {}`
      SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SMT_TAC[RING_SUM_CLAUSES; INFINITE]];
    REWRITE_TAC[EMPTY_GSPEC; RING_SUM_CLAUSES]]);;

let RH_BOSE_PRODUCTS_RENAME_INR_COEFF = prove
 (`!(k:B ring) b s t.
        ring_powerseries k b
        ==> rh_mv_rename k ixinr b (rh_graded_sum_elim (:idx) (:idx) s t) =
            if s = monomial_1 then b t else ring_0 k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_powerseries] THEN STRIP_TAC THEN
  REWRITE_TAC[rh_mv_rename; RH_BOSE_PRODUCTS_PUSH_INR; RH_BOSE_PRODUCTS_JOIN_EQ] THEN
  ASM_CASES_TAC `s:idx->num = monomial_1` THEN ASM_REWRITE_TAC[] THENL
   [ASM_CASES_TAC `FINITE(monomial_vars(t:idx->num))` THENL
     [SUBGOAL_THEN `{m:idx->num | FINITE(monomial_vars m) /\ m = t} = {t}`
      SUBST1_TAC THENL [ASM SET_TAC[]; ASM_REWRITE_TAC[RING_SUM_SING]];
      SUBGOAL_THEN `{m:idx->num | FINITE(monomial_vars m) /\ m = t} = {}`
      SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SMT_TAC[RING_SUM_CLAUSES; INFINITE]];
    REWRITE_TAC[EMPTY_GSPEC; RING_SUM_CLAUSES]]);;

let RH_BOSE_PRODUCTS_FORALL_SPLIT = prove
 (`!s t P. (!m1 m2. monomial_mul m1 m2 = rh_graded_sum_elim (:idx) (:idx) s t
                    ==> P m1 m2) <=>
           (!i j i' j'.
              monomial_mul (rh_graded_sum_elim (:idx) (:idx) i j)
                           (rh_graded_sum_elim (:idx) (:idx) i' j') =
              rh_graded_sum_elim (:idx) (:idx) s t
              ==> P (rh_graded_sum_elim (:idx) (:idx) i j)
                    (rh_graded_sum_elim (:idx) (:idx) i' j'))`,
  ASM_SMT_TAC[RH_BOSE_PRODUCTS_JOIN_SPLIT]);;

let RH_BOSE_PRODUCTS_BLOCK_MUL = prove
 (`!(k:B ring) a b s t.
        ring_powerseries k a /\ ring_powerseries k b /\
        FINITE(monomial_vars s) /\ FINITE(monomial_vars t)
        ==> poly_mul k (rh_mv_rename k ixinl a) (rh_mv_rename k ixinr b)
                       (rh_graded_sum_elim (:idx) (:idx) s t) =
            ring_mul k (a s) (b t)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(!m. (a:(idx->num)->B) m IN ring_carrier k) /\
                (!m. (b:(idx->num)->B) m IN ring_carrier k)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ring_powerseries]; ALL_TAC] THEN
  REWRITE_TAC[poly_mul] THEN TRANS_TAC EQ_TRANS `ring_sum (k:B ring) {m1,m2 | monomial_mul m1 m2 =
    rh_graded_sum_elim (:idx) (:idx) s t} (\p:(idx->num)#(idx->num). if p = (rh_graded_sum_elim
    (:idx) (:idx) s monomial_1, rh_graded_sum_elim (:idx) (:idx) monomial_1 t) then ring_mul k
    ((a:(idx->num)->B) s) ((b:(idx->num)->B) t) else ring_0 k)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[FORALL_IN_GSPEC; RH_BOSE_PRODUCTS_FORALL_SPLIT] THEN
    REPEAT GEN_TAC THEN
    REWRITE_TAC[RH_BOSE_PRODUCTS_JOIN_MUL; RH_BOSE_PRODUCTS_JOIN_EQ; PAIR_EQ] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[RH_BOSE_PRODUCTS_RENAME_INL_COEFF;
                                RH_BOSE_PRODUCTS_RENAME_INR_COEFF] THEN
    ASM_CASES_TAC `j:idx->num = monomial_1` THEN
    ASM_CASES_TAC `i':idx->num = monomial_1` THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_0] THEN
    SUBGOAL_THEN `i:idx->num = s /\ j':idx->num = t` (fun th -> REWRITE_TAC[th]) THEN
    UNDISCH_TAC `monomial_mul (i:idx->num) i' = s` THEN
    UNDISCH_TAC `monomial_mul (j:idx->num) j' = t` THEN
    ASM_SIMP_TAC[monomial_mul; monomial_1; ADD_CLAUSES; ETA_AX];
    ASM_SIMP_TAC[RING_SUM_DELTA; IN_ELIM_PAIR_THM; RING_MUL; RH_BOSE_PRODUCTS_JOIN_MUL;
      monomial_mul; monomial_1; ADD_CLAUSES; ETA_AX]]);;

let RH_BOSE_PRODUCTS_SERIES_POWERSERIES = prove
 (`!(r:A ring) (k:B ring) pr (Ls:L->bool) (Xs:X->bool) z l.
        rh_pricing r k pr /\ z IN ring_carrier (rh_signal_ring r Ls Xs) /\ l IN Ls
        ==> ring_powerseries k (rh_bose_series pr l z)`,
  MESON_TAC[RH_BOSE_GATES_SERIES_IN]);;

let RH_BOSE_PRODUCTS_SERIES_MUL = prove
 (`!(r:A ring) (k:B ring) pr (Ls:L->bool) (Xs:X->bool) z1 z2 l.
        rh_pricing r k pr /\
        z1 IN ring_carrier (rh_signal_ring r Ls Xs) /\
        z2 IN ring_carrier (rh_signal_ring r Ls Xs) /\ l IN Ls
        ==> rh_bose_series pr l (ring_mul (rh_signal_ring r Ls Xs) z1 z2) =
            poly_mul k (rh_bose_series pr l z1) (rh_bose_series pr l z2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (r:A ring,k:B ring) (rh_pricing_map pr)`
  ASSUME_TAC THENL [ASM_SMT_TAC[rh_pricing]; ALL_TAC] THEN
  ASM_SIMP_TAC[RH_BOSE_SERIES_DEF] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`Ls:L->bool`; `Xs:X->bool`] o
    MATCH_MP RH_SIGNAL_MAP) THEN
  DISCH_THEN(fun th -> MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL th)) THEN
  DISCH_THEN(MP_TAC o SPECL [`z1:L->(X->num)->A`; `z2:L->(X->num)->A`]) THEN
  ASM_SIMP_TAC[RH_SIGNAL_RING; RESTRICTION]);;

let RH_BOSE_PRODUCTS_FF = prove
 (`(!n (P:(idx->num)->bool).
        FINITE {m | FINITE(monomial_vars m) /\ rh_mv_push ixinl m = n /\ P m}) /\
   (!n (P:(idx->num)->bool).
        FINITE {m | FINITE(monomial_vars m) /\ rh_mv_push ixinr m = n /\ P m})`,
  CONJ_TAC THEN REPEAT GEN_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{\x:idx. (n:idx->num) (ixinl x)}`;
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{\x:idx. (n:idx->num) (ixinr x)}`] THEN
  ASM_SMT_TAC[FINITE_SING; RH_BOSE_PRODUCTS_PUSH_INL;
    RH_BOSE_PRODUCTS_PUSH_INR; RH_BOSE_PRODUCTS_JOIN_APPLY]);;

let RH_BOSE_PRODUCTS_RENAME_MUL = prove
 (`(!(k:B ring) p q.
        ring_powerseries k p /\ ring_powerseries k q
        ==> rh_mv_rename k ixinl (poly_mul k p q) =
            poly_mul k (rh_mv_rename k ixinl p) (rh_mv_rename k ixinl q)) /\
   (!(k:B ring) p q.
        ring_powerseries k p /\ ring_powerseries k q
        ==> rh_mv_rename k ixinr (poly_mul k p q) =
            poly_mul k (rh_mv_rename k ixinr p) (rh_mv_rename k ixinr q))`,
  ASM_SIMP_TAC[RH_MV_RENAME_MUL; RH_BOSE_PRODUCTS_FF]);;

let RH_BOSE_PRODUCTS_ENTRY_PROD = prove
 (`!(r:A ring) (k:B ring) TT UU pr w v l d.
   rh_pricing r k pr /\ rh_bose r TT /\ rh_bose r UU /\
   FINITE (rh_bose_x TT) /\ FINITE (rh_bose_x UU) /\
   w IN ring_carrier (rh_bose_weights k TT) /\
   v IN ring_carrier (rh_bose_weights k UU) /\
   l IN ixprod (rh_bose_l TT) (rh_bose_l UU) /\
   d IN rh_graded_degs (ixsum (rh_bose_x TT) (rh_bose_x UU))
                       (ixsum (rh_bose_i TT) (rh_bose_i UU))
   ==> rh_bose_entry r k (rh_bose_prod r TT UU) pr
         (rh_bose_weight_prod k (ixprod (rh_bose_l TT) (rh_bose_l UU))
            ixfst ixsnd ixinl ixinr w v) l d =
       ring_mul k (rh_bose_entry r k TT pr w (ixfst l) (FST (rh_graded_split d)))
                  (rh_bose_entry r k UU pr v (ixsnd l) (SND (rh_graded_split d)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `l1:idx` (X_CHOOSE_THEN `l2:idx` STRIP_ASSUME_TAC) o
    GEN_REWRITE_RULE I [TR_BASIC_IN_IXPROD]) THEN
  ASM_REWRITE_TAC[TR_BASIC_IXPAIR] THEN
  SUBGOAL_THEN
   `SND (d:(idx->num)#(idx->num)) =
    rh_graded_sum_elim (rh_bose_i (TT:(A)rh_bose)) (rh_bose_i (UU:(A)rh_bose))
      (SND (FST (rh_graded_split d))) (SND (SND (rh_graded_split d))) /\
    FST d = rh_graded_sum_elim (:idx) (:idx)
      (FST (FST (rh_graded_split d))) (FST (SND (rh_graded_split d)))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `d IN rh_graded_degs (ixsum (rh_bose_x (TT:(A)rh_bose))
                                            (rh_bose_x (UU:(A)rh_bose)))
                                     (ixsum (rh_bose_i TT) (rh_bose_i UU))` THEN
    REWRITE_TAC[rh_graded_degs; IN_ELIM_THM; rh_graded_split; FUN_EQ_THM;
                rh_graded_sum_elim] THEN
    ASM_SMT_TAC[TR_BASIC_IN_IXSUM; TR_BASIC_IXCASE];
    ALL_TAC] THEN
  ABBREV_TAC `d1 = FST (rh_graded_split (d:(idx->num)#(idx->num)))` THEN
  ABBREV_TAC `d2 = SND (rh_graded_split (d:(idx->num)#(idx->num)))` THEN
  ASM_SIMP_TAC[rh_bose_entry; RH_BOSE_POWERS_PROD; rh_bose_weight_prod; RESTRICTION;
    TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IXPAIR] THEN
  SUBGOAL_THEN
   `(!z. z IN ring_carrier (rh_signal_ring (r:A ring) (rh_bose_l (TT:(A)rh_bose))
                                           (rh_bose_x TT))
         ==> rh_signal_comap (ixprod (rh_bose_l TT) (rh_bose_l (UU:(A)rh_bose))) ixfst
               (rh_signal_rename r (rh_bose_l TT) ixinl z) IN
             ring_carrier (rh_signal_ring r (ixprod (rh_bose_l TT) (rh_bose_l UU))
                             (ixsum (rh_bose_x TT) (rh_bose_x UU)))) /\
    (!z. z IN ring_carrier (rh_signal_ring (r:A ring) (rh_bose_l (UU:(A)rh_bose))
                                           (rh_bose_x UU))
         ==> rh_signal_comap (ixprod (rh_bose_l (TT:(A)rh_bose)) (rh_bose_l UU)) ixsnd
               (rh_signal_rename r (rh_bose_l UU) ixinr z) IN
             ring_carrier (rh_signal_ring r (ixprod (rh_bose_l TT) (rh_bose_l UU))
                             (ixsum (rh_bose_x TT) (rh_bose_x UU))))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_BOSE_COMAP_RENAME_LEMMA THENL
     [EXISTS_TAC `rh_bose_x (TT:(A)rh_bose)`; EXISTS_TAC `rh_bose_x (UU:(A)rh_bose)`] THEN
    ASM_SIMP_TAC[TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_bose_powers (r:A ring) TT (SND (d1:(idx->num)#(idx->num))) IN
      ring_carrier (rh_signal_ring r (rh_bose_l TT) (rh_bose_x TT)) /\
    rh_bose_powers r UU (SND (d2:(idx->num)#(idx->num))) IN
      ring_carrier (rh_signal_ring r (rh_bose_l UU) (rh_bose_x UU))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM rh_bose_signals; RH_BOSE_POWERS_IN]; ALL_TAC] THEN
  ASM_SIMP_TAC[RH_BOSE_PRODUCTS_SERIES_MUL; TR_BASIC_IXPAIR_IN_IXPROD;
    RH_BOSE_PRODUCTS_SERIES_COMAP; TR_BASIC_IXPAIR; RH_BOSE_SERIES_RENAME;
    RH_BOSE_PRODUCTS_POLY_MUL_AC4; RH_MV_RENAME_POWERSERIES; RH_BOSE_GATES_WEIGHT_POWSER;
    RH_BOSE_PRODUCTS_SERIES_POWERSERIES; GSYM RH_BOSE_PRODUCTS_RENAME_MUL] THEN
  MATCH_MP_TAC RH_BOSE_PRODUCTS_BLOCK_MUL THEN
  ASM_SIMP_TAC[RING_POWERSERIES_MUL; RH_BOSE_GATES_WEIGHT_POWSER;
               RH_BOSE_PRODUCTS_SERIES_POWERSERIES] THEN
  MAP_EVERY EXPAND_TAC ["d1"; "d2"] THEN
  REWRITE_TAC[rh_graded_split] THEN
  UNDISCH_TAC `d IN rh_graded_degs (ixsum (rh_bose_x (TT:(A)rh_bose))
                                          (rh_bose_x (UU:(A)rh_bose)))
                                   (ixsum (rh_bose_i TT) (rh_bose_i UU))` THEN
  REWRITE_TAC[rh_graded_degs; IN_ELIM_THM] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `rh_bose_x (TT:(A)rh_bose)`;
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `rh_bose_x (UU:(A)rh_bose)`] THEN
  ASM_REWRITE_TAC[SUBSET; monomial_vars; IN_ELIM_THM] THEN
  ASM_MESON_TAC[TR_BASIC_IXINL_IN_IXSUM]);;

let RH_BOSE_PRODUCTS_FORALL_IXSUM = prove
 (`!X Y (P:idx->bool).
        (!x. x IN ixsum X Y ==> P x) <=>
        (!x. x IN X ==> P (ixinl x)) /\ (!y. y IN Y ==> P (ixinr y))`,
  REWRITE_TAC[TR_BASIC_IN_IXSUM] THEN MESON_TAC[]);;

let RH_BOSE_PRODUCTS_SUM_IXSUM = prove
 (`!(f:idx->real) X Y.
        FINITE X /\ FINITE Y
        ==> sum (ixsum X Y) f = sum X (\x. f (ixinl x)) + sum Y (\y. f (ixinr y))`,
  ASM_SMT_TAC[RH_BOSE_IXSUM_UNION_LEMMA; SUM_UNION; FINITE_IMAGE; SUM_IMAGE; TR_BASIC_IXSUM_INJ;
    o_DEF]);;

let RH_BOSE_PRODUCTS_CENTER_I = prove
 (`!V:(real^2)view.
        rh_view_center V = rh_view_comap (rh_view_carrier V) (rh_view_center V) I`,
  ASM_SMT_TAC[RH_VIEW_EXT; RH_VIEW_REL_COMAP; I_THM; RH_VIEW_REL_IN; RH_VIEW_REL_CENTER]);;

let RH_BOSE_PRODUCTS_SCORE_PROD = prove
 (`!(r:A ring) TT UU t d.
        rh_bose r TT /\ rh_bose r UU /\
        FINITE (rh_bose_x TT) /\ FINITE (rh_bose_x UU)
        ==> rh_bose_score (rh_bose_prod r TT UU) t d =
            rh_bose_score TT t (FST (rh_graded_split d)) +
            rh_bose_score UU t (SND (rh_graded_split d))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (rh_bose_i (TT:(A)rh_bose)) /\ FINITE (rh_bose_i (UU:(A)rh_bose))`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[rh_bose]; ALL_TAC] THEN
  ASM_SIMP_TAC[RH_BOSE_SCORE_FINITE; RH_BOSE_PRODUCTS_PROD_PROJ;
               TR_BASIC_FINITE_IXSUM; RH_BOSE_PRODUCTS_SUM_IXSUM] THEN
  SUBGOAL_THEN
   `(!(h:idx->num). sum (rh_bose_i (TT:(A)rh_bose))
        (\x. &(h (ixinl x)) *
             rh_pair_b (RESTRICTION (ixsum (rh_bose_i TT) (rh_bose_i (UU:(A)rh_bose)))
                         (ixcase (rh_bose_loc TT) (rh_bose_loc UU)) (ixinl x))) =
       sum (rh_bose_i TT) (\x. &(h (ixinl x)) * rh_pair_b (rh_bose_loc TT x))) /\
    (!(h:idx->num). sum (rh_bose_i (UU:(A)rh_bose))
        (\x. &(h (ixinr x)) *
             rh_pair_b (RESTRICTION (ixsum (rh_bose_i (TT:(A)rh_bose)) (rh_bose_i UU))
                         (ixcase (rh_bose_loc TT) (rh_bose_loc UU)) (ixinr x))) =
       sum (rh_bose_i UU) (\x. &(h (ixinr x)) * rh_pair_b (rh_bose_loc UU x))) /\
    (!(h:idx->num). sum (rh_bose_x (TT:(A)rh_bose))
        (\x. &(h (ixinl x)) *
             rh_pair_b (RESTRICTION (ixsum (rh_bose_x TT) (rh_bose_x (UU:(A)rh_bose)))
                         (ixcase (rh_bose_row TT) (rh_bose_row UU)) (ixinl x))) =
       sum (rh_bose_x TT) (\x. &(h (ixinl x)) * rh_pair_b (rh_bose_row TT x))) /\
    (!(h:idx->num). sum (rh_bose_x (UU:(A)rh_bose))
        (\x. &(h (ixinr x)) *
             rh_pair_b (RESTRICTION (ixsum (rh_bose_x (TT:(A)rh_bose)) (rh_bose_x UU))
                         (ixcase (rh_bose_row TT) (rh_bose_row UU)) (ixinr x))) =
       sum (rh_bose_x UU) (\x. &(h (ixinr x)) * rh_pair_b (rh_bose_row UU x)))`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[SUM_EQ; RESTRICTION; TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXCASE];
    ALL_TAC] THEN
  REWRITE_TAC[rh_graded_split] THEN ASM_SMT_TAC[]);;

let RH_BOSE_PRODUCTS_GRADED_PROD = prove
 (`!(k:B ring) a b.
        rh_graded_label (rh_graded_prod k a b) =
          rh_view_prod (rh_graded_label a) (rh_graded_label b) /\
        rh_graded_x (rh_graded_prod k a b) = ixsum (rh_graded_x a) (rh_graded_x b) /\
        rh_graded_row (rh_graded_prod k a b) =
          ixcase (rh_graded_row a) (rh_graded_row b) /\
        rh_graded_i (rh_graded_prod k a b) = ixsum (rh_graded_i a) (rh_graded_i b) /\
        rh_graded_tap (rh_graded_prod k a b) =
          ixcase (rh_graded_tap a) (rh_graded_tap b) /\
        rh_graded_score (rh_graded_prod k a b) =
          (\d. rh_graded_score a (FST (rh_graded_split d)) +
               rh_graded_score b (SND (rh_graded_split d))) /\
        rh_graded_coeff (rh_graded_prod k a b) =
          (\l d. ring_mul k
                   (rh_graded_coeff a (ixfst l) (FST (rh_graded_split d)))
                   (rh_graded_coeff b (ixsnd l) (SND (rh_graded_split d))))`,
  REWRITE_TAC[rh_graded_prod; rh_graded_label; rh_graded_x; rh_graded_row;
              rh_graded_i; rh_graded_tap; rh_graded_score; rh_graded_coeff]);;

let RH_BOSE_PRESS_PROD = prove
 (`!(r:A ring) (k:B ring) TT UU pr t w v.
        rh_pricing r k pr /\
        rh_bose r TT /\ rh_bose r UU /\
        FINITE (rh_bose_l TT) /\ FINITE (rh_bose_l UU) /\
        FINITE (rh_bose_x TT) /\ FINITE (rh_bose_x UU) /\
        w IN ring_carrier (rh_bose_weights k TT) /\
        v IN ring_carrier (rh_bose_weights k UU)
        ==> rh_bose_press k (rh_bose_prod r TT UU) pr t
              (rh_bose_weight_prod k (ixprod (rh_bose_l TT) (rh_bose_l UU))
                 ixfst ixsnd ixinl ixinr w v) =
            lib_ereal_add (rh_bose_press k TT pr t w)
                          (rh_bose_press k UU pr t v)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM RH_BOSE_TABLE_PRESSURE; TR_BASIC_FINITE_IXPROD;
               RH_BOSE_PRODUCTS_PROD_PROJ; TR_BASIC_FINITE_IXSUM; RH_BOSE_PROD] THEN
  MP_TAC(SPEC_ALL RH_BOSE_MONO_LAWS) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `rh_graded_pressure (k:B ring)
      (rh_graded_prod k (rh_bose_table (r:A ring) k TT pr t w)
                        (rh_bose_table r k UU pr t v))
      (rh_pricing_price pr)` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[RH_BOSE_MONO_PROD_FIELD; RH_BOSE_MONO_TABLE_GRADED]] THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RH_BOSE_MONO_REINDEX_FIELD) THEN
  MAP_EVERY EXISTS_TAC
   [`I:idx->idx`; `I:(idx->num)#(idx->num)->(idx->num)#(idx->num)`] THEN
  MP_TAC(ISPECL [`k:B ring`; `rh_bose_table (r:A ring) (k:B ring) TT pr t w`;
                 `rh_bose_table (r:A ring) (k:B ring) UU pr t v`] RH_GRADED_PROD) THEN
  STRIP_TAC THEN ASM_SIMP_TAC[RH_BOSE_MONO_TABLE_GRADED; TR_BASIC_FINITE_IXPROD;
    RH_BOSE_PRODUCTS_PROD_PROJ; TR_BASIC_FINITE_IXSUM; RH_BOSE_MONO_TABLE;
    RH_BOSE_PRODUCTS_GRADED_PROD; rh_graded_degrees; rh_bose_degrees; I_THM;
    RH_BOSE_PRODUCTS_BIJ_I; RH_BOSE_PROD] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_PRODUCTS_CENTER_I; RH_VIEW_REL_PROD; rh_bose_l];
    ASM_SIMP_TAC[rh_graded_deg_rel; RH_BOSE_MONO_TABLE; RH_BOSE_PRODUCTS_GRADED_PROD;
      RH_BOSE_PRODUCTS_PROD_PROJ; IMP_CONJ; RH_BOSE_PRODUCTS_FORALL_IXSUM; RESTRICTION;
      TR_BASIC_IXCASE];
    ASM_SMT_TAC[RH_BOSE_PRODUCTS_ENTRY_PROD];
    ASM_SMT_TAC[RH_BOSE_PRODUCTS_SCORE_PROD]]);;

(* ------------------------------------------------------------------------- *)
(* Extra rows.                                                               *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_PRODUCTS_PRODUCT_BOOLE = prove
 (`!(r:A ring) (s:K->bool) P.
        FINITE s
        ==> ring_product r s (\i. if P i then ring_1 r else ring_0 r) =
            if (!i. i IN s ==> P i) then ring_1 r else ring_0 r`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  SPEC_TAC(`s:K->bool`,`s:K->bool`) THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[RING_PRODUCT_CLAUSES; NOT_IN_EMPTY; FORALL_IN_INSERT] THEN
  ASM_SMT_TAC[RING_MUL_LID; RING_MUL_LZERO; RING_0;
    RING_1]);;

let RH_BOSE_PRODUCTS_ADD_ROWS_PROJ = prove
 (`!(r:A ring) TT Ys rw.
        rh_bose_label (rh_bose_add_rows r TT Ys rw) = rh_bose_label TT /\
        rh_bose_l (rh_bose_add_rows r TT Ys rw) = rh_bose_l TT /\
        rh_bose_x (rh_bose_add_rows r TT Ys rw) = ixsum (rh_bose_x TT) Ys /\
        rh_bose_row (rh_bose_add_rows r TT Ys rw) =
          RESTRICTION (ixsum (rh_bose_x TT) Ys) (ixcase (rh_bose_row TT) rw) /\
        rh_bose_i (rh_bose_add_rows r TT Ys rw) = rh_bose_i TT /\
        rh_bose_loc (rh_bose_add_rows r TT Ys rw) = rh_bose_loc TT`,
  REWRITE_TAC[rh_bose_add_rows; rh_bose_label; rh_bose_l; rh_bose_x; rh_bose_row;
              rh_bose_i; rh_bose_loc]);;

let RH_BOSE_PRODUCTS_ENTRY_ADD_ROWS = prove
 (`!(r:A ring) (k:B ring) TT pr Ys rw w l e.
   rh_pricing r k pr /\ rh_bose r TT /\ FINITE (rh_bose_x TT) /\
   w IN ring_carrier (rh_bose_weights k TT) /\ l IN rh_bose_l TT /\
   e IN rh_graded_degs (ixsum (rh_bose_x TT) Ys) (rh_bose_i TT)
   ==> rh_bose_entry r k (rh_bose_add_rows r TT Ys rw) pr
         (rh_bose_weight_rename k (rh_bose_l TT) ixinl w) l e =
       ring_mul k (rh_bose_entry r k TT pr w l (FST (rh_graded_split_rows e)))
         (rh_pricing_map pr
            (if (!y. y IN Ys ==> FST e (ixinr y) = 0) then ring_1 r
             else ring_0 r))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_pricing]) THEN
  ASM_SIMP_TAC[rh_bose_entry; rh_graded_split_rows; RH_BOSE_WEIGHT_RENAME_APPLY;
    RH_BOSE_POWERS_ADD_ROWS] THEN
  SUBGOAL_THEN `rh_bose_powers (r:A ring) TT (SND (e:(idx->num)#(idx->num))) IN
                ring_carrier (rh_signal_ring r (rh_bose_l TT) (rh_bose_x TT))`
  ASSUME_TAC THENL [REWRITE_TAC[GSYM rh_bose_signals; RH_BOSE_POWERS_IN]; ALL_TAC] THEN
  ASM_SIMP_TAC[RH_BOSE_SERIES_RENAME; GSYM RH_BOSE_PRODUCTS_RENAME_MUL; RH_BOSE_GATES_WEIGHT_POWSER;
    RH_BOSE_PRODUCTS_SERIES_POWERSERIES] THEN
  SUBGOAL_THEN
   `FST (e:(idx->num)#(idx->num)) =
    rh_graded_sum_elim (:idx) (:idx) (\x. FST e (ixinl x)) (\y. FST e (ixinr y))`
  (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
   [UNDISCH_TAC `e IN rh_graded_degs (ixsum (rh_bose_x (TT:(A)rh_bose)) Ys)
                                     (rh_bose_i TT)` THEN
    REWRITE_TAC[rh_graded_degs; IN_ELIM_THM; FUN_EQ_THM; rh_graded_sum_elim] THEN
    ASM_SMT_TAC[TR_BASIC_IN_IXSUM; TR_BASIC_IXCASE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_BOSE_PRODUCTS_RENAME_INL_COEFF; RING_POWERSERIES_MUL;
               RH_BOSE_GATES_WEIGHT_POWSER; RH_BOSE_PRODUCTS_SERIES_POWERSERIES] THEN
  SUBGOAL_THEN
   `(\y. FST (e:(idx->num)#(idx->num)) (ixinr y)) = monomial_1 <=>
    (!y. y IN Ys ==> FST e (ixinr y) = 0)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `e IN rh_graded_degs (ixsum (rh_bose_x (TT:(A)rh_bose)) Ys)
                                     (rh_bose_i TT)` THEN
    REWRITE_TAC[rh_graded_degs; IN_ELIM_THM; FUN_EQ_THM; monomial_1] THEN
    MESON_TAC[TR_BASIC_IXINL_IN_IXSUM];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_0; RING_MUL_RID; RING_MUL_RZERO;
    RH_BOSE_PRODUCTS_POLY_MUL_IN]);;

let RH_BOSE_PRESS_ADD_ROWS = prove
 (`!(r:A ring) (k:B ring) TT pr t Ys rw w.
        rh_pricing r k pr /\ &0 < t /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        FINITE Ys /\ w IN ring_carrier (rh_bose_weights k TT)
        ==> rh_bose_press k (rh_bose_add_rows r TT Ys rw) pr t
              (rh_bose_weight_rename k (rh_bose_l TT) ixinl w) =
            rh_bose_press k TT pr t w`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `rh_bose (r:A ring) (rh_bose_add_rows r TT Ys rw)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_BOSE_ADD_ROWS]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (rh_bose_i (TT:(A)rh_bose))` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_bose]; ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_bose_weight_rename (k:B ring) (rh_bose_l (TT:(A)rh_bose)) ixinl w IN
    ring_carrier (rh_bose_weights k (rh_bose_add_rows (r:A ring) TT Ys rw))`
  ASSUME_TAC THENL
   [REWRITE_TAC[rh_bose_weights; RH_BOSE_PRODUCTS_ADD_ROWS_PROJ] THEN
    ASM_MESON_TAC[rh_bose_weights; RH_BOSE_WEIGHT_RENAME; TR_BASIC_IXINL_IN_IXSUM;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM LIB_EREAL_LE_ANTISYM] THEN CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[RH_BOSE_PRESS_MONO; RH_BOSE_EMBEDS_ADD_ROWS; RH_BOSE_PRODUCTS_ADD_ROWS_PROJ;
      TR_BASIC_FINITE_IXSUM]] THEN
  MATCH_MP_TAC RH_BOSE_PRESS_LE_PULL THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`; `\e:(idx->num)#(idx->num). FST (rh_graded_split_rows e)`;
    `\(l:idx) (e:(idx->num)#(idx->num)).
       if (!y. y IN Ys ==> FST e (ixinr y) = 0) then ring_1 (r:A ring)
       else ring_0 r`] THEN
  ASM_SIMP_TAC[RH_BOSE_PRODUCTS_ADD_ROWS_PROJ; TR_BASIC_FINITE_IXSUM;
               RH_VIEW_LE_REFL] THEN
  SUBGOAL_THEN
   `!d. d IN rh_bose_degrees (rh_bose_add_rows (r:A ring) TT Ys rw)
        ==> FST (rh_graded_split_rows d) IN rh_bose_degrees (TT:(A)rh_bose)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[rh_bose_degrees; RH_BOSE_PRODUCTS_ADD_ROWS_PROJ; RH_GRADED_SPLIT_ROWS];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC(BETA_RULE(ISPECL
      [`TT:(A)rh_bose`; `rh_bose_add_rows (r:A ring) TT Ys rw`;
       `\e:(idx->num)#(idx->num). FST (rh_graded_split_rows e)`]
      RH_BOSE_MONO_SEAT_LE)) THEN
    ASM_SIMP_TAC[RH_BOSE_PRODUCTS_ADD_ROWS_PROJ; TR_BASIC_FINITE_IXSUM] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`TT:(A)rh_bose`; `s:real^2`;
                   `FST (rh_graded_split_rows (d:(idx->num)#(idx->num)))`;
                   `FST (rh_graded_split_rows (e:(idx->num)#(idx->num)))`]
           RH_BOSE_SEAT_REL) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    UNDISCH_TAC `rh_view_rel (rh_bose_seat (rh_bose_add_rows (r:A ring) TT Ys rw)) s
                   (rh_bose_deg_code (rh_bose_add_rows r TT Ys rw) d)
                   (rh_bose_deg_code (rh_bose_add_rows r TT Ys rw) e)` THEN
    ASM_SIMP_TAC[RH_BOSE_SEAT_REL; RH_BOSE_PRODUCTS_ADD_ROWS_PROJ; TR_BASIC_FINITE_IXSUM;
      rh_graded_split_rows; RESTRICTION; TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXCASE];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_VIEW_PURE_CONGR THEN
    EXISTS_TAC
     `\z. ring_product (r:A ring) Ys
            (\y. if FST (rh_bose_deg_decode (rh_bose_add_rows r TT Ys rw) (ixsnd z))
                        (ixinr y) = 0
                 then ring_1 r else ring_0 r)` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[RH_BOSE_PRODUCTS_PRODUCT_BOOLE]] THEN
    MATCH_MP_TAC RH_VIEW_PURE_PROD THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
    MATCH_MP_TAC RH_VIEW_HAS_PURE THEN
    EXISTS_TAC `rh_pair_site ((rw:idx->real^(2,1)finite_sum) y)` THEN
    REWRITE_TAC[TR_TENSOR_LAYOUT_COND_01; rh_view_has; RH_VIEW_REL_PROD] THEN
    MAP_EVERY X_GEN_TAC [`z:idx`; `z':idx`] THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_VIEW_REL_IN o
      check (can (find_term ((=) `rh_bose_seat:(A)rh_bose->(real^2)view`))
                       o concl)) THEN
    MP_TAC(ISPECL [`rh_bose_add_rows (r:A ring) TT Ys rw`; `ixsnd z`]
           RH_BOSE_MONO_SEAT_CODE) THEN
    MP_TAC(ISPECL [`rh_bose_add_rows (r:A ring) TT Ys rw`; `ixsnd z'`]
           RH_BOSE_MONO_SEAT_CODE) THEN
    ASM_SIMP_TAC[RH_BOSE_PRODUCTS_ADD_ROWS_PROJ; TR_BASIC_FINITE_IXSUM] THEN
    ABBREV_TAC `d' = rh_bose_deg_decode (rh_bose_add_rows (r:A ring) TT Ys rw) (ixsnd z')` THEN
    ABBREV_TAC `d = rh_bose_deg_decode (rh_bose_add_rows (r:A ring) TT Ys rw) (ixsnd z)` THEN
    REPEAT STRIP_TAC THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    UNDISCH_TAC `rh_view_rel (rh_bose_seat (rh_bose_add_rows (r:A ring) TT Ys rw))
                   (rh_pair_site ((rw:idx->real^(2,1)finite_sum) y)) (ixsnd z) (ixsnd z')` THEN
    ASM_SIMP_TAC[RH_BOSE_SEAT_REL; RH_BOSE_PRODUCTS_ADD_ROWS_PROJ; TR_BASIC_FINITE_IXSUM;
      TR_BASIC_IXINL_IN_IXSUM; RESTRICTION; TR_BASIC_IXCASE];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_pricing]) THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_PRODUCTS_ENTRY_ADD_ROWS; rh_bose_degrees; RH_BOSE_PRODUCTS_ADD_ROWS_PROJ];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `!y. y IN Ys ==> FST (e:(idx->num)#(idx->num)) (ixinr y) = 0` THEN
  ASM_REWRITE_TAC[] THENL
   [STRIP_TAC THEN MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    ASM_SIMP_TAC[RH_BOSE_SCORE_FINITE; RH_BOSE_PRODUCTS_ADD_ROWS_PROJ;
                 TR_BASIC_FINITE_IXSUM; RH_BOSE_PRODUCTS_SUM_IXSUM] THEN
    ASM_SMT_TAC[rh_graded_split_rows; SND; SUM_EQ_0; SUM_EQ; RESTRICTION;
      TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXCASE];
    ASM_SIMP_TAC[RING_HOMOMORPHISM_0; RING_MUL_RZERO; rh_bose_entry;
                 RH_BOSE_PRODUCTS_POLY_MUL_IN]]);;
