(* ========================================================================= *)
(* Reveal from a region. The price of copies is the width of the hull times  *)
(* the log of the alphabet size (RH_PRICE_CENTER_COPIES_WIDTH); revealing a  *)
(* signal held on a cell U to the sites of s costs at most the width         *)
(* increment of U sup hull s times the log of the alphabet size              *)
(* (RH_PRICE_COST_REVEAL_WIDTH: RH_PRICE_COST_REVEAL of                      *)
(* RH/rh_marginal_local_cost.ml in plane form, with holdings); its centered  *)
(* form (RH_PRICE_CENTER_REVEAL_WIDTH), and the bound for several signals    *)
(* revealed together (RH_PRICE_CENTER_REVEAL_MANY).                          *)
(*                                                                           *)
(* Encoding (conventions of RH/rh_label_centered_price.ml,                   *)
(* RH/rh_label_cell.ml, RH/rh_price_geometry_width.ml and                    *)
(* RH/rh_marginal_local_cost.ml).                                            *)
(* - A plane price for v is rh_plane_price k v P; the reveal theorems have   *)
(*   a plane price for the trivial absolute value,                           *)
(*   rh_plane_price k (rh_triv_av k) P.                                      *)
(* - Cells are sets U:real^2->bool with rh_cell U; U sup hull s, the hull of *)
(*   s and the width of K are rh_cell_sup U (rh_cell_hull s), rh_cell_hull s *)
(*   and rh_cell_width K; that x is held on U in the view V is               *)
(*   rh_view_holds_on V U x.                                                 *)
(* - In RH_PRICE_CENTER_COPIES_WIDTH the labels are a finite set E of idx.   *)
(*   Signals are x:idx->B with values in a finite set Xs:B->bool, the        *)
(*   alphabet, on the carrier (its size is CARD Xs); families of signals are *)
(*   Xs:B->C->bool and x:B->idx->C over a finite index set J of any type B.  *)
(*   A nonempty alphabet is ~(Xs = {}) (RH_PRICE_COST_REVEAL_WIDTH); the     *)
(*   centered forms have a nonempty carrier.                                 *)
(* - The log of the alphabet size is lib_rlog (&(CARD Xs))                   *)
(*   (Tensor/lib_real_log.ml).                                               *)
(* - The copies of x at the sites of s and the join over J are               *)
(*   rh_view_copies and rh_view_join with carrier rh_view_carrier V.         *)
(* RH/rh_label_convexity.ml and RH/rh_marginal_local_cost.ml are loaded      *)
(* for the proofs.                                                           *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_label_convexity.ml";;
needs "RH/rh_label_cell.ml";;
needs "RH/rh_price_geometry_width.ml";;
needs "RH/rh_marginal_local_cost.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_PRICE_CENTER_COPIES_WIDTH = prove
 (`!(k:A ring) v (P:plane_price) E
    (s:real^2->bool).
        rh_plane_price k v P /\ FINITE E /\ FINITE s
        ==> rh_price_center k P (rh_view_copies E s (\x. x)) =
            rh_cell_width (rh_cell_hull s) * lib_rlog (&(CARD E))`,
  ASM_SIMP_TAC[RH_CELL_WIDTH_HULL; RH_PRICE_CENTER_COPIES; rh_plane_price]);;

let RH_LABEL_REVEAL_HULL_UNION = prove
 (`!s t:real^2->bool.
        rh_cell_hull (s UNION t) = rh_cell_sup (rh_cell_hull s) (rh_cell_hull t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_cell_hull; rh_cell_sup; GSYM HULL_UNION] THEN
  AP_TERM_TAC THEN SET_TAC[]);;

let RH_PRICE_COST_REVEAL_WIDTH = prove
 (`!(k:A ring) (P:plane_price) (V:(real^2)view)
    (TT:idx->A) (x:idx->B) (Xs:B->bool) (U:real^2->bool) (s:real^2->bool).
        rh_plane_price k (rh_triv_av k) P /\ FINITE (rh_view_carrier V) /\
        (!y. y IN rh_view_carrier V ==> TT y IN ring_carrier k) /\
        FINITE Xs /\ ~(Xs = {}) /\
        (!y. y IN rh_view_carrier V ==> x y IN Xs) /\
        rh_cell U /\ FINITE s /\ rh_view_holds_on V U x
        ==> rh_bot_le
              (rh_price_cost k P
                 (rh_view_sup V (rh_view_copies (rh_view_carrier V) s x)) TT)
              (rh_bot_add (rh_price_cost k P V TT)
                 (SOME((rh_cell_width (rh_cell_sup U (rh_cell_hull s)) -
                        rh_cell_width U) * lib_rlog (&(CARD Xs)))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `rh_price (k:A ring) tr_tensor_flat_width (rh_triv_av k)
                  (P:plane_price) /\
                rh_flex_price k (rh_triv_av k) P` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_plane_price; RH_PRICE_FLEX_PRICE]; ALL_TAC] THEN
  ABBREV_TAC `s0 = vec 0 INSERT rh_cell_vertices (U:real^2->bool)` THEN
  SUBGOAL_THEN `FINITE (s0:real^2->bool) /\ ~(s0 = {}) /\ s0 SUBSET U`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_INSERT; RH_CELL_FINITE_VERTICES; RH_CELL_ZERO_MEM;
     RH_CELL_VERTICES_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_cell_width (rh_cell_sup U (rh_cell_hull s)) =
    tr_tensor_flat_width ((s0:real^2->bool) UNION s) /\
    rh_cell_width U = tr_tensor_flat_width s0`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_SMT_TAC[RH_CELL_WIDTH_HULL; FINITE_UNION; RH_CELL_FINITE_VERTICES;
     RH_LABEL_REVEAL_HULL_UNION; RH_CELL_HULL_VERTICES; INSERT_UNION_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `tr_tensor_flat_width`; `P:plane_price`;
                 `rh_view_sup (V:(real^2)view)
                    (rh_view_copies (rh_view_carrier V) s0 (x:idx->B))`;
                 `TT:idx->A`; `Xs:B->bool`; `x:idx->B`; `s0:real^2->bool`;
                 `s:real^2->bool`] RH_PRICE_COST_REVEAL) THEN
  ASM_SIMP_TAC[RH_PRICE_COST_SUP_COPIES; RH_VIEW_REL_SUP; RH_VIEW_REL_COPIES;
    INTER_IDEMPOT; RH_VIEW_HOLDS_ON_SUBSET] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[RH_VIEW_HAS_MONO; RH_VIEW_HAS_COPIES; RH_VIEW_LE_SUP];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LIB_RLOG_POS; REAL_OF_NUM_LT; LT_NZ; CARD_EQ_0] THEN
  DISCH_TAC THEN TRANS_TAC RH_BOT_LE_TRANS `rh_price_cost (k:A ring) P (rh_view_sup
    (rh_view_sup (V:(real^2)view) (rh_view_copies (rh_view_carrier V) s0
    (x:idx->B))) (rh_view_copies (rh_view_carrier V) s x)) TT` THEN
  ASM_SIMP_TAC[RH_PRICE_COST_MONO; RH_VIEW_REL_SUP; RH_VIEW_REL_COPIES;
    INTER_IDEMPOT; RH_VIEW_LE_DEF]);;

let RH_PRICE_CENTER_REVEAL_WIDTH = prove
 (`!(k:A ring) (P:plane_price) (V:(real^2)view)
    (x:idx->B) (Xs:B->bool) (U:real^2->bool) (s:real^2->bool).
        rh_plane_price k (rh_triv_av k) P /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        FINITE Xs /\ (!y. y IN rh_view_carrier V ==> x y IN Xs) /\
        rh_cell U /\ FINITE s /\ rh_view_holds_on (rh_view_center V) U x
        ==> rh_price_center k P
              (rh_view_sup V (rh_view_copies (rh_view_carrier V) s x)) <=
            rh_price_center k P V +
            (rh_cell_width (rh_cell_sup U (rh_cell_hull s)) - rh_cell_width U) *
            lib_rlog (&(CARD Xs))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_view_carrier (rh_view_sup (V:(real^2)view)
      (rh_view_copies (rh_view_carrier V) s (x:idx->B))) = rh_view_carrier V`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_VIEW_REL_SUP; RH_VIEW_REL_COPIES; INTER_IDEMPOT]; ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2 RH_BOT_LE))] THEN
  ASM_SMT_TAC[RH_BOT_ADD; RH_PRICE_COE_CENTER; RH_VIEW_CENTER_SUP_LEFT;
    RH_PRICE_COST_REVEAL_WIDTH; RH_VIEW_REL_CENTER; RING_1; rh_plane_price;
      RH_PRICE_FLEX_PRICE]);;

let RH_PRICE_CENTER_REVEAL_MANY = prove
 (`!(k:A ring) (P:plane_price) (V:(real^2)view)
    (J:B->bool) (x:B->idx->C) (Xs:B->C->bool) (U:B->real^2->bool)
    (s:B->real^2->bool).
        rh_plane_price k (rh_triv_av k) P /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        FINITE J /\
        (!i. i IN J ==> FINITE (Xs i)) /\
        (!i y. i IN J /\ y IN rh_view_carrier V ==> x i y IN Xs i) /\
        (!i. i IN J ==> rh_cell (U i)) /\
        (!i. i IN J ==> FINITE (s i)) /\
        (!i. i IN J ==> rh_view_holds_on (rh_view_center V) (U i) (x i))
        ==> rh_price_center k P
              (rh_view_sup V
                 (rh_view_join (rh_view_carrier V) J
                    (\i. rh_view_copies (rh_view_carrier V) (s i) (x i)))) <=
            rh_price_center k P V +
            sum J (\i. (rh_cell_width (rh_cell_sup (U i) (rh_cell_hull (s i))) -
                        rh_cell_width (U i)) * lib_rlog (&(CARD (Xs i))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  SPEC_TAC(`J:B->bool`,`J:B->bool`) THEN
  MATCH_MP_TAC(INST_TYPE [`:B`,`:A`] FINITE_INDUCT_STRONG) THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RH_VIEW_JOIN_EQ_SUP; SUM_CLAUSES; RH_LABEL_CONVEXITY_SUP_ABSORB;
     RH_VIEW_BOT_LE];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:B`; `J:B->bool`] THEN STRIP_TAC THEN
  REWRITE_TAC[FORALL_IN_INSERT; IN_INSERT] THEN REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[CONJUNCT2 RH_VIEW_JOIN_EQ_SUP; SUM_CLAUSES] THEN
  ABBREV_TAC
   `Z = rh_view_join (rh_view_carrier (V:(real^2)view)) (J:B->bool)
          (\i. rh_view_copies (rh_view_carrier V) ((s:B->real^2->bool) i)
                              ((x:B->idx->C) i))` THEN
  SUBGOAL_THEN
   `rh_view_carrier (rh_view_sup (V:(real^2)view) Z) = rh_view_carrier V`
  ASSUME_TAC THENL
   [EXPAND_TAC "Z" THEN
    ASM_SIMP_TAC[RH_VIEW_REL_SUP; RH_VIEW_REL_JOIN; RH_VIEW_REL_COPIES] THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_view_sup (V:(real^2)view)
      (rh_view_sup (rh_view_copies (rh_view_carrier V) ((s:B->real^2->bool) i)
                                   ((x:B->idx->C) i)) Z) =
    rh_view_sup (rh_view_sup V Z)
      (rh_view_copies (rh_view_carrier (rh_view_sup V Z)) (s i) (x i))`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MESON_TAC[RH_LABEL_CONVEXITY_SUP_ASSOC; RH_LABEL_CONVEXITY_SUP_COMM];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `rh_price_center (k:A ring)
    (P:plane_price) (rh_view_sup (V:(real^2)view) Z) +
    (rh_cell_width (rh_cell_sup ((U:B->real^2->bool) i) (rh_cell_hull
    ((s:B->real^2->bool) i))) - rh_cell_width (U i)) * lib_rlog (&(CARD
    ((Xs:B->C->bool) i)))` THEN
  ASM_SMT_TAC[RH_PRICE_CENTER_REVEAL_WIDTH; RH_VIEW_HOLDS_ON_MONO;
    RH_VIEW_CENTER_MONO; RH_VIEW_LE_SUP]);;
