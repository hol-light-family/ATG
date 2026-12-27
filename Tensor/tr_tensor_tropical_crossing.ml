(* ========================================================================= *)
(* A non-tree modular price and the conclusion of the block obstruction. On  *)
(* the square with sites 0, 1, 2, 3, if every modular price had a tree       *)
(* metric of wire distances, basket comparison would give a modular          *)
(* transaction from the crossing pair of wires (0-2, 1-3) to the basket of   *)
(* the two planar pairs (0-1, 2-3 and 1-2, 0-3)                              *)
(* (TR_TENSOR_TROPICAL_SQUARE_TX); its simulations, with real tables         *)
(* extracted from the Gaussian dyadic factors, resolve the crossing          *)
(* (TR_TENSOR_TROPICAL_SQUARE_CROSSING_RULE), against                        *)
(* RH_PRICE_HEIGHT_NO_CROSSING. So some modular price has a non-tree wire    *)
(* metric (TR_TENSOR_TROPICAL_SQUARE_NON_TREE), and the metric results give  *)
(* the plane hypothesis of the block obstruction                             *)
(* (TR_TENSOR_TROPICAL_ASSEMBLY_STEP_BLOCK). These last two theorems are     *)
(* proved in Tensor/rh_price_tensor_height.ml, behind                        *)
(* RH_PRICE_HEIGHT_NO_CROSSING, which TR_TENSOR_TROPICAL_SQUARE_NON_TREE     *)
(* cites; this file ends with TR_TENSOR_TROPICAL_SQUARE_CROSSING_RULE.       *)
(*                                                                           *)
(*   tr_tensor_tropical_square_pair a b c d w   the pair of the wires a-b    *)
(*                                     and c-d, with the alphabet            *)
(*                                     ixnums (2 EXP w)                      *)
(*   tr_tensor_tropical_square_cross w, _horiz w, _vert w                    *)
(*                                     the pairs 0-2, 1-3 (crossing) and     *)
(*                                     0-1, 2-3 and 1-2, 0-3 (planar)        *)
(*   tr_tensor_tropical_square_boundary u v   the product of the planar      *)
(*                                     pairs 0-1, 2-3 with u and 1-2, 0-3    *)
(*                                     with v                                *)
(*   tr_tensor_tropical_square_sides   the letters of the basket of the two  *)
(*                                     planar pairs                          *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_tropical_block.ml,              *)
(* Tensor/tr_tensor_tropical_laws.ml and the tropical files below them).     *)
(* - Sites: the square is the site set {0,1,2,3} of the site type num; the   *)
(*   trajectories over it are those supported in it                          *)
(*   (tr_tensor_tropical_traj_on m with that site set), and the prices and   *)
(*   the non-tree metrics are tr_tensor_tropical_is_price and                *)
(*   tr_tensor_wire_geometry_non_tree on that site set.                      *)
(* - Raws: a pair of wires is the raw tr_tensor_tropical_raw_prod of two     *)
(*   tr_tensor_tropical_raw_edge; the alphabet of the labels is              *)
(*   ixnums (2 EXP w); the object of a raw r is                              *)
(*   tr_tensor_tropical_raw_obj r. tr_tensor_tropical_square_pair is         *)
(*   polymorphic in the site type; tr_tensor_tropical_square_cross, _horiz,  *)
(*   _vert and _boundary are at the sites 0, 1, 2, 3.                        *)
(* - The basket of the two planar pairs (letters the objects of              *)
(*   tr_tensor_tropical_square_horiz 1 and tr_tensor_tropical_square_vert 1, *)
(*   weights 1) is the basket data                                           *)
(*   ((:bool), tr_tensor_tropical_square_sides, (\i. &1)) of                 *)
(*   Tensor/tr_tensor_tropical_trajectory.ml; its validity is                *)
(*   TR_TENSOR_TROPICAL_SQUARE_SIDES.                                        *)
(* - The laws used are theorems, not hypotheses. The metric results are the  *)
(*   two conjuncts of TR_TENSOR_WIRE_GEOMETRY_METRIC_RESULTS_ASSEMBLY_STEP   *)
(*   (Tensor/tr_tensor_wire_geometry_kirsz.ml): the first is cited by        *)
(*   TR_TENSOR_TROPICAL_IS_PRICE_EXTEND_PLANE                                *)
(*   (Tensor/tr_tensor_tropical_laws.ml), the second (the plane, at the site *)
(*   type num) by TR_TENSOR_TROPICAL_ASSEMBLY_STEP_BLOCK. The price geometry *)
(*   is TR_TENSOR_WIRE_GEOMETRY_PRICE_GEOMETRY_ASSEMBLY_STEP                 *)
(*   (Tensor/tr_tensor_wire_geometry_crossing.ml), cited by                  *)
(*   TR_TENSOR_TROPICAL_IS_PRICE_WIRE_LAWS                                   *)
(*   (Tensor/tr_tensor_tropical_laws.ml). That no crossing is resolved is    *)
(*   the formula ~tr_tensor_diagonal_crossing_rule, the statement of         *)
(*   RH_PRICE_HEIGHT_NO_CROSSING. The block obstruction                      *)
(*   (TR_TENSOR_TROPICAL_OBSTRUCTION of Tensor/tr_tensor_tropical_block.ml)  *)
(*   is used at the infinite site type num.                                  *)
(* - The real tables serve only the proof of                                 *)
(*   TR_TENSOR_TROPICAL_SQUARE_CROSSING_RULE: the lemmas                     *)
(*   TR_TENSOR_TROPICAL_CROSSING_... are internal, and so are the            *)
(*   definitions, each above its uses: tr_tensor_tropical_crossing_entry z r *)
(*   r' (an entry, a real), _diag i j a b and _same x (diagonal points, on   *)
(*   codes), _point x1 x2 x3 x4 (the cross point ((x1,x3),(x2,x4))), _table  *)
(*   Z s r r' (the tables: entries of the Gaussian integers Z s at diagonal  *)
(*   points, as integers), _terms u v k Z p (the eight terms of              *)
(*   TR_TENSOR_TROPICAL_CROSSING_REAL_TABLES, indexed by the bits of p < 8)  *)
(*   and _amount t x1 x2 x3 x4 (the amount of the term t at a point).        *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/tr_tensor_wire_geometry_defs.ml";;
needs "Tensor/tr_tensor_wire_geometry_log_price.ml";;
needs "Tensor/tr_tensor_diagonal_patch_crossing.ml";;
needs "Tensor/tr_tensor_robust_block_spec.ml";;
needs "Tensor/tr_tensor_tropical_block.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Pairs of wires on the square.                                             *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_tropical_square_pair = new_definition
 `tr_tensor_tropical_square_pair (a:S) (b:S) (c:S) (d:S) w =
    tr_tensor_tropical_raw_prod
      (tr_tensor_tropical_raw_edge a b (ixnums (2 EXP w)))
      (tr_tensor_tropical_raw_edge c d (ixnums (2 EXP w)))`;;

let tr_tensor_tropical_square_cross = new_definition
 `tr_tensor_tropical_square_cross w = tr_tensor_tropical_square_pair 0 2 1 3 w`;;

let tr_tensor_tropical_square_horiz = new_definition
 `tr_tensor_tropical_square_horiz w = tr_tensor_tropical_square_pair 0 1 2 3 w`;;

let tr_tensor_tropical_square_vert = new_definition
 `tr_tensor_tropical_square_vert w = tr_tensor_tropical_square_pair 1 2 0 3 w`;;

let TR_TENSOR_TROPICAL_CROSSING_LABEL_FACTS = prove
 (`!w. FINITE (ixnums (2 EXP w)) /\ ~(ixnums (2 EXP w) = {})`,
  ASM_SMT_TAC[TR_BASIC_FINITE_IXNUMS; TR_BASIC_IN_IXNUMS; EXP_EQ_0]);;

let TR_TENSOR_TROPICAL_SQUARE_PAIR_ALLOWED = prove
 (`!(a:S) b c d w.
        tr_tensor_tropical_raw (tr_tensor_tropical_square_pair a b c d w) /\
        tr_tensor_tropical_raw_obj (tr_tensor_tropical_square_pair a b c d w) IN
        tr_tensor_tropical_obj /\
        tr_tensor_tropical_obj_allowed
          (tr_tensor_tropical_raw_obj (tr_tensor_tropical_square_pair a b c d w))
          tr_tensor_tropical_mode_mod /\
        tr_tensor_layout_supp
          (FST (tr_tensor_tropical_raw_obj (tr_tensor_tropical_square_pair a b c d w)))
        SUBSET {a,b,c,d}`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `tr_tensor_tropical_raw (tr_tensor_tropical_square_pair (a:S) b c d w)` ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_tropical_square_pair; TR_TENSOR_TROPICAL_RAW_PROD_RAW;
                TR_TENSOR_TROPICAL_RAW_EDGE_RAW; TR_TENSOR_TROPICAL_CROSSING_LABEL_FACTS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_TENSOR_TROPICAL_RAW_OBJ_IN] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[tr_tensor_tropical_square_pair; TR_TENSOR_TROPICAL_RAW_PROD_OBJ;
     TR_TENSOR_TROPICAL_OBJ_ALLOWED_MUL; TR_TENSOR_TROPICAL_RAW_EDGE_ALLOWED];
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `tr_tensor_layout_supp (FST (tr_tensor_tropical_square_pair (a:S) b c d w))` THEN
    REWRITE_TAC[TR_TENSOR_TROPICAL_TRJ_SUPP_OBJ; tr_tensor_tropical_square_pair;
      tr_tensor_tropical_raw_prod; tr_tensor_tropical_raw_edge] THEN
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_SUPP_PROD; TR_TENSOR_TROPICAL_LAWS_SUPP_WIRE;
      TR_TENSOR_TROPICAL_CROSSING_LABEL_FACTS]]);;

let TR_TENSOR_TROPICAL_CROSSING_LABEL_POW = prove
 (`!(a:S) b w.
     tr_tensor_tropical_raw_obj (tr_tensor_tropical_raw_edge a b (ixpow (ixnums (2 EXP 1)) w)) =
     tr_tensor_tropical_raw_obj (tr_tensor_tropical_raw_edge a b (ixnums (2 EXP w)))`,
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_RAW_EDGE_EQUIV; TR_TENSOR_ENUM_LEMMA; TR_BASIC_FINITE_IXPOW;
    TR_BASIC_FINITE_IXNUMS; TR_BASIC_CARD_IXPOW; TR_BASIC_CARD_IXNUMS]);;

let TR_TENSOR_TROPICAL_SQUARE_PAIR_POW = prove
 (`!(a:S) b c d w.
        tr_tensor_tropical_obj_pow
          (tr_tensor_tropical_raw_obj (tr_tensor_tropical_square_pair a b c d 1)) w =
        tr_tensor_tropical_raw_obj (tr_tensor_tropical_square_pair a b c d w)`,
  ASM_SIMP_TAC[tr_tensor_tropical_square_pair; TR_TENSOR_TROPICAL_RAW_PROD_OBJ;
    TR_TENSOR_TROPICAL_TRJ_MUL_POW; TR_TENSOR_TROPICAL_RAW_OBJ_IN; TR_TENSOR_TROPICAL_RAW_EDGE_RAW;
    TR_TENSOR_TROPICAL_CROSSING_LABEL_FACTS; TR_TENSOR_TROPICAL_RAW_EDGE_POW;
    TR_TENSOR_TROPICAL_CROSSING_LABEL_POW]);;

let TR_TENSOR_TROPICAL_SQUARE_PAIR_PRICE = prove
 (`!(J:S->bool) v a b c d.
        FINITE J /\ a IN J /\ b IN J /\ c IN J /\ d IN J /\
        tr_tensor_tropical_is_price
          (tr_tensor_tropical_traj_on tr_tensor_tropical_mode_mod J,
           tr_tensor_tropical_traj_one,tr_tensor_tropical_traj_mul,
           tr_tensor_tropical_traj_sup)
          (tr_tensor_tropical_tx tr_tensor_tropical_mode_mod) v
        ==> v (tr_tensor_tropical_ray tr_tensor_tropical_mode_mod
                 (tr_tensor_tropical_raw_obj
                    (tr_tensor_tropical_square_pair a b c d 1))) =
            tr_tensor_tropical_dist_of tr_tensor_tropical_mode_mod v a b +
            tr_tensor_tropical_dist_of tr_tensor_tropical_mode_mod v c d`,
  ASM_SIMP_TAC[tr_tensor_tropical_square_pair; TR_TENSOR_TROPICAL_RAW_PROD_OBJ;
    tr_tensor_tropical_dist_of; EXP_1; TR_TENSOR_TROPICAL_RAY_MUL;
    TR_TENSOR_TROPICAL_LAWS_EDGE_FACTS; TR_TENSOR_TROPICAL_LAWS_IXNUMS2;
    tr_tensor_tropical_is_price; TR_TENSOR_TROPICAL_LAWS_EDGE_IN]);;

(* ------------------------------------------------------------------------- *)
(* The basket of the two planar pairs.                                       *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_tropical_square_sides = new_definition
 `tr_tensor_tropical_square_sides (i:bool) =
    if i then tr_tensor_tropical_raw_obj (tr_tensor_tropical_square_vert 1)
    else tr_tensor_tropical_raw_obj (tr_tensor_tropical_square_horiz 1)`;;

let TR_TENSOR_TROPICAL_SQUARE_SIDES = prove
 (`tr_tensor_tropical_basket tr_tensor_tropical_mode_mod (:bool)
     tr_tensor_tropical_square_sides (\i. &1) /\
   !i. tr_tensor_layout_supp (FST (tr_tensor_tropical_square_sides i)) SUBSET
       {0,1,2,3}`,
  ASM_SMT_TAC[tr_tensor_tropical_basket; FINITE_BOOL; tr_tensor_tropical_square_sides;
    tr_tensor_tropical_square_vert;
    tr_tensor_tropical_square_horiz; TR_TENSOR_TROPICAL_SQUARE_PAIR_ALLOWED]);;

let tr_tensor_tropical_square_boundary = new_definition
 `tr_tensor_tropical_square_boundary u v =
    tr_tensor_tropical_raw_prod (tr_tensor_tropical_square_horiz u)
      (tr_tensor_tropical_square_vert v)`;;

let TR_TENSOR_TROPICAL_CROSSING_UNIV_BOOL = prove
 (`(:bool) = {F,T}`,
  REWRITE_TAC[EXTENSION; IN_UNIV; IN_INSERT; NOT_IN_EMPTY] THEN CONV_TAC TAUT);;

let TR_TENSOR_TROPICAL_SQUARE_BOUNDARY_OF_MEM = prove
 (`!w x.
        x IN tr_tensor_tropical_basket_traj (:bool) tr_tensor_tropical_square_sides
               (\i. &1) w
        ==> ?u v. u + v <= w /\
                  x = tr_tensor_tropical_raw_obj (tr_tensor_tropical_square_boundary u v)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TR_TENSOR_TROPICAL_BASKET_TRAJ_AT_N; tr_tensor_tropical_basket_menu; IN_ELIM_THM;
              tr_tensor_tropical_basket_cost; tr_tensor_tropical_basket_pack] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:bool->num` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`(p:bool->num) F`; `(p:bool->num) T`] THEN
  UNDISCH_TAC `sum (:bool) (\i. &((p:bool->num) i) * &1) <= &w` THEN
  SIMP_TAC[TR_TENSOR_TROPICAL_CROSSING_UNIV_BOOL; SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
  REWRITE_TAC[REAL_MUL_RID; REAL_ADD_RID; REAL_OF_NUM_ADD; REAL_OF_NUM_LE] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(CONJUNCT1 TR_TENSOR_TROPICAL_SQUARE_SIDES) THEN
  REWRITE_TAC[tr_tensor_tropical_basket; IN_UNIV] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[TR_TENSOR_TROPICAL_OBJ_PRODUCT_INSERT; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
               NOT_IN_EMPTY; TR_TENSOR_TROPICAL_OBJ_POW_IN; TR_TENSOR_TROPICAL_OBJ_PRODUCT_EMPTY;
               TR_TENSOR_TROPICAL_OBJ_MUL_RID] THEN
  ASM_SMT_TAC[tr_tensor_tropical_square_sides; tr_tensor_tropical_square_horiz;
              tr_tensor_tropical_square_vert; TR_TENSOR_TROPICAL_SQUARE_PAIR_POW;
              tr_tensor_tropical_square_boundary; TR_TENSOR_TROPICAL_RAW_PROD_OBJ]);;

(* ------------------------------------------------------------------------- *)
(* The comparison: crossing pair against the basket.                         *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_TROPICAL_SQUARE_TX = prove
 (`(!v. tr_tensor_tropical_is_price
          (tr_tensor_tropical_traj_on tr_tensor_tropical_mode_mod {0,1,2,3},
           tr_tensor_tropical_traj_one,tr_tensor_tropical_traj_mul,
           tr_tensor_tropical_traj_sup)
          (tr_tensor_tropical_tx tr_tensor_tropical_mode_mod) v
        ==> ~tr_tensor_wire_geometry_non_tree {0,1,2,3}
               (tr_tensor_tropical_dist_of tr_tensor_tropical_mode_mod v))
   ==> tr_tensor_tropical_tx tr_tensor_tropical_mode_mod
         (tr_tensor_tropical_ray tr_tensor_tropical_mode_mod
            (tr_tensor_tropical_raw_obj (tr_tensor_tropical_square_cross 1)))
         (tr_tensor_tropical_basket_traj (:bool) tr_tensor_tropical_square_sides
            (\i. &1))`,
  STRIP_TAC THEN
  MATCH_MP_TAC TR_TENSOR_TROPICAL_STABLE_COMPARE THEN
  EXISTS_TAC `{0,1,2,3}` THEN
  MP_TAC TR_TENSOR_TROPICAL_SQUARE_SIDES THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`0`; `2`; `1`; `3`; `1`] TR_TENSOR_TROPICAL_SQUARE_PAIR_ALLOWED) THEN
  REWRITE_TAC[GSYM tr_tensor_tropical_square_cross] THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE {0,1,2,3} /\ ~({0,1,2,3} = {})` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; NOT_INSERT_EMPTY]; ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_tensor_layout_supp (FST (tr_tensor_tropical_raw_obj (tr_tensor_tropical_square_cross 1)))
    SUBSET {0,1,2,3}` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_TROPICAL_RAY_IN THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC TR_TENSOR_TROPICAL_BASKET_TRAJ_IN THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[TR_TENSOR_TROPICAL_STABLE_RAY];
    ASM_SMT_TAC[TR_TENSOR_TROPICAL_BASKET_STABLE];
    ALL_TAC] THEN
  X_GEN_TAC `v:(num->(num)layout#(idx->complex)->bool)->real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `tr_tensor_wire_geometry_wire_laws {0,1,2,3}
                  (tr_tensor_tropical_dist_of tr_tensor_tropical_mode_mod v)` MP_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_TROPICAL_IS_PRICE_WIRE_LAWS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_wire_geometry_wire_laws; tr_tensor_wire_geometry_is_pseudo] THEN
  DISCH_THEN(MP_TAC o SPECL [`2`; `1`] o CONJUNCT1 o CONJUNCT2 o CONJUNCT1) THEN
  MP_TAC(ISPECL [`{0,1,2,3}`; `v:(num->(num)layout#(idx->complex)->bool)->real`;
                 `0`; `2`; `1`; `3`] TR_TENSOR_TROPICAL_SQUARE_PAIR_PRICE) THEN
  MP_TAC(ISPECL [`{0,1,2,3}`; `v:(num->(num)layout#(idx->complex)->bool)->real`;
                 `0`; `1`; `2`; `3`] TR_TENSOR_TROPICAL_SQUARE_PAIR_PRICE) THEN
  MP_TAC(ISPECL [`{0,1,2,3}`; `v:(num->(num)layout#(idx->complex)->bool)->real`;
                 `1`; `2`; `0`; `3`] TR_TENSOR_TROPICAL_SQUARE_PAIR_PRICE) THEN
  REWRITE_TAC[GSYM tr_tensor_tropical_square_cross; GSYM tr_tensor_tropical_square_horiz;
              GSYM tr_tensor_tropical_square_vert] THEN
  MP_TAC(ISPECL [`tr_tensor_tropical_mode_mod`; `{0,1,2,3}`; `(:bool)`;
                 `tr_tensor_tropical_square_sides`; `\i:bool. &1`;
                 `v:(num->(num)layout#(idx->complex)->bool)->real`; `F`]
    TR_TENSOR_TROPICAL_BASKET_PRICE_LETTER_LE) THEN
  MP_TAC(ISPECL [`tr_tensor_tropical_mode_mod`; `{0,1,2,3}`; `(:bool)`;
                 `tr_tensor_tropical_square_sides`; `\i:bool. &1`;
                 `v:(num->(num)layout#(idx->complex)->bool)->real`; `T`]
    TR_TENSOR_TROPICAL_BASKET_PRICE_LETTER_LE) THEN
  ASM_REWRITE_TAC[IN_UNIV; tr_tensor_tropical_square_sides; REAL_MUL_LID] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `v:(num->(num)layout#(idx->complex)->bool)->real`) THEN
  ASM_REWRITE_TAC[tr_tensor_wire_geometry_non_tree; NOT_EXISTS_THM] THEN
  DISCH_THEN(MP_TAC o SPECL [`0`; `2`; `1`; `3`]) THEN
  REWRITE_TAC[IN_INSERT; REAL_NOT_LT] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Resolving the crossing from the transaction.                              *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_tropical_crossing_entry = new_definition
 `tr_tensor_tropical_crossing_entry (z:complex) r r' =
    if r then (if r' then Re z else Im z) else (if r' then --(Im z) else Re z)`;;

let TR_TENSOR_TROPICAL_CROSSING_ENTRY_INT = prove
 (`!z r r'. integer (Re z) /\ integer (Im z)
            ==> real_of_int (int_of_real (tr_tensor_tropical_crossing_entry z r r')) =
                tr_tensor_tropical_crossing_entry z r r'`,
  ASM_SMT_TAC[int_tybij; tr_tensor_tropical_crossing_entry; INTEGER_NEG]);;

let TR_TENSOR_TROPICAL_CROSSING_ENTRY_LE = prove
 (`!z r r'. abs (tr_tensor_tropical_crossing_entry z r r') <= norm z`,
  ASM_SMT_TAC[tr_tensor_tropical_crossing_entry; COMPLEX_NORM_GE_RE_IM]);;

let TR_TENSOR_TROPICAL_CROSSING_SUM_LT8 = prove
 (`!f. sum {p | p < 8} f = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7`,
  ASM_SMT_TAC[NUMSEG_LT; SUM_CLAUSES_NUMSEG]);;

let TR_TENSOR_TROPICAL_CROSSING_RE_PROD = prove
 (`!a b c d.
     Re(a * b * c * d) =
     sum {p | p < 8}
       (\p. tr_tensor_tropical_crossing_entry a F (ODD (p DIV 4)) *
            tr_tensor_tropical_crossing_entry b (ODD (p DIV 4)) (ODD (p DIV 2)) *
            tr_tensor_tropical_crossing_entry c (ODD (p DIV 2)) (ODD p) *
            tr_tensor_tropical_crossing_entry d (ODD p) F)`,
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_CROSSING_SUM_LT8; tr_tensor_tropical_crossing_entry; complex_mul;
    RE; IM]);;

let TR_TENSOR_TROPICAL_CROSSING_MUL4 = prove
 (`!c g0 g1 g2 g3:complex.
     (c * g0) * (c * g1) * (c * g2) * (c * g3) = c pow 4 * (g0 * g1 * g2 * g3)`,
  REPEAT GEN_TAC THEN CONV_TAC COMPLEX_RING);;

let TR_TENSOR_TROPICAL_CROSSING_SCALE = prove
 (`!k g0 g1 g2 g3.
     Re(g0 * g1 * g2 * g3) =
     inv(&2 pow (k * 4)) *
     Re((Cx(&2) pow k * g0) * (Cx(&2) pow k * g1) * (Cx(&2) pow k * g2) *
        (Cx(&2) pow k * g3))`,
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_CROSSING_MUL4; CX_POW; REAL_POW_POW; RE_MUL_CX; REAL_MUL_ASSOC;
    REAL_MUL_LINV; REAL_POW_EQ_0; REAL_MUL_LID]);;

let tr_tensor_tropical_crossing_diag = new_definition
 `tr_tensor_tropical_crossing_diag i j a b =
    ixpair (ixpair (ixpair i i) (ixpair j j)) (ixpair (ixpair a a) (ixpair b b))`;;

let tr_tensor_tropical_crossing_point = new_definition
 `tr_tensor_tropical_crossing_point x1 x2 x3 x4 =
    ixpair (ixpair (Ixn x1) (Ixn x3)) (ixpair (Ixn x2) (Ixn x4))`;;

let tr_tensor_tropical_crossing_same = new_definition
 `tr_tensor_tropical_crossing_same x =
    ixpair (ixpair (Ixn x) (Ixn x)) (ixpair (Ixn x) (Ixn x))`;;

let TR_TENSOR_TROPICAL_CROSSING_IXN_IN = prove
 (`!n x. Ixn x IN ixnums n <=> x < n`,
  REWRITE_TAC[TR_BASIC_IN_IXNUMS; TR_BASIC_IDX_INJ] THEN MESON_TAC[]);;

let TR_TENSOR_TROPICAL_CROSSING_LAYOUTS = prove
 (`(!w. FST (tr_tensor_tropical_square_cross w) =
        tr_tensor_layout_prod (tr_tensor_layout_wire 0 2 (ixnums (2 EXP w)))
                              (tr_tensor_layout_wire 1 3 (ixnums (2 EXP w)))) /\
   (!w. SND (tr_tensor_tropical_square_cross w) =
        tr_tensor_tmul complex_ring (tr_tensor_wire complex_ring) (tr_tensor_wire complex_ring)) /\
   (!u v. FST (tr_tensor_tropical_square_boundary u v) =
        tr_tensor_layout_prod
          (tr_tensor_layout_prod (tr_tensor_layout_wire 0 1 (ixnums (2 EXP u)))
                                 (tr_tensor_layout_wire 2 3 (ixnums (2 EXP u))))
          (tr_tensor_layout_prod (tr_tensor_layout_wire 1 2 (ixnums (2 EXP v)))
                                 (tr_tensor_layout_wire 0 3 (ixnums (2 EXP v))))) /\
   (!u v. SND (tr_tensor_tropical_square_boundary u v) =
        tr_tensor_tmul complex_ring
          (tr_tensor_tmul complex_ring (tr_tensor_wire complex_ring) (tr_tensor_wire complex_ring))
          (tr_tensor_tmul complex_ring (tr_tensor_wire complex_ring) (tr_tensor_wire complex_ring)))`,
  REWRITE_TAC[tr_tensor_tropical_square_cross; tr_tensor_tropical_square_boundary;
              tr_tensor_tropical_square_horiz; tr_tensor_tropical_square_vert;
              tr_tensor_tropical_square_pair; tr_tensor_tropical_raw_prod;
              tr_tensor_tropical_raw_edge]);;

let TR_TENSOR_TROPICAL_CROSSING_CPRODUCT4 = prove
 (`!f:num->complex. cproduct {0,1,2,3} f = f 0 * f 1 * f 2 * f 3`,
  GEN_TAC THEN SIMP_TAC[CPRODUCT_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; ARITH_EQ; COMPLEX_MUL_RID]);;

let TR_TENSOR_TROPICAL_CROSSING_AT4 = prove
 (`!u v w (g:num->idx->complex) i j a b x1 x2 x3 x4.
     (!s. s IN {0,1,2,3}
          ==> tr_tensor_layout_at
                (tr_tensor_layout_prod (FST (tr_tensor_tropical_square_boundary u v))
                                       (FST (tr_tensor_tropical_square_cross w))) s (g s)) /\
     i IN ixnums (2 EXP u) /\ j IN ixnums (2 EXP u) /\
     a IN ixnums (2 EXP v) /\ b IN ixnums (2 EXP v) /\
     x1 < 2 EXP w /\ x2 < 2 EXP w /\ x3 < 2 EXP w /\ x4 < 2 EXP w
     ==> cproduct {0,1,2,3}
           (\s. g s (ixpair (tr_tensor_tropical_crossing_diag i j a b)
                            (tr_tensor_tropical_crossing_point x1 x2 x3 x4))) =
         g 0 (ixpair (tr_tensor_tropical_crossing_diag i i b b) (tr_tensor_tropical_crossing_same x1)) *
         g 1 (ixpair (tr_tensor_tropical_crossing_diag i i a a) (tr_tensor_tropical_crossing_same x2)) *
         g 2 (ixpair (tr_tensor_tropical_crossing_diag j j a a) (tr_tensor_tropical_crossing_same x3)) *
         g 3 (ixpair (tr_tensor_tropical_crossing_diag j j b b) (tr_tensor_tropical_crossing_same x4))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[TR_TENSOR_TROPICAL_CROSSING_CPRODUCT4] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tr_tensor_layout_at; TR_TENSOR_TROPICAL_CROSSING_LAYOUTS]) THEN
  let step n =
    FIRST_ASSUM(MP_TAC o SPEC n o check (is_forall o concl)) THEN
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN CONV_TAC NUM_REDUCE_CONV THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[TR_TENSOR_LAYOUT_REL_PROD_PAIR; tr_tensor_tropical_crossing_diag;
                tr_tensor_tropical_crossing_point; tr_tensor_tropical_crossing_same] THEN
    SIMP_TAC[TR_TENSOR_LAYOUT_REL_WIRE; TR_TENSOR_TROPICAL_CROSSING_LABEL_FACTS] THEN
    ASM_REWRITE_TAC[TR_TENSOR_TROPICAL_CROSSING_IXN_IN; ARITH_EQ] in
  SUBGOAL_THEN
   `(g:num->idx->complex) 0 (ixpair (tr_tensor_tropical_crossing_diag i j a b)
                                    (tr_tensor_tropical_crossing_point x1 x2 x3 x4)) =
    g 0 (ixpair (tr_tensor_tropical_crossing_diag i i b b) (tr_tensor_tropical_crossing_same x1)) /\
    g 1 (ixpair (tr_tensor_tropical_crossing_diag i j a b)
                (tr_tensor_tropical_crossing_point x1 x2 x3 x4)) =
    g 1 (ixpair (tr_tensor_tropical_crossing_diag i i a a) (tr_tensor_tropical_crossing_same x2)) /\
    g 2 (ixpair (tr_tensor_tropical_crossing_diag i j a b)
                (tr_tensor_tropical_crossing_point x1 x2 x3 x4)) =
    g 2 (ixpair (tr_tensor_tropical_crossing_diag j j a a) (tr_tensor_tropical_crossing_same x3)) /\
    g 3 (ixpair (tr_tensor_tropical_crossing_diag i j a b)
                (tr_tensor_tropical_crossing_point x1 x2 x3 x4)) =
    g 3 (ixpair (tr_tensor_tropical_crossing_diag j j b b) (tr_tensor_tropical_crossing_same x4))`
   (fun th -> REWRITE_TAC[th]) THEN
  REPEAT CONJ_TAC THENL [step `0`; step `1`; step `2`; step `3`]);;

let TR_TENSOR_TROPICAL_CROSSING_DELTA = prove
 (`!X a (f:idx->complex).
     FINITE X /\ a IN X
     ==> vsum X (\b. (if a = b then Cx(&1) else Cx(&0)) * f b) = f a`,
  ASM_SMT_TAC[VSUM_EQ; COMPLEX_MUL_LID; COMPLEX_MUL_LZERO; COMPLEX_VEC_0; VSUM_DELTA]);;

let TR_TENSOR_TROPICAL_CROSSING_WIRE_SUM = prove
 (`!X (f:idx->complex).
     FINITE X
     ==> vsum (ixprod X X) (\e. tr_tensor_wire complex_ring e * f e) =
         vsum X (\a. f (ixpair a a))`,
  ASM_SIMP_TAC[TR_TENSOR_TROPICAL_VSUM_IXPROD; TR_TENSOR_WIRE_APPLY; COMPLEX_RING_CLAUSES;
    TR_TENSOR_TROPICAL_CROSSING_DELTA]);;

let TR_TENSOR_TROPICAL_CROSSING_MUL_REASSOC = prove
 (`!a b c d g:complex. ((a * b) * (c * d)) * g = a * (b * (c * (d * g)))`,
  REPEAT GEN_TAC THEN CONV_TAC COMPLEX_RING);;

let TR_TENSOR_TROPICAL_CROSSING_DIAG_SUM = prove
 (`!u v (G:idx->complex).
     vsum (tr_tensor_layout_fmt (FST (tr_tensor_tropical_square_boundary u v)))
       (\y. SND (tr_tensor_tropical_square_boundary u v) y * G y) =
     vsum (ixnums (2 EXP u)) (\i. vsum (ixnums (2 EXP u)) (\j.
       vsum (ixnums (2 EXP v)) (\a. vsum (ixnums (2 EXP v)) (\b.
         G (tr_tensor_tropical_crossing_diag i j a b)))))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TR_TENSOR_TROPICAL_CROSSING_LAYOUTS; TR_TENSOR_LAYOUT_REL_PROD] THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_WIRE; TR_TENSOR_TROPICAL_CROSSING_LABEL_FACTS;
    TR_BASIC_FINITE_IXPROD; TR_TENSOR_TROPICAL_VSUM_IXPROD; TR_TENSOR_TMUL_APPLY;
    COMPLEX_RING_CLAUSES; TR_TENSOR_TROPICAL_CROSSING_MUL_REASSOC; VSUM_COMPLEX_LMUL;
    TR_TENSOR_TROPICAL_CROSSING_WIRE_SUM; tr_tensor_tropical_crossing_diag]);;

let TR_TENSOR_TROPICAL_CROSSING_IXNUMS_SUM = prove
 (`!n (f:idx->real). sum (ixnums n) f = sum {i | i < n} (\i. f (Ixn i))`,
  MATCH_ACCEPT_TAC TR_BASIC_SUM_IXNUMS);;

let TR_TENSOR_TROPICAL_CROSSING_SWAP5 = prove
 (`!(f:num->num->num->num->num->real) I1 J1 A1 B1 P1.
     FINITE I1 /\ FINITE J1 /\ FINITE A1 /\ FINITE B1 /\ FINITE P1
     ==> sum I1 (\i. sum J1 (\j. sum A1 (\a. sum B1 (\b. sum P1 (\p. f i j a b p))))) =
         sum P1 (\p. sum I1 (\i. sum J1 (\j. sum A1 (\a. sum B1 (\b. f i j a b p)))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i j a. sum B1 (\b. sum P1 (\p. (f:num->num->num->num->num->real) i j a b p)) =
                        sum P1 (\p. sum B1 (\b. f i j a b p))` (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(BETA_RULE(ISPECL [`\b p. (f:num->num->num->num->num->real) i j a b p`;
                             `B1:num->bool`; `P1:num->bool`] SUM_SWAP)) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!i j. sum A1 (\a. sum P1 (\p. sum B1 (\b. (f:num->num->num->num->num->real) i j a b p))) =
                      sum P1 (\p. sum A1 (\a. sum B1 (\b. f i j a b p)))` (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(BETA_RULE(ISPECL [`\a p. sum B1 (\b. (f:num->num->num->num->num->real) i j a b p)`;
                             `A1:num->bool`; `P1:num->bool`] SUM_SWAP)) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. sum J1 (\j. sum P1 (\p. sum A1 (\a. sum B1 (\b. (f:num->num->num->num->num->real) i j a b p)))) =
                    sum P1 (\p. sum J1 (\j. sum A1 (\a. sum B1 (\b. f i j a b p))))` (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN
    MP_TAC(BETA_RULE(ISPECL [`\j p. sum A1 (\a. sum B1 (\b. (f:num->num->num->num->num->real) i j a b p))`;
                             `J1:num->bool`; `P1:num->bool`] SUM_SWAP)) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL [`\i p. sum J1 (\j. sum A1 (\a. sum B1 (\b. (f:num->num->num->num->num->real) i j a b p)))`;
                           `I1:num->bool`; `P1:num->bool`] SUM_SWAP)) THEN
  ASM_REWRITE_TAC[]);;

let TR_TENSOR_TROPICAL_CROSSING_FMT = prove
 (`!u v w.
     tr_tensor_layout_fmt
       (tr_tensor_layout_prod (FST (tr_tensor_tropical_square_boundary u v))
                              (FST (tr_tensor_tropical_square_cross w))) =
     ixprod (ixprod (ixprod (ixprod (ixnums (2 EXP u)) (ixnums (2 EXP u)))
                            (ixprod (ixnums (2 EXP u)) (ixnums (2 EXP u))))
                    (ixprod (ixprod (ixnums (2 EXP v)) (ixnums (2 EXP v)))
                            (ixprod (ixnums (2 EXP v)) (ixnums (2 EXP v)))))
            (ixprod (ixprod (ixnums (2 EXP w)) (ixnums (2 EXP w)))
                    (ixprod (ixnums (2 EXP w)) (ixnums (2 EXP w))))`,
  SIMP_TAC[TR_TENSOR_TROPICAL_CROSSING_LAYOUTS; TR_TENSOR_LAYOUT_REL_PROD;
    TR_TENSOR_LAYOUT_REL_WIRE; TR_TENSOR_TROPICAL_CROSSING_LABEL_FACTS]);;

let TR_TENSOR_TROPICAL_CROSSING_CANON_IN = prove
 (`!u v w i j a b x.
     i < 2 EXP u /\ j < 2 EXP u /\ a < 2 EXP v /\ b < 2 EXP v /\ x < 2 EXP w
     ==> ixpair (tr_tensor_tropical_crossing_diag (Ixn i) (Ixn j) (Ixn a) (Ixn b))
                (tr_tensor_tropical_crossing_same x) IN
         tr_tensor_layout_fmt
           (tr_tensor_layout_prod (FST (tr_tensor_tropical_square_boundary u v))
                                  (FST (tr_tensor_tropical_square_cross w)))`,
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_CROSSING_FMT; tr_tensor_tropical_crossing_diag;
    tr_tensor_tropical_crossing_same; TR_BASIC_IXPAIR_IN_IXPROD;
      TR_TENSOR_TROPICAL_CROSSING_IXN_IN]);;

let TR_TENSOR_TROPICAL_CROSSING_TABLE_BOUND = prove
 (`!z r r' n. integer (Re z) /\ integer (Im z) /\ norm z <= &2 pow n
              ==> abs (int_of_real (tr_tensor_tropical_crossing_entry z r r')) <= &2 pow n`,
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_CROSSING_ENTRY_INT; TR_TENSOR_TROPICAL_CROSSING_ENTRY_LE]);;

let tr_tensor_tropical_crossing_table = new_definition
 `tr_tensor_tropical_crossing_table (Z:num->idx->complex) s r r' (x:num) (i:num) (a:num) =
    int_of_real (tr_tensor_tropical_crossing_entry
      (Z s (ixpair (tr_tensor_tropical_crossing_diag (Ixn i) (Ixn i) (Ixn a) (Ixn a))
                   (tr_tensor_tropical_crossing_same x))) r r')`;;

let tr_tensor_tropical_crossing_terms = new_definition
 `tr_tensor_tropical_crossing_terms u v k (Z:num->idx->complex) p =
    tr_tensor_diagonal_crossing_mk_term u v
      (tr_tensor_tropical_crossing_table Z 0 F (ODD (p DIV 4)))
      (tr_tensor_tropical_crossing_table Z 1 (ODD (p DIV 4)) (ODD (p DIV 2)))
      (tr_tensor_tropical_crossing_table Z 2 (ODD (p DIV 2)) (ODD p))
      (tr_tensor_tropical_crossing_table Z 3 (ODD p) F)
      (--(&(k * 4)))`;;

let tr_tensor_tropical_crossing_amount = new_definition
 `tr_tensor_tropical_crossing_amount t x1 x2 x3 x4 =
    &2 zpow tr_tensor_diagonal_crossing_term_e t *
    real_of_int (tr_tensor_diagonal_crossing_term_contract t x1 x2 x3 x4)`;;

let TR_TENSOR_TROPICAL_CROSSING_TABLE_REAL = prove
 (`!u v w k (g:num->idx->complex) s i a x r r'.
     (!s y. s IN {0,1,2,3} /\
            y IN tr_tensor_layout_fmt
                   (tr_tensor_layout_prod (FST (tr_tensor_tropical_square_boundary u v))
                                          (FST (tr_tensor_tropical_square_cross w)))
            ==> tr_tensor_tropical_dyadic k (g s y)) /\
     s IN {0,1,2,3} /\ i < 2 EXP u /\ a < 2 EXP v /\ x < 2 EXP w
     ==> real_of_int (tr_tensor_tropical_crossing_table (\s y. Cx(&2) pow k * g s y) s r r' x i a) =
         tr_tensor_tropical_crossing_entry
           (Cx(&2) pow k *
            g s (ixpair (tr_tensor_tropical_crossing_diag (Ixn i) (Ixn i) (Ixn a) (Ixn a))
                        (tr_tensor_tropical_crossing_same x))) r r'`,
  ASM_SIMP_TAC[tr_tensor_tropical_crossing_table; TR_TENSOR_TROPICAL_CROSSING_ENTRY_INT;
    tr_tensor_tropical_dyadic; TR_TENSOR_TROPICAL_CROSSING_CANON_IN]);;

let TR_TENSOR_TROPICAL_CROSSING_POINT_EQ = prove
 (`!u v w k (g:num->idx->complex) i j a b x1 x2 x3 x4.
     (!s. s IN {0,1,2,3}
          ==> tr_tensor_layout_at
                (tr_tensor_layout_prod (FST (tr_tensor_tropical_square_boundary u v))
                                       (FST (tr_tensor_tropical_square_cross w))) s (g s)) /\
     (!s y. s IN {0,1,2,3} /\
            y IN tr_tensor_layout_fmt
                   (tr_tensor_layout_prod (FST (tr_tensor_tropical_square_boundary u v))
                                          (FST (tr_tensor_tropical_square_cross w)))
            ==> tr_tensor_tropical_dyadic k (g s y)) /\
     i < 2 EXP u /\ j < 2 EXP u /\ a < 2 EXP v /\ b < 2 EXP v /\
     x1 < 2 EXP w /\ x2 < 2 EXP w /\ x3 < 2 EXP w /\ x4 < 2 EXP w
     ==> Re (cproduct {0,1,2,3}
              (\s. g s (ixpair (tr_tensor_tropical_crossing_diag (Ixn i) (Ixn j) (Ixn a) (Ixn b))
                               (tr_tensor_tropical_crossing_point x1 x2 x3 x4)))) =
         sum {p | p < 8}
           (\p. &2 zpow (--(&(k * 4))) *
                (real_of_int (tr_tensor_tropical_crossing_table (\s y. Cx(&2) pow k * g s y)
                                0 F (ODD (p DIV 4)) x1 i b) *
                 real_of_int (tr_tensor_tropical_crossing_table (\s y. Cx(&2) pow k * g s y)
                                1 (ODD (p DIV 4)) (ODD (p DIV 2)) x2 i a) *
                 real_of_int (tr_tensor_tropical_crossing_table (\s y. Cx(&2) pow k * g s y)
                                2 (ODD (p DIV 2)) (ODD p) x3 j a) *
                 real_of_int (tr_tensor_tropical_crossing_table (\s y. Cx(&2) pow k * g s y)
                                3 (ODD p) F x4 j b)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`u:num`; `v:num`; `w:num`; `g:num->idx->complex`; `Ixn i`; `Ixn j`;
                 `Ixn a`; `Ixn b`; `x1:num`; `x2:num`; `x3:num`; `x4:num`]
    TR_TENSOR_TROPICAL_CROSSING_AT4) THEN
  ASM_REWRITE_TAC[TR_TENSOR_TROPICAL_CROSSING_IXN_IN] THEN DISCH_THEN SUBST1_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [SPEC `k:num` TR_TENSOR_TROPICAL_CROSSING_SCALE] THEN
  REWRITE_TAC[TR_TENSOR_TROPICAL_CROSSING_RE_PROD; GSYM SUM_LMUL] THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `p:num` THEN DISCH_TAC THEN BETA_TAC THEN
  REWRITE_TAC[REAL_ZPOW_NEG; REAL_ZPOW_NUM] THEN AP_TERM_TAC THEN
  MP_TAC(SPECL [`u:num`; `v:num`; `w:num`; `k:num`; `g:num->idx->complex`]
    TR_TENSOR_TROPICAL_CROSSING_TABLE_REAL) THEN
  ASM_SIMP_TAC[IN_INSERT]);;

let TR_TENSOR_TROPICAL_CROSSING_REAL_TABLES = prove
 (`!u v w k C (g:num->idx->complex).
     u + v <= w /\ k * 4 <= C * w /\
     (!s. s IN {0,1,2,3}
          ==> tr_tensor_layout_at
                (tr_tensor_layout_prod (FST (tr_tensor_tropical_square_boundary u v))
                                       (FST (tr_tensor_tropical_square_cross w))) s (g s)) /\
     (!s y. s IN {0,1,2,3} /\
            y IN tr_tensor_layout_fmt
                   (tr_tensor_layout_prod (FST (tr_tensor_tropical_square_boundary u v))
                                          (FST (tr_tensor_tropical_square_cross w)))
            ==> tr_tensor_tropical_dyadic k (g s y)) /\
     (!s y. s IN {0,1,2,3} /\
            y IN tr_tensor_layout_fmt
                   (tr_tensor_layout_prod (FST (tr_tensor_tropical_square_boundary u v))
                                          (FST (tr_tensor_tropical_square_cross w)))
            ==> norm (g s y) <= tr_tensor_tropical_b k)
     ==> (!p. tr_tensor_diagonal_crossing_term w
                (tr_tensor_tropical_crossing_terms u v k (\s y. Cx(&2) pow k * g s y) p) /\
              tr_tensor_diagonal_crossing_term_small w
                (tr_tensor_tropical_crossing_terms u v k (\s y. Cx(&2) pow k * g s y) p) C) /\
         (!x1 x2 x3 x4.
            x1 < 2 EXP w /\ x2 < 2 EXP w /\ x3 < 2 EXP w /\ x4 < 2 EXP w
            ==> Re (vsum (tr_tensor_layout_fmt (FST (tr_tensor_tropical_square_boundary u v)))
                      (\y. SND (tr_tensor_tropical_square_boundary u v) y *
                           cproduct {0,1,2,3}
                             (\s. g s (ixpair y (tr_tensor_tropical_crossing_point x1 x2 x3 x4))))) =
                sum {p | p < 8}
                  (\p. tr_tensor_tropical_crossing_amount
                         (tr_tensor_tropical_crossing_terms u v k (\s y. Cx(&2) pow k * g s y) p)
                         x1 x2 x3 x4))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `!s x i a r r'. s IN {0,1,2,3} /\ x < 2 EXP w /\ i < 2 EXP u /\ a < 2 EXP v
        ==> abs (tr_tensor_tropical_crossing_table (\s y. Cx(&2) pow k * (g:num->idx->complex) s y)
                   s r r' x i a) <= &2 pow (C * w)`
     ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_tropical_crossing_table] THEN
      MATCH_MP_TAC TR_TENSOR_TROPICAL_CROSSING_TABLE_BOUND THEN
      REWRITE_TAC[CONJ_ASSOC] THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[GSYM tr_tensor_tropical_dyadic; TR_TENSOR_TROPICAL_CROSSING_CANON_IN];
          ALL_TAC] THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW; COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
      TRANS_TAC REAL_LE_TRANS `&2 pow k * &2 pow k` THEN
      ASM_SMT_TAC[REAL_LE_LMUL; REAL_POW_LE; tr_tensor_tropical_b; REAL_POW_ADD; REAL_POW_MONO;
        TR_TENSOR_TROPICAL_CROSSING_CANON_IN];
      ALL_TAC] THEN
    GEN_TAC THEN
    ASM_SIMP_TAC[tr_tensor_diagonal_crossing_term; tr_tensor_diagonal_crossing_term_small;
      tr_tensor_tropical_crossing_terms; tr_tensor_diagonal_crossing_term_u;
      tr_tensor_diagonal_crossing_term_v; tr_tensor_diagonal_crossing_term_t1;
      tr_tensor_diagonal_crossing_term_t2; tr_tensor_diagonal_crossing_term_t3;
      tr_tensor_diagonal_crossing_term_t4; tr_tensor_diagonal_crossing_term_e;
      tr_tensor_diagonal_crossing_label; IN_ELIM_THM; IN_INSERT; INT_ABS_NEG; INT_ABS_NUM;
      INT_OF_NUM_LE];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_tropical_crossing_amount; tr_tensor_tropical_crossing_terms;
    tr_tensor_diagonal_crossing_term_e; tr_tensor_diagonal_crossing_term_contract;
    tr_tensor_diagonal_crossing_term_u; tr_tensor_diagonal_crossing_term_v;
    tr_tensor_diagonal_crossing_term_t1; tr_tensor_diagonal_crossing_term_t2;
    tr_tensor_diagonal_crossing_term_t3; tr_tensor_diagonal_crossing_term_t4;
    tr_tensor_diagonal_crossing_label; int_isum; int_mul_th; GSYM SUM_LMUL] THEN
  W(MP_TAC o PART_MATCH (rhs o rand) TR_TENSOR_TROPICAL_CROSSING_SWAP5 o rhs o snd) THEN
  ANTS_TAC THENL [REWRITE_TAC[FINITE_NUMSEG_LT]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  SIMP_TAC[TR_TENSOR_TROPICAL_CROSSING_DIAG_SUM; RE_VSUM;
    TR_TENSOR_TROPICAL_CROSSING_LABEL_FACTS] THEN
  REWRITE_TAC[TR_TENSOR_TROPICAL_CROSSING_IXNUMS_SUM] THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `j:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `a:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `b:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC TR_TENSOR_TROPICAL_CROSSING_POINT_EQ THEN
  MAP_EVERY EXISTS_TAC [`u:num`; `v:num`; `w:num`] THEN ASM_REWRITE_TAC[]);;

let TR_TENSOR_TROPICAL_CROSSING_SUPPS = prove
 (`!u v w. tr_tensor_layout_supp (FST (tr_tensor_tropical_square_boundary u v)) SUBSET {0,1,2,3} /\
           tr_tensor_layout_supp (FST (tr_tensor_tropical_square_cross w)) SUBSET {0,1,2,3}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[TR_TENSOR_TROPICAL_CROSSING_LAYOUTS] THEN
  MP_TAC(ISPECL [`0`; `1`; `ixnums (2 EXP u)`] TR_TENSOR_TROPICAL_LAWS_SUPP_WIRE) THEN
  MP_TAC(ISPECL [`2`; `3`; `ixnums (2 EXP u)`] TR_TENSOR_TROPICAL_LAWS_SUPP_WIRE) THEN
  MP_TAC(ISPECL [`1`; `2`; `ixnums (2 EXP v)`] TR_TENSOR_TROPICAL_LAWS_SUPP_WIRE) THEN
  MP_TAC(ISPECL [`0`; `3`; `ixnums (2 EXP v)`] TR_TENSOR_TROPICAL_LAWS_SUPP_WIRE) THEN
  MP_TAC(ISPECL [`0`; `2`; `ixnums (2 EXP w)`] TR_TENSOR_TROPICAL_LAWS_SUPP_WIRE) THEN
  MP_TAC(ISPECL [`1`; `3`; `ixnums (2 EXP w)`] TR_TENSOR_TROPICAL_LAWS_SUPP_WIRE) THEN
  REWRITE_TAC[TR_TENSOR_TROPICAL_CROSSING_LABEL_FACTS] THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_SUPP_PROD]);;

let TR_TENSOR_TROPICAL_CROSSING_TABLES_OF_PIECE = prove
 (`!w k C (TT:idx->complex).
     1 <= k /\ (tr_tensor_tropical_round_cost {0,1,2,3} * k) * 4 <= C * w /\
     (!x. x IN tr_tensor_tropical_basket_traj (:bool) tr_tensor_tropical_square_sides (\i. &1) w
          ==> tr_tensor_tropical_obj_bounded x k) /\
     tr_tensor_tropical_avail
       (tr_tensor_tropical_basket_traj (:bool) tr_tensor_tropical_square_sides (\i. &1) w)
       (FST (tr_tensor_tropical_square_cross w)) k TT
     ==> ?(FF:idx->complex) (t:num->tr_tensor_diagonal_crossing_term).
           (!p. tr_tensor_diagonal_crossing_term w (t p) /\
                tr_tensor_diagonal_crossing_term_small w (t p) C) /\
           (!x. x IN tr_tensor_layout_fmt (FST (tr_tensor_tropical_square_cross w))
                ==> tr_tensor_tropical_close tr_tensor_tropical_mode_mod k (TT x) (FF x)) /\
           (!x1 x2 x3 x4.
              x1 < 2 EXP w /\ x2 < 2 EXP w /\ x3 < 2 EXP w /\ x4 < 2 EXP w
              ==> Re (FF (tr_tensor_tropical_crossing_point x1 x2 x3 x4)) =
                  sum {p | p < 8} (\p. tr_tensor_tropical_crossing_amount (t p) x1 x2 x3 x4))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[tr_tensor_tropical_avail]) THEN
  DISCH_THEN(X_CHOOSE_THEN `r:(num)layout#(idx->complex)` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`w:num`; `tr_tensor_tropical_raw_obj (r:(num)layout#(idx->complex))`]
    TR_TENSOR_TROPICAL_SQUARE_BOUNDARY_OF_MEM) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num` (X_CHOOSE_THEN `v:num` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `tr_tensor_tropical_raw_bounded (tr_tensor_tropical_square_boundary u v) k`
    ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_TROPICAL_OBJ_BOUNDED_OBJ];
      ALL_TAC] THEN
  MP_TAC(ISPECL [`tr_tensor_tropical_square_boundary u v`;
                 `FST (tr_tensor_tropical_square_cross w)`; `k:num`; `TT:idx->complex`;
                 `{0,1,2,3}`] TR_TENSOR_TROPICAL_REALIZES_ROUND_FACTORS) THEN
  ASM_SIMP_TAC[TR_TENSOR_TROPICAL_CROSSING_SUPPS; FINITE_INSERT; FINITE_EMPTY;
                  NOT_INSERT_EMPTY; TR_TENSOR_TROPICAL_REALIZES_SOURCE] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:num->idx->complex` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\x. vsum (tr_tensor_layout_fmt (FST (tr_tensor_tropical_square_boundary u v)))
                    (\i. SND (tr_tensor_tropical_square_boundary u v) i *
                         cproduct {0,1,2,3} (\s. (g:num->idx->complex) s (ixpair i x)))` THEN
  EXISTS_TAC `tr_tensor_tropical_crossing_terms u v (tr_tensor_tropical_round_cost {0,1,2,3} * k)
                (\s y. Cx(&2) pow (tr_tensor_tropical_round_cost {0,1,2,3} * k) *
                       (g:num->idx->complex) s y)` THEN
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_CROSSING_REAL_TABLES]);;

let TR_TENSOR_TROPICAL_CROSSING_SUM_CROSS = prove
 (`!(s:A->bool) (t:B->bool) f.
     FINITE s /\ FINITE t
     ==> sum (s CROSS t) (\q. f (FST q) (SND q)) = sum s (\i. sum t (\p. f i p))`,
  MATCH_ACCEPT_TAC TR_TENSOR_ROBUST_FINAL_SUM_CROSS);;

let TR_TENSOR_TROPICAL_CROSSING_REINDEX = prove
 (`!(Ix:A->bool). FINITE Ix
     ==> ?f. (!i. i < CARD Ix ==> f i IN Ix) /\
             (!g:A->real. sum Ix g = sum {i | i < CARD Ix} (\i. g (f i)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`Ix:A->bool`; `CARD (Ix:A->bool)`] HAS_SIZE_INDEX) THEN
  ASM_REWRITE_TAC[HAS_SIZE; EXISTS_UNIQUE_THM] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `f:num->A` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:A->real` THEN
  SUBGOAL_THEN `Ix = IMAGE (f:num->A) {i | i < CARD (Ix:A->bool)}` MP_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[SUM_IMAGE; o_DEF]);;

let TR_TENSOR_TROPICAL_CROSSING_CLOSE_REAL = prove
 (`!p x y. tr_tensor_tropical_close tr_tensor_tropical_mode_mod p x y
           ==> ?z:int. abs (Re x - Re y - &2 pow p * real_of_int z) <= inv (&2 pow p)`,
  ASM_SMT_TAC[tr_tensor_tropical_close; tr_tensor_tropical_b; int_tybij; COMPLEX_NORM_GE_RE_IM;
    RE_SUB; CX_POW; RE_MUL_CX]);;

let TR_TENSOR_TROPICAL_CROSSING_CROSS_VAL = prove
 (`!w x1 x2 x3 x4.
     Re (SND (tr_tensor_tropical_square_cross w) (tr_tensor_tropical_crossing_point x1 x2 x3 x4)) =
     if x1 = x3 /\ x2 = x4 then &1 else &0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TR_TENSOR_TROPICAL_CROSSING_LAYOUTS; tr_tensor_tropical_crossing_point;
              TR_TENSOR_TMUL_APPLY; TR_TENSOR_WIRE_APPLY; COMPLEX_RING_CLAUSES;
              TR_BASIC_IDX_INJ] THEN
  ASM_SMT_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO; RE_CX]);;

let TR_TENSOR_TROPICAL_CROSSING_POINT_IN = prove
 (`!w x1 x2 x3 x4.
     x1 < 2 EXP w /\ x2 < 2 EXP w /\ x3 < 2 EXP w /\ x4 < 2 EXP w
     ==> tr_tensor_tropical_crossing_point x1 x2 x3 x4 IN
         tr_tensor_layout_fmt (FST (tr_tensor_tropical_square_cross w))`,
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_CROSSING_LAYOUTS; TR_TENSOR_LAYOUT_REL_PROD;
    tr_tensor_tropical_crossing_point; TR_TENSOR_LAYOUT_REL_WIRE;
    TR_TENSOR_TROPICAL_CROSSING_LABEL_FACTS; TR_BASIC_IXPAIR_IN_IXPROD;
    TR_TENSOR_TROPICAL_CROSSING_IXN_IN]);;

let TR_TENSOR_TROPICAL_SQUARE_CROSSING_RULE = prove
 (`tr_tensor_tropical_tx tr_tensor_tropical_mode_mod
     (tr_tensor_tropical_ray tr_tensor_tropical_mode_mod
        (tr_tensor_tropical_raw_obj (tr_tensor_tropical_square_cross 1)))
     (tr_tensor_tropical_basket_traj (:bool) tr_tensor_tropical_square_sides
        (\i. &1))
   ==> tr_tensor_diagonal_crossing_rule`,
  REWRITE_TAC[tr_tensor_tropical_tx; tr_tensor_diagonal_crossing_rule] THEN
  DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`A + 1`; `D * 2`]) THEN
  ANTS_TAC THENL [UNDISCH_TAC `0 < D` THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_tropical_run] THEN
  DISCH_THEN(X_CHOOSE_THEN `L:num` (X_CHOOSE_TAC `N1:num`)) THEN
  SUBGOAL_THEN
   `tr_tensor_tropical_exp_bound
      (tr_tensor_tropical_basket_traj (:bool) tr_tensor_tropical_square_sides (\i. &1))`
  MP_TAC THENL
   [MP_TAC(ISPECL [`tr_tensor_tropical_mode_mod`; `{0,1,2,3}`; `(:bool)`;
                   `tr_tensor_tropical_square_sides`; `\i:bool. &1`]
      TR_TENSOR_TROPICAL_BASKET_TRAJ_IN) THEN
    SIMP_TAC[TR_TENSOR_TROPICAL_SQUARE_SIDES; tr_tensor_tropical_traj_on; IN_ELIM_THM;
      tr_tensor_tropical_traj];
    ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_tropical_exp_bound] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:num` (X_CHOOSE_TAC `N2:num`)) THEN
  EXISTS_TAC `4 * (tr_tensor_tropical_round_cost {0,1,2,3} * (L + M + (A + 2)))` THEN
  EXISTS_TAC `N1 + N2 + 6 * D + 1` THEN
  X_GEN_TAC `w:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:num` o check (free_in `N1:num` o concl)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_tropical_play] THEN
  DISCH_THEN(MP_TAC o SPEC `tr_tensor_tropical_square_cross w`) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_TROPICAL_SQUARE_PAIR_ALLOWED; tr_tensor_tropical_square_cross;
                TR_TENSOR_TROPICAL_RAY_AT_N; TR_TENSOR_TROPICAL_SQUARE_PAIR_POW];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`tr_tensor_tropical_mode_mod`;
                 `tr_tensor_tropical_basket_traj (:bool) tr_tensor_tropical_square_sides
                    (\i. &1) w`;
                 `(A + 1) * w`; `A * w + 1`; `w DIV (D * 2)`; `w DIV (D * 2)`;
                 `L * (w:num)`; `(L + M + (A + 2)) * w`;
                 `FST (tr_tensor_tropical_square_cross w)`;
                 `SND (tr_tensor_tropical_square_cross w)`]
    TR_TENSOR_TROPICAL_SIM_MONO) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN
  ANTS_TAC THENL [UNDISCH_TAC `N1 + N2 + 6 * D + 1 <= w` THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_tropical_sim] THEN
  DISCH_THEN(X_CHOOSE_THEN `J0:idx->bool`
    (X_CHOOSE_THEN `G:idx->idx->complex` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!i. i IN J0
        ==> ?FF t. (!p. tr_tensor_diagonal_crossing_term w (t p) /\
                        tr_tensor_diagonal_crossing_term_small w (t p)
                          (4 * (tr_tensor_tropical_round_cost {0,1,2,3} * (L + M + (A + 2))))) /\
                   (!x. x IN tr_tensor_layout_fmt (FST (tr_tensor_tropical_square_cross w))
                        ==> tr_tensor_tropical_close tr_tensor_tropical_mode_mod
                              ((L + M + (A + 2)) * w) ((G:idx->idx->complex) i x) (FF x)) /\
                   (!x1 x2 x3 x4.
                      x1 < 2 EXP w /\ x2 < 2 EXP w /\ x3 < 2 EXP w /\ x4 < 2 EXP w
                      ==> Re (FF (tr_tensor_tropical_crossing_point x1 x2 x3 x4)) =
                          sum {p | p < 8}
                            (\p. tr_tensor_tropical_crossing_amount (t p) x1 x2 x3 x4))`
  MP_TAC THENL
   [X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
    MATCH_MP_TAC TR_TENSOR_TROPICAL_CROSSING_TABLES_OF_PIECE THEN
    ASM_SIMP_TAC[ETA_AX] THEN ASM_SMT_TAC[TR_TENSOR_TROPICAL_OBJ_BOUNDED_MONO];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `FF:idx->idx->complex`
    (X_CHOOSE_THEN `t:idx->num->tr_tensor_diagonal_crossing_term` ASSUME_TAC)) THEN
  MP_TAC(ISPEC `(J0:idx->bool) CROSS {p:num | p < 8}` TR_TENSOR_TROPICAL_CROSSING_REINDEX) THEN
  ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LT] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:num->idx#num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `CARD ((J0:idx->bool) CROSS {p:num | p < 8})` THEN
  EXISTS_TAC `\j. (t:idx->num->tr_tensor_diagonal_crossing_term)
                    (FST ((f:num->idx#num) j)) (SND (f j))` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[CARD_CROSS; FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
    TRANS_TAC LE_TRANS `2 EXP (w DIV (D * 2)) * 2 EXP 3` THEN CONJ_TAC THENL
     [CONV_TAC(RAND_CONV(RAND_CONV NUM_REDUCE_CONV)) THEN ASM_REWRITE_TAC[LE_MULT_RCANCEL];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM EXP_ADD; LE_EXP; ARITH_EQ] THEN
    ASM_SMT_TAC[LE_RDIV_EQ];
    ASM_SMT_TAC[IN_CROSS_FST_SND];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_crossing_label; IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_TROPICAL_CROSSING_POINT_IN) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `tr_tensor_tropical_close tr_tensor_tropical_mode_mod (A * w)
      (SND (tr_tensor_tropical_square_cross w) (tr_tensor_tropical_crossing_point x1 x2 x3 x4))
      (vsum J0 (\i. (FF:idx->idx->complex) i (tr_tensor_tropical_crossing_point x1 x2 x3 x4)))`
  MP_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_TROPICAL_CLOSE_TRANS THEN
    EXISTS_TAC `vsum J0 (\i. (G:idx->idx->complex) i (tr_tensor_tropical_crossing_point x1 x2 x3 x4))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      MATCH_MP_TAC TR_TENSOR_TROPICAL_CLOSE_SUM THEN EXISTS_TAC `w DIV (D * 2)` THEN
      ASM_SMT_TAC[TR_TENSOR_TROPICAL_CLOSE_MONO; DIV_LE]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP TR_TENSOR_TROPICAL_CROSSING_CLOSE_REAL) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `z:int` THEN
  REWRITE_TAC[TR_TENSOR_TROPICAL_CROSSING_CROSS_VAL] THEN
  MATCH_MP_TAC(REAL_ARITH `a = b ==> abs (c - a - d) <= e ==> abs (c - b - d) <= e`) THEN
  TRANS_TAC EQ_TRANS
   `sum (J0:idx->bool) (\i. sum {p:num | p < 8}
      (\p. tr_tensor_tropical_crossing_amount ((t:idx->num->tr_tensor_diagonal_crossing_term) i p)
             x1 x2 x3 x4))` THEN
  CONJ_TAC THENL [ASM_SMT_TAC[RE_VSUM; SUM_EQ]; ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`J0:idx->bool`; `{p:num | p < 8}`;
    `\i p. tr_tensor_tropical_crossing_amount ((t:idx->num->tr_tensor_diagonal_crossing_term) i p)
             x1 x2 x3 x4`] TR_TENSOR_TROPICAL_CROSSING_SUM_CROSS)) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; tr_tensor_tropical_crossing_amount]);;
