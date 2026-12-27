(* ========================================================================= *)
(* A price comparison on ordinary tensors over the common source             *)
(* coefficient ring lifts to the (infinite) arrays of a Bose system: the     *)
(* sector cost is a price of the image of an ordinary tensor                 *)
(* (RH_BOSE_SECTOR_COST), hence pressure dominance                           *)
(* (RH_BOSE_PRESS_LE_WITH_WEIGHT, RH_BOSE_PRESS_LE).                         *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_bose_coeff.ml, RH/rh_pressure_sector_rate.ml,    *)
(* Tensor/rh_price_view_push.ml).                                            *)
(*  - The two pricings are pr and qr over the fields k:B ring and k':C ring  *)
(*    with the same coefficient ring r:A ring. The layout of a view V and    *)
(*    the expansion of TT by V are rh_view_layout V and                      *)
(*    rh_view_expand r V TT; the image of a tensor x under the map of pr is  *)
(*    \y. rh_pricing_map pr (x y).                                           *)
(*  - The hypothesis of the price comparison quantifies over all layouts on  *)
(*    the plane with tensors in the carrier of r on the format.              *)
(*  - The weight 1 of RH_BOSE_PRESS_LE is ring_1 (rh_bose_weights k TT);     *)
(*    the image of a weight is rh_bose_weight_map.                           *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_bose_coeff.ml";;
needs "RH/rh_pressure_sector_rate.ml";;
needs "Tensor/rh_price_view_push.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_BOSE_SECTOR_COST = prove
 (`!(r:A ring) (k:B ring) TT pr t w n d.
        rh_bose r TT /\ rh_pricing r k pr /\
        FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        w IN ring_carrier (rh_bose_weights r TT) /\
        d IN rh_graded_degs (rh_bose_x TT) (rh_bose_i TT)
        ==> rh_graded_cost k
              (rh_bose_graded k (rh_bose_map TT (rh_pricing_map pr)) t
                 (rh_bose_weight_map (rh_bose_l TT) (rh_pricing_map pr) w))
              (rh_pricing_price pr) n d =
            rh_pricing_price pr
              (rh_view_layout
                 (rh_graded_sector_view (rh_bose_graded r TT t w) n d))
              (\y. rh_pricing_map pr
                     (rh_view_expand r
                        (rh_graded_sector_view (rh_bose_graded r TT t w) n d)
                        (rh_graded_sector r (rh_bose_graded r TT t w) n d) y))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (r:A ring,k:B ring) (rh_pricing_map pr)`
  ASSUME_TAC THENL [ASM_SMT_TAC[rh_pricing]; ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_graded_sector_view
      (rh_bose_graded (k:B ring) (rh_bose_map (TT:(A)rh_bose) (rh_pricing_map pr)) t
         (rh_bose_weight_map (rh_bose_l TT) (rh_pricing_map pr) w)) n d =
    rh_graded_sector_view (rh_bose_graded (r:A ring) TT t w) n d`
  ASSUME_TAC THENL
   [REWRITE_TAC[rh_graded_sector_view; rh_graded_degree_view; rh_bose_graded;
                rh_bose_map; rh_graded_label; rh_graded_x; rh_graded_row;
                rh_graded_i; rh_graded_tap; rh_bose_label; rh_bose_x;
                rh_bose_row; rh_bose_i; rh_bose_loc];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE (rh_view_carrier
      (rh_graded_sector_view (rh_bose_graded (r:A ring) TT t w) n d))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_GRADED_SECTOR_VIEW_FINITE; rh_graded_l; rh_bose_graded;
     rh_graded_label; rh_graded_x; rh_graded_i; rh_graded_degrees; rh_bose_l; rh_bose];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[rh_graded_cost] THEN
  TRANS_TAC EQ_TRANS `rh_price_cost (k:B ring) (rh_pricing_price pr)
    (rh_graded_sector_view (rh_bose_graded (r:A ring) TT t w) n d) (\z. rh_pricing_map
    pr (rh_graded_sector r (rh_bose_graded r TT t w) n d z))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_PRICE_VIEW_API_COST_CONGR THEN
    X_GEN_TAC `z:idx` THEN DISCH_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC RH_GRADED_SECTOR_MAP THEN
    ASM_REWRITE_TAC[RH_BOSE_DOM_GRADED_PROJ; RH_BOSE_DOM_MAP_PROJ;
                    rh_graded_degrees; rh_graded_l] THEN
    REPEAT CONJ_TAC THEN
    FIRST [ASM_MESON_TAC[rh_bose];
           REWRITE_TAC[RH_BOSE_GRADED_COEFF; poly_mul; RING_SUM] THEN NO_TAC;
           ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_HOMOMORPHISM_1;
                         RING_HOMOMORPHISM_MUL];
           REWRITE_TAC[GSYM rh_bose_l] THEN REPEAT STRIP_TAC THEN
           MATCH_MP_TAC RH_BOSE_GRADED_MAP_COEFF THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[rh_price_cost] THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:idx` THEN
    MATCH_MP_TAC RH_VIEW_EXPAND_HOM THEN ASM_REWRITE_TAC[rh_graded_sector;
      RING_PRODUCT]]);;

let RH_BOSE_PRESS_LE_WITH_WEIGHT = prove
 (`!(r:A ring) (k:B ring) (k':C ring) TT pr qr t w.
        rh_bose r TT /\ rh_pricing r k pr /\ rh_pricing r k' qr /\
        FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        w IN ring_carrier (rh_bose_weights r TT) /\
        (!(L:(real^2)layout) x.
            (!y. y IN tr_tensor_layout_fmt L ==> x y IN ring_carrier r)
            ==> rh_bot_le (rh_pricing_price pr L (\y. rh_pricing_map pr (x y)))
                          (rh_pricing_price qr L (\y. rh_pricing_map qr (x y))))
        ==> lib_ereal_le
              (rh_bose_press k TT pr t
                 (rh_bose_weight_map (rh_bose_l TT) (rh_pricing_map pr) w))
              (rh_bose_press k' TT qr t
                 (rh_bose_weight_map (rh_bose_l TT) (rh_pricing_map qr) w))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_bose_press] THEN
  MATCH_MP_TAC RH_GRADED_PRESSURE_LE_OF_COST_LE THEN
  MAP_EVERY EXISTS_TAC [`rh_pricing_v (pr:pricing)`;
    `rh_pricing_v (qr:(C->real)#(((real^2)layout->(idx->C)->real option)#(A->C)))`] THEN
  REWRITE_TAC[RH_BOSE_DOM_GRADED_PROJ; RH_BOSE_DOM_MAP_PROJ; rh_graded_degrees] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[rh_pricing];
    ASM_SMT_TAC[rh_pricing];
    ASM_SMT_TAC[RH_BOSE_GRADED; RH_BOSE_DOM_MAP_PROJ; RH_BOSE_MAP; rh_pricing];
    ASM_SMT_TAC[RH_BOSE_GRADED; RH_BOSE_DOM_MAP_PROJ; RH_BOSE_MAP; rh_pricing];
    REWRITE_TAC[rh_bose_graded; rh_graded_score; rh_bose_score; rh_bose_map;
                rh_bose_i; rh_bose_x; rh_bose_loc; rh_bose_row];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_BOSE_SECTOR_COST; RH_PRICE_VIEW_RESTRICTIONS_EXPAND_IN]);;

let RH_BOSE_PRESS_LE = prove
 (`!(r:A ring) (k:B ring) (k':C ring) TT pr qr t.
        rh_bose r TT /\ rh_pricing r k pr /\ rh_pricing r k' qr /\
        FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        (!(L:(real^2)layout) x.
            (!y. y IN tr_tensor_layout_fmt L ==> x y IN ring_carrier r)
            ==> rh_bot_le (rh_pricing_price pr L (\y. rh_pricing_map pr (x y)))
                          (rh_pricing_price qr L (\y. rh_pricing_map qr (x y))))
        ==> lib_ereal_le
              (rh_bose_press k TT pr t (ring_1 (rh_bose_weights k TT)))
              (rh_bose_press k' TT qr t (ring_1 (rh_bose_weights k' TT)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_1 (rh_bose_weights (k:B ring) (TT:(A)rh_bose)) =
    rh_bose_weight_map (rh_bose_l TT)
      (rh_pricing_map (pr:pricing))
      (ring_1 (rh_bose_weights (r:A ring) TT)) /\
    ring_1 (rh_bose_weights (k':C ring) (TT:(A)rh_bose)) =
    rh_bose_weight_map (rh_bose_l TT)
      (rh_pricing_map (qr:(C->real)#(((real^2)layout->(idx->C)->real option)#(A->C))))
      (ring_1 (rh_bose_weights (r:A ring) TT))`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[rh_bose_weights] THEN CONJ_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN ASM_SMT_TAC[RH_BOSE_WEIGHT_MAP; rh_pricing];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_BOSE_PRESS_LE_WITH_WEIGHT; RING_1]);;
