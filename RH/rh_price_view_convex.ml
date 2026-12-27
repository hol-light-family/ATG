(* ========================================================================= *)
(* Convexity in the site placement with views. For a plane price the cost    *)
(* of a view mapped to the plane is convex in the site map                   *)
(* (RH_PRICE_CONVEX_ON_COST) and invariant under translations of the plane   *)
(* (RH_PRICE_COST_TRANSLATION).                                              *)
(*                                                                           *)
(* Encoding (conventions of Tensor/rh_price_view_api.ml, and                 *)
(* Tensor/rh_price_joint_convex.ml, RH/rh_price_view_move.ml).               *)
(* - A plane price is rh_plane_price k v P; the cost is                      *)
(*   rh_price_cost k P V TT; V is a view with FINITE (rh_view_carrier V),    *)
(*   and TT takes values in ring_carrier k on the carrier.                   *)
(* - Convexity of F on site maps f:S->real^2 is stated explicitly: for       *)
(*   a, b >= 0 with a + b = 1, F (\s. a % f s + b % g s) is at most a times  *)
(*   F f plus b times F g (the form used by RH/rh_label_convexity.ml);       *)
(*   there the cost is made real by rh_bot_unbot (&0).                       *)
(* - The translate by z of a view with sites in the plane is                 *)
(*   rh_view_map V (\x. x + z).                                              *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 4 theorems of this file are kept.    *)

type_invention_error := false;;
needs "RH/rh_price_view_move.ml";;
needs "Tensor/rh_price_joint_convex.ml";;
needs "Tensor/rh_price_soft.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_PRICE_CONVEX_ON_COST = prove
 (`!(k:A ring) v (P:plane_price) (V:(S)view) TT.
        rh_plane_price k v P /\ FINITE (rh_view_carrier V) /\
        (!x. x IN rh_view_carrier V ==> TT x IN ring_carrier k)
        ==> !(f:S->real^2) (g:S->real^2) a b.
              &0 <= a /\ &0 <= b /\ a + b = &1
              ==> rh_bot_unbot (&0)
                    (rh_price_cost k P (rh_view_map V (\s. a % f s + b % g s))
                       TT) <=
                  a * rh_bot_unbot (&0) (rh_price_cost k P (rh_view_map V f) TT) +
                  b * rh_bot_unbot (&0) (rh_price_cost k P (rh_view_map V g) TT)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RH_PRICE_VIEW_MOVE_COST_MAP_LEMMA) THEN
  ASM_SMT_TAC[rh_flex_price_real; RH_PRICE_CONVEX_ON_REAL;
    RH_PRICE_VIEW_RESTRICTIONS_EXPAND_IN]);;

let RH_PRICE_COST_TRANSLATION = prove
 (`!(k:A ring) v (P:plane_price) (V:(real^2)view)
    TT (z:real^2).
        rh_plane_price k v P /\ FINITE (rh_view_carrier V) /\
        (!x. x IN rh_view_carrier V ==> TT x IN ring_carrier k)
        ==> rh_price_cost k P (rh_view_map V (\x. x + z)) TT =
            rh_price_cost k P V TT`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RH_PRICE_VIEW_MOVE_COST_MAP_LEMMA) THEN
  ASM_SMT_TAC[rh_price_cost; RH_PRICE_VAL_TRANSLATION;
    RH_PRICE_VIEW_RESTRICTIONS_EXPAND_IN]);;
