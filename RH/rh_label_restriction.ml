(* ========================================================================= *)
(* Context prices under field restriction. The cost of a view under the      *)
(* restriction of a price along a field embedding i is the cost of the       *)
(* tensor i o T (RH_PRICE_RESTRICT_COST), and central prices are unchanged   *)
(* (RH_PRICE_RESTRICT_CENTER); RH_COLD_PRICE_RESTRICT_CENTER is the form of  *)
(* the latter for cold prices.                                               *)
(*                                                                           *)
(* Encoding (conventions of Tensor/rh_price_restrict.ml and                  *)
(* Tensor/rh_price_view_cost.ml).                                            *)
(* - The restriction of a price along i, cold or not, is                     *)
(*   rh_price_restrict P i (one value function, as in                        *)
(*   Tensor/rh_price_restrict.ml). The two fields are rings k:B ring and     *)
(*   a:A ring, the embedding is i:B->A with ring_homomorphism (k,a) i. The   *)
(*   identities only use that i is a ring homomorphism: no price hypothesis  *)
(*   is needed.                                                              *)
(* - The carrier of the view is finite (FINITE (rh_view_carrier V)); the     *)
(*   tensor T is TT:idx->B, with values in ring_carrier k on the carrier;    *)
(*   i o T is \x. i (TT x).                                                  *)
(* - RH_PRICE_RESTRICT_CENTER is for sites real^N; the cold form is the      *)
(*   same statement at the plane real^2.                                     *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 4 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Tensor/rh_price_view_cost.ml";;
needs "Tensor/rh_price_restrict.ml";;
needs "Tensor/rh_price_view_push.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_PRICE_RESTRICT_COST = prove
 (`!(a:A ring) (k:B ring) (P:flex_price) (i:B->A)
    (V:(S)view) (TT:idx->B).
        ring_homomorphism (k,a) i /\ FINITE (rh_view_carrier V) /\
        (!x. x IN rh_view_carrier V ==> TT x IN ring_carrier k)
        ==> rh_price_cost k (rh_price_restrict P i) V TT =
            rh_price_cost a P V (\x. i (TT x))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_price_cost; RH_PRICE_RESTRICT_VAL] THEN ASM_SMT_TAC[FUN_EQ_THM;
    RH_VIEW_EXPAND_HOM]);;

let RH_PRICE_RESTRICT_CENTER = prove
 (`!(a:A ring) (k:B ring) (P:(real^N)layout->(idx->A)->real option) (i:B->A)
    (V:(real^N)view).
        ring_homomorphism (k,a) i /\ FINITE (rh_view_carrier V)
        ==> rh_price_center k (rh_price_restrict P i) V =
            rh_price_center a P V`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_price_center] THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[RH_PRICE_RESTRICT_COST; RH_VIEW_REL_CENTER; RING_1] THEN
  ASM_SMT_TAC[FUN_EQ_THM; RING_HOMOMORPHISM_1]);;

let RH_COLD_PRICE_RESTRICT_CENTER = prove
 (`!(a:A ring) (k:B ring) (P:plane_price) (i:B->A)
    (V:(real^2)view).
        ring_homomorphism (k,a) i /\ FINITE (rh_view_carrier V)
        ==> rh_price_center k (rh_price_restrict P i) V =
            rh_price_center a P V`,
  MATCH_ACCEPT_TAC RH_PRICE_RESTRICT_CENTER);;
