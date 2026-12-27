(* ========================================================================= *)
(* The price of a profile read. The normalized cost of reading a signal on   *)
(* a profile in a centered context is the infimum of the mask costs over     *)
(* all representing families of site sets (a single value for nonempty       *)
(* finite label sets, by the finite read law, RH_FINITE_READ of              *)
(* RH/rh_read_cost_bounds.ml); a signal is valid (known) on a profile when   *)
(* this cost vanishes in every extension of the context.                     *)
(*                                                                           *)
(*   rh_cold_price_read_cost k P g V x f    the cost of reading x on f in V  *)
(*   rh_cold_price_valid k P g V x f        x is valid on f in V             *)
(*                                                                           *)
(* Encoding (conventions of RH/rh_label_read.ml and RH/rh_read_mask.ml).     *)
(* - The cold price enters through its value function P (with the field      *)
(*   k:A ring), as for rh_price_mask_cost; the definitions are total in P    *)
(*   (the theorems assume rh_cold_price k P).                                *)
(* - rh_cold_price_read_cost: the families of site sets are indexed by the   *)
(*   finite nonempty sets J:num->bool (every finite nonempty set is in       *)
(*   bijection with one, and the mask cost is invariant under reindexing),   *)
(*   with FINITE (s i) on J. The infimum is made explicit: the HOL inf of    *)
(*   the set of costs when it is nonempty and bounded below, and 0           *)
(*   otherwise.                                                              *)
(* - rh_cold_price_valid: the extensions of the context are the views W      *)
(*   with a FINITE nonempty carrier and the maps j:idx->idx with             *)
(*   rh_view_le (rh_view_comap (rh_view_carrier W) V j) (rh_view_center W);  *)
(*   the signal on W is \e. x (j e).                                         *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_read_mask.ml";;
needs "RH/rh_label_read.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_cold_price_read_cost = new_definition
 `rh_cold_price_read_cost (k:A ring)
                          (P:plane_price)
                          (g:idx group) (V:(real^2)view) (x:idx->idx)
                          (f:rh_profile) =
    let S = {r | ?(J:num->bool) (s:num->real^2->bool).
                    FINITE J /\ ~(J = {}) /\ (!i. i IN J ==> FINITE (s i)) /\
                    rh_profile_mask J s = f /\
                    rh_price_mask_cost k P J g V x s = r} in
    if ~(S = {}) /\ (?b. !r. r IN S ==> b <= r) then inf S else &0`;;

let rh_cold_price_valid = new_definition
 `rh_cold_price_valid (k:A ring) (P:plane_price)
                      (g:idx group) (V:(real^2)view) (x:idx->idx)
                      (f:rh_profile) <=>
    !(W:(real^2)view) (j:idx->idx).
        FINITE (rh_view_carrier W) /\ ~(rh_view_carrier W = {}) /\
        rh_view_le (rh_view_comap (rh_view_carrier W) V j) (rh_view_center W)
        ==> rh_cold_price_read_cost k P g W (\e. x (j e)) f = &0`;;
