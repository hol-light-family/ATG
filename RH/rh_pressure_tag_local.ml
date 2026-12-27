(* ========================================================================= *)
(* Admissible pairs of pricings (a hot pricing and a cold pricing, compared  *)
(* at a scale t) for local data, and the phase weight of a signal.           *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_tag_data.ml, RH/rh_pressure_bose_pricing.ml).    *)
(*  - The coefficient ring is r:A ring and the field is k:B ring, as in      *)
(*    the local data (A,B)rh_local_data; pricings from r to k are triples    *)
(*    (v,price,map) with rh_pricing r k.                                     *)
(*  - Admissible pairs: rh_local_data_admissible r k p D t P H. Its first    *)
(*    conjuncts are the typing (D valid local data, P and H valid            *)
(*    pricings), then the conditions: the maps of P and H are                *)
(*    rh_local_data_phi D on the carrier of r; the absolute value of H is    *)
(*    rh_triv_av k on the carrier of k; the absolute value of P is taken at  *)
(*    ring_of_num k p; the bound quantifies over all layouts L on the plane  *)
(*    and tensors x with values in the carrier on the format, of absolute    *)
(*    value at most 1; the order of the prices is rh_bot_le.                 *)
(*  - The phase weight is rh_local_data_phase k Ls D n x, for the label set  *)
(*    Ls: at each label the univariate substitution rh_powser_subst          *)
(*    (RH/rh_pressure_tag_exp.ml) of the image of the signal under           *)
(*    rh_local_data_phi D (rh_signal_map) into the series                    *)
(*    rh_local_data_exp k D n; RESTRICTION Ls as for all weights.            *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_bose_pricing.ml";;
needs "RH/rh_pressure_bose_signal.ml";;
needs "RH/rh_pressure_bose_weight.ml";;
needs "RH/rh_pressure_tag_data.ml";;
needs "RH/rh_pressure_tag_exp.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_local_data_admissible = new_definition
 `rh_local_data_admissible (r:A ring) (k:B ring) (p:num)
     (D:(A,B)rh_local_data) (t:real)
     (P:pricing)
     (H:pricing) <=>
    rh_local_data_valid r k p D /\ rh_pricing r k P /\ rh_pricing r k H /\
    &0 < t /\
    (!x. x IN ring_carrier r ==> rh_pricing_map P x = rh_local_data_phi D x) /\
    (!x. x IN ring_carrier r ==> rh_pricing_map H x = rh_local_data_phi D x) /\
    (!x. x IN ring_carrier k ==> rh_pricing_v H x = rh_triv_av k x) /\
    log (rh_pricing_v P (ring_of_num k p)) =
      --(rh_local_data_c D * log (&p)) / t /\
    (!(L:(real^2)layout) x.
        (!i. i IN tr_tensor_layout_fmt L
             ==> x i IN ring_carrier k /\ rh_pricing_v P (x i) <= &1)
        ==> rh_bot_le (rh_pricing_price P L x) (rh_pricing_price H L x))`;;

let rh_local_data_phase = new_definition
 `rh_local_data_phase (k:B ring) (Ls:idx->bool) (D:(A,B)rh_local_data)
                      (n:num) (x:idx->(idx->num)->A) =
    RESTRICTION Ls
      (\l. rh_powser_subst k (rh_signal_map Ls (rh_local_data_phi D) x l)
                           (rh_local_data_exp k D n))`;;
