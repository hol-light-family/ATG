(* ========================================================================= *)
(* The principle of phase reduction along a certificate: integral weights    *)
(* (at all admissible hot prices) and good weights (the hot-cold balance     *)
(* survives embeddings and integral factors). The phase law itself, a good   *)
(* weight times the phase of a certified signal times a tapped test signal   *)
(* is good, has no constant: it is the theorem RH_LOCAL_DATA_PHASE_LAW of    *)
(* RH/rh_pressure_tag_proof.ml.                                              *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_exchange_defs.ml, RH/rh_pressure_tag_defs.ml,    *)
(* RH/rh_pressure_tag_integral.ml).                                          *)
(*  - rh_local_data_integral r k p D Ls w, for the label set Ls: every w l   *)
(*    with l in Ls is an integral series, rh_integral_series                 *)
(*    (rh_pricing_v P), at all admissible t, P, H                            *)
(*    (rh_local_data_admissible r k p D t P H).                              *)
(*  - rh_local_data_good r k p D TT w quantifies over valid systems UU with  *)
(*    finitely many rows, embeddings e and integral weights u in             *)
(*    rh_bose_weights k UU; the product of the renamed weight                *)
(*    rh_bose_weight_rename k (rh_bose_l TT) e w and u is the product in     *)
(*    that weight ring.                                                      *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_exchange_defs.ml";;
needs "RH/rh_pressure_tag_defs.ml";;
needs "RH/rh_pressure_tag_integral.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_local_data_integral = new_definition
 `rh_local_data_integral (r:A ring) (k:B ring) (p:num) (D:(A,B)rh_local_data)
     (Ls:idx->bool) (w:idx->(idx->num)->B) <=>
    !t P H. rh_local_data_admissible r k p D t P H
            ==> !l. l IN Ls ==> rh_integral_series (rh_pricing_v P) (w l)`;;

let rh_local_data_good = new_definition
 `rh_local_data_good (r:A ring) (k:B ring) (p:num) (D:(A,B)rh_local_data)
     (TT:(A)rh_bose) (w:idx->(idx->num)->B) <=>
    !UU e u. rh_bose r UU /\ FINITE (rh_bose_x UU) /\
             rh_bose_embeds r TT UU e /\
             u IN ring_carrier (rh_bose_weights k UU) /\
             rh_local_data_integral r k p D (rh_bose_l UU) u
             ==> rh_local_data_balanced r k p D UU
                   (ring_mul (rh_bose_weights k UU)
                      (rh_bose_weight_rename k (rh_bose_l TT) e w) u)`;;
