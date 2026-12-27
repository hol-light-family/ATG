(* ========================================================================= *)
(* Coverage of a mask profile by tag certificates (rh_local_data_tag_cover)  *)
(* and the envelope comparison law for two mask families on the same         *)
(* signals (the envelope law).                                               *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_exchange_defs.ml, RH/rh_pressure_mask_defs.ml,   *)
(* RH/rh_pressure_tag_defs.ml).                                              *)
(*  - The witnesses of rh_local_data_tag_cover r p D TT z f g are indexed by *)
(*    a finite set As of numbers (any finite set is in bijection with one).  *)
(*  - No proposition names the envelope law: it is the statement of the      *)
(*    theorem RH_LOCAL_DATA_ENVELOPE (RH/rh_pressure_exchange_envelope.ml),  *)
(*    polymorphic in the coefficient and field types A, B of r:A ring and    *)
(*    k:B ring; the two mask families plus and minus are indexed by a finite *)
(*    set As of idx, the masks are valid, the signals typed. The profile of  *)
(*    plus i at zero is rh_pl_fun (rh_mask_profile (plus i)) (vec 0); the    *)
(*    weight of the normalized pressures is ring_1 (rh_bose_weights k TT).   *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_exchange_defs.ml";;
needs "RH/rh_pressure_mask_defs.ml";;
needs "RH/rh_pressure_tag_defs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_local_data_tag_cover = new_definition
 `rh_local_data_tag_cover (r:A ring) (p:num) (D:(A,B)rh_local_data)
     (TT:(A)rh_bose) (z:idx->(idx->num)->A) (f:pl) (g:pl) <=>
    ?As:num->bool. FINITE As /\
      ?(n:num->num) (l:num->pl) (delta:num->real).
        (!a. a IN As
             ==> n a <= p /\ rh_bose_tag r TT p (n a) z (l a) /\ &0 < delta a) /\
        (!P. max (&0) (rh_pl_fun g P) < rh_pl_fun f P
             ==> ?a. a IN As /\
                     rh_pl_fun f P <=
                     max (&0) (rh_pl_fun g P) + &(n a) * rh_local_data_beta p D /\
                     rh_pl_fun f P + delta a <= rh_pl_fun (l a) P)`;;
