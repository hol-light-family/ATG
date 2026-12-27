(* ========================================================================= *)
(* The radial probe rules for finite tensors (the theorem on the probe rules *)
(* of the ERH paper, in the version of RH/rh_reflection_probes_api.ml):      *)
(* RH_PROBES_RULEBOOK. The tariff of RH/rh_reflection_probes_cost.ml         *)
(* extends to rules (compare and complete,                                   *)
(* RH/rh_reflection_probes_comparison_main.ml).                              *)
(*                                                                           *)
(* Encoding (RH/rh_reflection_probes_api.ml).                                *)
(* - RH_PROBES_RULEBOOK states the rules at the type of the depth algebras   *)
(*   of RH/rh_reflection_probes_model.ml: the polynomials over the signals   *)
(*   in the slots, ((idx->int)#(real^2->real)#pl#pl->num)->idx->int. The     *)
(*   rulebook cannot hold at every type of depth algebras: a depth model is  *)
(*   a nontrivial ring of characteristic q on the type, so the statement     *)
(*   fails at bool (q = 3).                                                  *)
(* - The proof combines RH_PROBES_EXISTS_TARIFF                              *)
(*   (RH/rh_reflection_probes_cost.ml) and RH_PROBES_TARIFF_EXTEND           *)
(*   (RH/rh_reflection_probes_comparison_main.ml).                           *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_reflection_probes_api.ml";;
needs "RH/rh_read_finite_read.ml";;
needs "RH/rh_pressure_mask_law.ml";;
needs "RH/rh_reflection_probes_cost.ml";;
needs "RH/rh_reflection_probes_comparison_main.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_PROBES_RULEBOOK = prove
 (`!q (J:plane_price_int) (Tv:(real^2)view).
        prime q /\ rh_cold_price (integer_mod_ring q) J /\
        FINITE (rh_view_carrier Tv) /\ ~(rh_view_carrier Tv = {})
        ==> ?(dr:(((idx->int)#pl)->bool)->
                 ((((idx->int)#(real^2->real)#pl#pl)->num)->idx->int) ring)
             (di:(((idx->int)#pl)->bool)->(idx->int)->
                 ((((idx->int)#(real^2->real)#pl#pl)->num)->idx->int))
             (dh:(((idx->int)#pl)->bool)->
                 ((((idx->int)#(real^2->real)#pl#pl)->num)->idx->int)->
                 (real^2->real)->bool)
             (cost:(((idx->int)#pl)->bool)->real).
                rh_probes_rules q J Tv dr di dh cost`,
  ASM_SMT_TAC[RH_PROBES_EXISTS_TARIFF; RH_PROBES_TARIFF_EXTEND]);;
