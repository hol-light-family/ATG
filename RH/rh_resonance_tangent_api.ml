(* ========================================================================= *)
(* The statement of the depth transfer. Whenever all main nodes have the     *)
(* seed depth provided by propagation, the difference between a pulse        *)
(* output and the scrambled input reaches the boosted depth.                 *)
(*                                                                           *)
(* The statement is that of the theorem RH_RESONANCE_DEPTH_TRANSFER          *)
(* (RH/rh_resonance_tangent_transfer.ml); no constant names it and this      *)
(* file binds no name: it loads the files that define the notions of that    *)
(* statement.                                                                *)
(*                                                                           *)
(* Encoding: as in RH/rh_resonance_propagate_probe_spec.ml. The statement    *)
(* quantifies over the depth models (r, iota, has) on the type A given by    *)
(* its binder (aty:A->bool), which its body does not name (the theorem is    *)
(* proved for all A). Its hypotheses include prime q, rh_resonance_params    *)
(* q p and rh_resonance_setup (integer_mod_ring q) p V n s. Its conclusion   *)
(* is has applied to iota of the representative on the labels of the lane    *)
(* difference, and rh_resonance_params_boost_dep q p                         *)
(* (RH/rh_resonance_tangent_target.ml), for lanes j < n. The pulse output    *)
(* is named out.                                                             *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_resonance_propagate_probe_spec.ml";;
needs "RH/rh_resonance_tangent_target.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;
