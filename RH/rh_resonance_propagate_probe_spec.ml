(* ========================================================================= *)
(* The probe interface of propagation. Seeded: all main nodes (up to the     *)
(* target degree and within the height budget) reach the seed depth. Probe   *)
(* propagation: full precision for the scrambled input, horizontally         *)
(* dilated, and propagation of convex depth to all main nodes (the probe     *)
(* part of the propagation lemma of the ERH paper).                          *)
(*                                                                           *)
(*   rh_resonance_setup_seeded q p V n s iota has   the setup s is seeded    *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Setups and the derived closure are those of RH/rh_resonance_circuit.ml  *)
(*   with the ring integer_mod_ring q; the signals are num->idx->int on the  *)
(*   lanes and the labels of V.                                              *)
(* - A depth model is the data (r, iota, has) with                           *)
(*   rh_probes_depth q (rh_view_carrier V) r iota has                        *)
(*   (RH/rh_reflection_probes_depth.ml); rh_resonance_setup_seeded and       *)
(*   rh_probes_depth_supports use only iota and has. The signal of lane j of *)
(*   x as an element of the signal ring is                                   *)
(*   RESTRICTION (rh_view_carrier V) (x j), the representative of the lane   *)
(*   on the labels (as for the bands of RH/rh_reflection_probes_batch.ml);   *)
(*   that it has depth at least f is                                         *)
(*   has (iota (RESTRICTION (rh_view_carrier V) (x j))) f, for lanes j < n.  *)
(* - Probe propagation quantifies over depth models. No constant names it:   *)
(*   the conjunction of its two parts is the statement of the theorem        *)
(*   RH_RESONANCE_PROBE_PROPAGATION (RH/rh_resonance_propagate_probe.ml),    *)
(*   for every type A of the algebra (its binder aty:A->bool only carries    *)
(*   that type). The first part assumes prime q; the parameters are p with   *)
(*   rh_resonance_params q p. The dilated profile at P is the real           *)
(*   (rh_resonance_params_c p times &(rh_resonance_params_k p)) times        *)
(*   X (P$1 / &(rh_resonance_params_k p)).                                   *)
(* - The depth targets rh_resonance_params_seed_base and                     *)
(*   rh_resonance_params_seed_dep and the predicate rh_probes_depth_supports *)
(*   are those of RH/rh_resonance_propagate_seed_depth.ml.                   *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_resonance_propagate_seed_depth.ml";;
needs "RH/rh_resonance_circuit.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_resonance_setup_seeded = new_definition
 `rh_resonance_setup_seeded (q:num) (p:num#real) (V:(real^2)view) (n:num)
     (s:(int)rh_resonance_setup) (iota:(idx->int)->A)
     (has:A->(real^2->real)->bool) <=>
    !i h x. rh_resonance_derived (integer_mod_ring q) p V n s i h x /\
            i <= rh_resonance_params_k p /\ h <= 4 * rh_resonance_params_k p
            ==> !j. j < n
                    ==> has (iota (RESTRICTION (rh_view_carrier V) (x j)))
                            (rh_resonance_params_seed_dep q p i)`;;
