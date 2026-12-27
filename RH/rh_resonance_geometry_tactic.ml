(* ========================================================================= *)
(* Estimates with pulse parameters: the ingredients for explicit arithmetic  *)
(* with the derived parameters.                                              *)
(*  - rh_resonance_pulse_defs: the list of the definitions of the derived    *)
(*    parameters rh_resonance_params_chi, _t, _u, _g, _wf, _w, _eta, _c,     *)
(*    _sigma, _zeta, _w0, _kappa (RH/rh_resonance_params.ml);                *)
(*  - RH_RESONANCE_GEOMETRY_TACTIC_BOUNDS: the parameter bounds (five        *)
(*    inequalities for q, rh_resonance_params_k p and                        *)
(*    rh_resonance_params_b p);                                              *)
(*  - RH_RESONANCE_PULSE_BOUND_TAC: assumes the bounds for the parameters p  *)
(*    of q (from the hypothesis rh_resonance_params q p, which must be an    *)
(*    assumption) and unfolds the derived parameters in the goal.            *)
(*                                                                           *)
(* Priority: prioritize_real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_resonance_params.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_resonance_pulse_defs =
  [rh_resonance_params_chi; rh_resonance_params_t; rh_resonance_params_u;
   rh_resonance_params_g; rh_resonance_params_wf; rh_resonance_params_w;
   rh_resonance_params_eta; rh_resonance_params_c; rh_resonance_params_sigma;
   rh_resonance_params_zeta; rh_resonance_params_w0;
   rh_resonance_params_kappa];;

let RH_RESONANCE_GEOMETRY_TACTIC_BOUNDS = prove
 (`!q p. rh_resonance_params q p
         ==> &10 pow 4 <= rh_resonance_params_b p /\
             2 <= q /\
             2 <= rh_resonance_params_k p /\
             &(rh_resonance_params_k p) <= rh_resonance_params_b p /\
             &100 * &q <= rh_resonance_params_b p`,
  REWRITE_TAC[rh_resonance_params] THEN MESON_TAC[]);;

let RH_RESONANCE_PULSE_BOUND_TAC (q:term) (p:term) =
  FIRST_ASSUM(fun th ->
    if concl th = list_mk_comb(`rh_resonance_params`,[q;p])
    then STRIP_ASSUME_TAC(MATCH_MP RH_RESONANCE_GEOMETRY_TACTIC_BOUNDS th)
    else NO_TAC) THEN
  REWRITE_TAC rh_resonance_pulse_defs;;
