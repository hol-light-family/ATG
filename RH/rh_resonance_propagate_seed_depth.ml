(* ========================================================================= *)
(* Depth lower bounds during pulse propagation: cell holdings reflected in a *)
(* depth model (rh_probes_depth_supports), the depth target on the pulse     *)
(* input (rh_resonance_params_seed_base) and at the nodes of degree i        *)
(* (rh_resonance_params_seed_dep).                                           *)
(*                                                                           *)
(*   rh_probes_depth_supports q iota has V     the model supports the view V *)
(*   rh_resonance_params_seed_base q p P       the depth target on the input *)
(*   rh_resonance_params_seed_dep q p i P      the depth target at degree i  *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - A depth model is the data (r, iota, has) of the polymorphic predicate   *)
(*   rh_probes_depth q Es r iota has of RH/rh_reflection_probes_depth.ml     *)
(*   (r:A ring, iota:(idx->int)->A, has:A->(real^2->real)->bool).            *)
(*   rh_probes_depth_supports takes iota, has (the ring r is not needed)     *)
(*   and a view V:(real^2)view whose carrier is the label set (Es in         *)
(*   rh_probes_depth); it does not assume the validity of the model          *)
(*   (rh_probes_depth is a separate hypothesis where it is needed). The      *)
(*   signals x are the elements of the carrier of                            *)
(*   rh_probes_signal_ring q (rh_view_carrier V).                            *)
(* - Cells are sets K with rh_cell K; the support of K as a depth bound is   *)
(*   the function rh_pl_fun (rh_cell_support K); holding on a cell is        *)
(*   rh_view_holds_on (RH/rh_label_holds.ml), at the center                  *)
(*   rh_view_center V.                                                       *)
(* - The parameters are p:num#real (RH/rh_resonance_params.ml); eta and c    *)
(*   are rh_resonance_params_eta p, rh_resonance_params_c p, and psi is      *)
(*   rh_resonance_params_psi q p (RH/rh_resonance_tangent_psi.ml), so q is   *)
(*   explicit; the horizontal coordinate of P is P$1, and q and i enter as   *)
(*   &q and &i (division by &0 is 0).                                        *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_resonance_tangent_psi.ml";;
needs "RH/rh_reflection_probes_depth.ml";;
needs "RH/rh_price_geometry_cell.ml";;
needs "RH/rh_label_holds.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_probes_depth_supports = new_definition
 `rh_probes_depth_supports (q:num) (iota:(idx->int)->A)
                           (has:A->(real^2->real)->bool) (V:(real^2)view) <=>
    !(K:real^2->bool) (x:idx->int).
        rh_cell K /\
        x IN ring_carrier (rh_probes_signal_ring q (rh_view_carrier V)) /\
        rh_view_holds_on (rh_view_center V) K x
        ==> has (iota x) (rh_pl_fun (rh_cell_support K))`;;

let rh_resonance_params_seed_base = new_definition
 `rh_resonance_params_seed_base (q:num) (p:num#real) (P:real^2) =
    if &1 + rh_resonance_params_eta p / &4 <= P$1 /\
       P$1 <= &q - rh_resonance_params_eta p / &4
    then rh_resonance_params_c p * rh_resonance_params_psi q p (P$1)
    else &0`;;

let rh_resonance_params_seed_dep = new_definition
 `rh_resonance_params_seed_dep (q:num) (p:num#real) (i:num) (P:real^2) =
    if &1 + rh_resonance_params_eta p / &2 <= P$1 / &i /\
       P$1 / &i <= &q - rh_resonance_params_eta p / &2
    then rh_resonance_params_c p * &i *
         rh_resonance_params_psi q p (P$1 / &i)
    else &0`;;
