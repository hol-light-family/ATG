(* ========================================================================= *)
(* This file binds no name: it loads the first half of the bridge.           *)
(*                                                                           *)
(* Beal's conjecture, the bridge, first half: the explicit bounds of the     *)
(* application layer, from the global cyclic height inequality.              *)
(*                                                                           *)
(* The seven bounds are the three clauses of the theorem                     *)
(* BEAL_CYCLIC_RATIONAL_BOUNDS (Beal/beal_cyclic_rational.ml), the one of    *)
(* the theorem BEAL_CYCLIC_DEGREE_SIX_OF_GLOBAL                              *)
(* (Beal/beal_cyclic_degree_six_bound.ml), the two of the theorem            *)
(* BEAL_CYCLIC_DEGREE_TWELVE_OF_GLOBAL                                       *)
(* (Beal/beal_cyclic_degree_twelve_estimate.ml) and the statement of the     *)
(* theorem BEAL_TWOCUBES_BOUND_NORM (Beal/beal_cyclic_twocubes_height.ml).   *)
(* No theorem collects them: the application layer cites each of them        *)
(* where it uses it.                                                         *)
(*                                                                           *)
(* This file loads the whole first half of the bridge: a batch load of it    *)
(* checks every file Beal/beal_cyclic_*.ml of that half.                     *)
(* Loaded by Beal/beal_main.ml, the assembly of the conjecture.              *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_primitive_sum.ml";;
needs "Beal/beal_cyclic_bounds.ml";;
needs "Beal/beal_twocubes_data.ml";;
needs "Beal/beal_cyclic_jets.ml";;
needs "Beal/beal_cyclic_jets_valuation.ml";;
needs "Beal/beal_cyclic_jets_algebra.ml";;
needs "Beal/beal_cyclic_jets_cast.ml";;
needs "Beal/beal_cyclic_jets_peel.ml";;
needs "Beal/beal_cyclic_cover.ml";;
needs "Beal/beal_cyclic_shape.ml";;
needs "Beal/beal_cyclic_local.ml";;
needs "Beal/beal_cyclic_score.ml";;
needs "Beal/beal_cyclic_global.ml";;
needs "Beal/beal_cyclic_prime_sum.ml";;
needs "Beal/beal_cyclic_local_root.ml";;
needs "Beal/beal_cyclic_fiber_local.ml";;
needs "Beal/beal_cyclic_fiber_global.ml";;
needs "Beal/beal_cyclic_fiber_numbers.ml";;
needs "Beal/beal_cyclic_rational.ml";;
needs "Beal/beal_cyclic_degree_six_bound.ml";;
needs "Beal/beal_cyclic_degree_twelve_local.ml";;
needs "Beal/beal_cyclic_degree_twelve_bound.ml";;
needs "Beal/beal_cyclic_degree_twelve_estimate.ml";;
needs "Beal/beal_cyclic_twocubes_height.ml";;

prioritize_real();;
prioritize_num();;
