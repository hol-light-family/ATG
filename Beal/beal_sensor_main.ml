(* ========================================================================= *)
(* THE SENSOR FORMULA: the main theorem on sensor costs. For every protocol  *)
(* P of multiplexed sensors the raw cost of its rig is, to within eps for    *)
(* all sufficiently large spacings and uniformly in the laboratory, the      *)
(* baseline plus the protocol price minus the correction                     *)
(* (beal_wp_mux_formula), and the protocol price is bounded uniformly in     *)
(* the scaled model (beal_wp_mux_bounded).                                   *)
(*                                                                           *)
(* The theorem is BEAL_WP_SENSOR_FORMULA; the two predicates                 *)
(* beal_wp_mux_formula, beal_wp_mux_bounded are those of                     *)
(* Beal/beal_sensor_formula.ml.                                              *)
(*                                                                           *)
(* Encoding (the header of Beal/beal_sensor_formula.ml).                     *)
(* - The sensor formula speaks of all number fields, all finite nonempty     *)
(*   environments, all finite index sets J and D, all N and all protocols.   *)
(*   A closed proposition that quantifies over all types is not a HOL        *)
(*   constant: the sensor formula has no constant, it is THIS THEOREM, in    *)
(*   the form                                                                *)
(*     number_field k /\ FINITE (beal_cone_env_carrier A) /\                 *)
(*     ~(beal_cone_env_carrier A = {}) /\ FINITE J /\ FINITE D /\            *)
(*     beal_wp_mux k A J D N P                                               *)
(*     ==> beal_wp_mux_formula (:A) (:B) (:I) k A J D N P /\                 *)
(*         beal_wp_mux_bounded (:B) (:I) k A J D N P                         *)
(*   The theorem is polymorphic in the type K of the field, in the type A of *)
(*   the algebraically closed fields F of the sensors and in the types B, I  *)
(*   of the scaled models (the phantom arguments of the two predicates): a   *)
(*   user fixes them by INST_TYPE before ISPECL, or uses MATCH_MP.           *)
(* - The number field is k:K ring with number_field k; the environment is    *)
(*   A:beal_env with a finite nonempty carrier; J, D are finite sets of      *)
(*   idx; a protocol is P with beal_wp_mux k A J D N P.                      *)
(* HOW A FILE ABOVE USES THE SENSOR FORMULA: its statements have the typing  *)
(* only, and the file has the needs line for Beal/beal_sensor_main.ml. In    *)
(* the proofs the two conjuncts of BEAL_WP_SENSOR_FORMULA are taken at P     *)
(* (and at beal_wp_mux_scale P g d, typed by BEAL_WP_MUX_SCALE), unfolded    *)
(* by BEAL_WP_MUX_FORMULA_APPLY and BEAL_WP_MUX_BOUNDED_APPLY.               *)
(* The laws behind the theorem: the cost laws (Beal/beal_cone.ml) and the    *)
(* Bose laws (Beal/beal_bose_existence.ml; both are needs lines, the second  *)
(* also comes with Beal/beal_sensor_formula_limit.ml); the profile laws      *)
(* (Beal/beal_profile_existence.ml) come with the sensor files below that    *)
(* use them, and their needs line here is a comment. NO LOAD CYCLE: no file  *)
(* below this one uses the sensor formula, and the files of the cost laws,   *)
(* the Bose laws and the profile laws load no sensor file above              *)
(* Beal/beal_sensor_measure.ml.                                              *)
(* Proof: the formula by BEAL_WP_MUX_FORMULA_LIMIT from the brackets of all  *)
(* runs, each by BEAL_WP_MUX_RUN_BRACKET_OF_COST from                        *)
(* BEAL_WP_MUX_RUN_COST_FULL; the bound by BEAL_WP_MUX_BOUNDED.              *)
(* Inputs: Beal/beal_sensor_formula.ml (the two predicates),                 *)
(* Beal/beal_cone_costs.ml and Beal/beal_profile_rules.ml,                   *)
(* Beal/beal_sensor_formula_limit.ml (BEAL_WP_MUX_FORMULA_LIMIT),            *)
(* Beal/beal_sensor_account.ml (BEAL_WP_MUX_RUN_BRACKET_OF_COST; through it  *)
(* Beal/beal_sensor_bounded.ml: BEAL_WP_MUX_BOUNDED),                        *)
(* Beal/beal_sensor_send.ml (BEAL_WP_MUX_RUN_COST_FULL); the cost laws of    *)
(* Beal/beal_cone.ml and the Bose laws of Beal/beal_bose_existence.ml.       *)
(* Used in Beal/beal_window_protocol_main.ml and                             *)
(* Beal/beal_window_price_existence.ml.                                      *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_sensor_formula.ml";;
needs "Beal/beal_cone_costs.ml";;
needs "Beal/beal_profile_rules.ml";;
needs "Beal/beal_sensor_formula_limit.ml";;
needs "Beal/beal_sensor_account.ml";;
needs "Beal/beal_sensor_send.ml";;
needs "Beal/beal_cone.ml";;
needs "Beal/beal_bose_existence.ml";;
(* needs "Beal/beal_profile_existence.ml";; the profile laws *)
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* THE SENSOR FORMULA *)
let BEAL_WP_SENSOR_FORMULA = prove
 (`!(k:K ring) A J D (N:num) P.
        number_field k /\ FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\ FINITE J /\ FINITE D /\
        beal_wp_mux k A J D N P
        ==> beal_wp_mux_formula (:A) (:B) (:I) k A J D N P /\
            beal_wp_mux_bounded (:B) (:I) k A J D N P`,
  ASM_SMT_TAC[BEAL_WP_MUX_FORMULA_LIMIT; BEAL_WP_MUX_RUN_BRACKET_OF_COST;
    BEAL_WP_MUX_RUN_COST_FULL; BEAL_WP_MUX_BOUNDED]);;

type_invention_error := false;;
