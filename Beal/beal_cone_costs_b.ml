(* ========================================================================= *)
(* Comparison of bodies and prices, part b (part a:                          *)
(* Beal/beal_cone_costs.ml): three consequences of the cost laws             *)
(* BEAL_CONE_COSTS_... of Beal/beal_cone.ml. That file loads after part      *)
(* a, so they stand in this separate file.                                   *)
(*                                                                           *)
(*   BEAL_CONE_BODY_FRAME_LE_SHIFT     the comparison of the shifted bodies  *)
(*   BEAL_CONE_COSTS_COST_MONO         the cone price is monotone            *)
(*   BEAL_CONE_COSTS_DRIFT_TAP         the cone price of a tap is the drift  *)
(* (the comparison is beal_cone_body_frame_le; the last two are not laws,    *)
(* although their names begin like those of the laws).                       *)
(* BEAL_CONE_BODY_FRAME_LE_OF_LE (b SUBSET c gives the comparison in all     *)
(* separated contexts, with d = 0) and BEAL_CONE_BODY_FRAME_LE_COST (the     *)
(* comparison of the cone prices) stand in Beal/beal_cone_limit.ml, where    *)
(* the monotonicity of the cone price is proved from them.                   *)
(*                                                                           *)
(* Encoding: as Beal/beal_cone.ml.                                           *)
(* The laws used in the proofs: BEAL_CONE_COSTS_COST_TAP_ZERO and            *)
(* BEAL_CONE_COSTS_COST_SHIFT (for BEAL_CONE_COSTS_DRIFT_TAP).               *)
(* BEAL_CONE_COSTS_COST_MONO follows from the two comparisons of             *)
(* Beal/beal_cone_limit.ml.                                                  *)
(* BEAL_CONE_BODY_FRAME_LE_SHIFT is BEAL_CONE_PROOF_FRAME_SHIFT of           *)
(* Beal/beal_cone_frame.ml (proved there from BEAL_CONE_PROOF_ORD_SHIFT).    *)
(* Inputs: Beal/beal_cone.ml (the laws; through it Beal/beal_cone_costs.ml,  *)
(* Beal/beal_cone_price.ml, Beal/beal_cone_frame.ml).                        *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cone_costs.ml";;
needs "Beal/beal_cone.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let BEAL_CONE_BODY_FRAME_LE_SHIFT = prove
 (`!(L:beal_pm) X b c d a.
        beal_cone_price_model L /\ beal_cone_body L X b /\
        beal_cone_body L X c /\ beal_cone_body_frame_le L X b c d
        ==> beal_cone_body_frame_le L X (beal_cone_body_shift L X b a)
                                        (beal_cone_body_shift L X c a) d`,
  MATCH_ACCEPT_TAC BEAL_CONE_PROOF_FRAME_SHIFT);;

let BEAL_CONE_COSTS_COST_MONO = prove
 (`!(L:beal_pm) X b c A.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\
        beal_cone_body L X b /\ beal_cone_body L X c /\
        beal_cone_env_carrier A = X /\
        beal_cone_body_sep L X b /\ beal_cone_body_sep L X c /\ b SUBSET c
        ==> beal_cone_body_cost L X b A <= beal_cone_body_cost L X c A`,
  ASM_SMT_TAC[BEAL_CONE_BODY_FRAME_LE_COST; BEAL_CONE_BODY_FRAME_LE_OF_LE]);;

let BEAL_CONE_COSTS_DRIFT_TAP = prove
 (`!(L:beal_pm) X A a.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\
        beal_cone_env_carrier A = X
        ==> beal_cone_body_cost L X (beal_cone_body_tap L X a (\x:idx. x)) A =
            beal_cone_env_drift A a`,
  ASM_SMT_TAC[BEAL_CONE_COSTS_COST_SHIFT; BEAL_CONE_BODY_TAP;
    BEAL_CONE_BODY_SEP_TAP; BEAL_CONE_BODY_SHIFT_TAP; VECTOR_ADD_LID;
    BEAL_CONE_COSTS_COST_TAP_ZERO]);;

type_invention_error := false;;
