(* ========================================================================= *)
(* Comparison of bodies and prices, part a (part b:                          *)
(* Beal/beal_cone_costs_b.ml): a comparison of two bodies in all separated   *)
(* contexts (beal_cone_body_frame_le) passes to the ordinary prices of the   *)
(* backed bodies at every scale (BEAL_CONE_BODY_FRAME_LE_STAGE). It is the   *)
(* one theorem of the two parts that uses no law.                            *)
(*                                                                           *)
(* The laws of ordinary prices and cone prices are the theorems              *)
(* BEAL_CONE_COSTS_... of Beal/beal_cone.ml, and every file that uses a law  *)
(* needs that file. This file has no statement for them and no definition:   *)
(* everything the laws speak of is defined in the files this one needs       *)
(* (beal_cone_body_ord, _cost, _backed, _frame_le, _slide, _batch,           *)
(* beal_cone_rows_base, beal_cone_rows_drift, beal_cone_env_drift in         *)
(* Beal/beal_cone_price.ml; beal_cone_body_sep in                            *)
(* Beal/beal_cone_separation.ml; beal_cone_body_tap, _taps in                *)
(* Beal/beal_cone_tap.ml; beal_cone_leg_at_site in                           *)
(* Beal/beal_cone_at_site.ml).                                               *)
(*                                                                           *)
(* The three theorems of part b (BEAL_CONE_BODY_FRAME_LE_SHIFT,              *)
(* BEAL_CONE_COSTS_COST_MONO, BEAL_CONE_COSTS_DRIFT_TAP) use cost laws, so   *)
(* that Beal/beal_cone_costs_b.ml needs Beal/beal_cone.ml, which needs this  *)
(* file: they cannot stand here. BEAL_CONE_BODY_FRAME_LE_OF_LE and           *)
(* _FRAME_LE_COST stand in Beal/beal_cone_limit.ml.                          *)
(*                                                                           *)
(* Encoding: as Beal/beal_cone_price.ml. Rows R on X are R with              *)
(* beal_cone_rows R /\ beal_cone_rows_carrier R = X.                         *)
(* Inputs: Beal/beal_cone_price.ml.                                          *)
(* Used in Beal/beal_cone_limit.ml and Beal/beal_cone_deficit.ml, inside the *)
(* proofs of the laws.                                                       *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cone_price.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let BEAL_CONE_BODY_FRAME_LE_STAGE = prove
 (`!(L:beal_pm) X b c d R r.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\
        beal_cone_body L X b /\ beal_cone_body L X c /\
        beal_cone_rows R /\ beal_cone_rows_carrier R = X /\
        beal_cone_body_frame_le L X b c d
        ==> beal_cone_body_ord L X (beal_cone_body_backed L X b R r) <=
            beal_cone_body_ord L X (beal_cone_body_backed L X c R r) + d`,
  ASM_SMT_TAC[beal_cone_body_frame_le; BEAL_CONE_BODY_VIEW;
    BEAL_CONE_ROWS_BACKS; BEAL_CONE_BODY_COMAP_ID; BEAL_CONE_BODY_SEP_VIEW;
    BEAL_CONE_ROWS_BACKS_SEPARATES; beal_cone_body_backed;
    BEAL_CONE_BODY_ADD_SYM]);;

type_invention_error := false;;
