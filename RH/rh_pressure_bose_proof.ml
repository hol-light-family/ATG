(* ========================================================================= *)
(* The Bose law (RH_BOSE_LAW): at every pricing and positive scale the       *)
(* conjuncts of rh_bose_law_at hold, by RH_BOSE_PRESS_EMPTY, _PRESS_COMAP,   *)
(* _PRESS_PROD, _PRESS_ADD_ROWS, _PRESS_MONO, _PRESS_CONVEX,                 *)
(* RH_BOSE_SHIFT_LE, RH_BOSE_MODEL_TRANSLATE, RH_BOSE_AFFINE_LOWER,          *)
(* RH_BOSE_INCREMENT and RH_BOSE_WIRE (one for each conjunct, in this        *)
(* order), the theorems of RH/rh_pressure_bose_products.ml,                  *)
(* RH/rh_pressure_bose_mono.ml, RH/rh_pressure_bose_substitute.ml,           *)
(* RH/rh_pressure_bose_affine.ml and RH/rh_pressure_bose_increment.ml.       *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_bose_law.ml, RH/rh_pressure_bose_increment.ml,   *)
(* RH/rh_pressure_sector_proof.ml).                                          *)
(*  - RH_BOSE_LAW states the laws rh_bose_law_at r k pr t at every pricing   *)
(*    and positive scale, with free type variables A and B for the           *)
(*    coefficients and the field. The theorems that use the Bose law cite    *)
(*    RH_BOSE_LAW; none has a hypothesis for it.                             *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_bose_law.ml";;
needs "RH/rh_pressure_bose_increment.ml";;
needs "RH/rh_pressure_sector_proof.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_BOSE_LAW = prove
 (`!(r:A ring) (k:B ring) pr t.
        rh_pricing r k pr /\ &0 < t ==> rh_bose_law_at r k pr t`,
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN REWRITE_TAC[rh_bose_law_at] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN TRY(DISCH_THEN STRIP_ASSUME_TAC) THEN
  FIRST (map (fun th -> MATCH_MP_TAC th THEN TRY (EXISTS_TAC `r:A ring`) THEN
                        ASM_REWRITE_TAC[] THEN
                        TRY (ASM_SMT_TAC[]) THEN NO_TAC)
   [RH_BOSE_PRESS_EMPTY; RH_BOSE_PRESS_COMAP; RH_BOSE_PRESS_PROD;
    RH_BOSE_PRESS_ADD_ROWS; RH_BOSE_PRESS_MONO; RH_BOSE_PRESS_CONVEX;
    RH_BOSE_SHIFT_LE; RH_BOSE_MODEL_TRANSLATE; RH_BOSE_AFFINE_LOWER;
    RH_BOSE_INCREMENT; RH_BOSE_WIRE]));;
