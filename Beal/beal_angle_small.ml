(* ========================================================================= *)
(* Making small equal-mass sectors: for every eta in (0,1/10] there is an    *)
(* angle with that parameter.                                                *)
(*                                                                           *)
(*   BEAL_ANGLE_EXISTS_ANGLE           an angle with parameter eta exists    *)
(*   in Beal/beal_angle_support_exists.ml:                                   *)
(*   beal_angle_sin, BEAL_ANGLE_ABS_ERROR, BEAL_ANGLE_INTERVAL,              *)
(*   BEAL_ANGLE_SHARE                  the lemmas of the construction        *)
(*   BEAL_ANGLE_EXISTS_RAW             the construction, on raw data         *)
(*                                                                           *)
(* The construction of the sectors is in the support file                    *)
(* Beal/beal_angle_support_exists.ml, which loads BEFORE Beal/beal_angle.ml: *)
(* the theorems about the type beal_angle need the existence of valid data   *)
(* (see the headers of those two files). The statement of this file is       *)
(* proved from BEAL_ANGLE_VALID_EXISTS and BEAL_ANGLE_MK of                  *)
(* Beal/beal_angle.ml. Note that BEAL_ANGLE_EXISTS_ANGLE alone would not say *)
(* that a valid tuple exists; BEAL_ANGLE_EXISTS_RAW does.                    *)
(* Inputs: Beal/beal_angle.ml; Beal/beal_cone_geometry.ml.                   *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 3 theorems of this file is kept.     *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_angle.ml";;
needs "Beal/beal_cone_geometry.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let BEAL_ANGLE_EXISTS_ANGLE = prove
 (`!eta. &0 < eta /\ eta <= &1 / &10 ==> ?g. beal_angle_eta g = eta`,
  ASM_SMT_TAC[BEAL_ANGLE_VALID_EXISTS; BEAL_ANGLE_MK]);;

type_invention_error := false;;
