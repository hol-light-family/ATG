(* ========================================================================= *)
(* Bose universality: the radial Bose measure of a local model does not      *)
(* depend on the scale of its price, nor on the laboratory of a valid Gauss  *)
(* system that carries it.                                                   *)
(*                                                                           *)
(* This file has no definition and no statement. The universal Bose law      *)
(* is a theorem of Beal/beal_bose_existence.ml, for local models Lm, Lm':    *)
(*   BEAL_UNIV_BOSE_MU_EQ            if beal_lm_pm Lm, beal_lm_pm Lm' are    *)
(*                                   beal_gauss_system_lab S v t s,          *)
(*                                   beal_gauss_system_lab S v' t' s' for a  *)
(*                                   valid Gauss system S                    *)
(* then  !si b. beal_meas_eq (beal_lm_mu Lm si b) (beal_lm_mu Lm' si b)      *)
(* (the equality of the two measures is beal_meas_eq at every sector and     *)
(* every b). A file that uses the law has the needs line of                  *)
(* Beal/beal_bose_existence.ml. The same conclusion if beal_lm_pm Lm' =      *)
(* beal_cone_pm_scale (beal_lm_pm Lm) g with &0 < g is the first conjunct of *)
(* BEAL_LM_BOSE_IMPL_UNIVERSALITY (Beal/beal_bose_universality.ml).          *)
(*                                                                           *)
(* Inputs: Beal/beal_bose.ml (beal_lm_mu), Beal/beal_gauss_valid.ml          *)
(* (beal_gauss_system_valid; through it Beal/beal_gauss_system.ml and        *)
(* Beal/beal_gauss_price_at.ml: beal_cone_pm_scale).                         *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_bose.ml";;
needs "Beal/beal_gauss_valid.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

type_invention_error := false;;
