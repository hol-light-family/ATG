(* ========================================================================= *)
(* The series of laboratories of a scaled model, on which its probes,        *)
(* readings and worlds live.                                                 *)
(*                                                                           *)
(*   beal_sm_series Z            the series of the scaled model Z, of type   *)
(*                               (beal_sm_iota)net#(beal_sm_iota->beal_pmb): *)
(*                               a series in the sense of                    *)
(*                               Beal/beal_probe_calculus_series.ml on the   *)
(*                               index type beal_sm_iota = I#(B)beal_lm_iota *)
(*                               and the field type B                        *)
(*   SND (beal_sm_series Z) z    its laboratory at the total index z         *)
(*                                                                           *)
(* Encoding. A series is the pair (u,lab) of the ultrafilter and the family  *)
(* of price models, with the validity predicate beal_pc_series. The series   *)
(* of a scaled model has the total ultrafilter beal_sm_uu Z and at the total *)
(* index z the price model of the laboratory FST z:                          *)
(*   beal_sm_series Z =                                                      *)
(*     (beal_sm_uu Z,(\z. beal_lm_pm (beal_sm_lab Z (FST z))))               *)
(* The public constants of the probe calculus are polymorphic in the index   *)
(* type and in the field type of the series, so they apply to                *)
(* beal_sm_series Z as they are: beal_pc_probe (beal_sm_series Z) si X P,    *)
(* beal_pc_world (beal_sm_series Z) W, with W:(B,beal_sm_iota)beal_pc_world. *)
(* Theorems (what the encoding needs):                                       *)
(*   BEAL_SM_SERIES_U      the net of the series is beal_sm_uu Z: asymptotic *)
(*                         statements of the probe calculus are along        *)
(*                         FST L, statements about a scaled model along      *)
(*                         beal_sm_uu Z                                      *)
(*   BEAL_SM_SERIES_LAB    the laboratory at a total index                   *)
(*   BEAL_SM_SERIES        the series of a valid scaled model is a series    *)
(*   BEAL_SM_SERIES_PACK   the series is the packed series of the series of  *)
(*                         the laboratories. The series of a laboratory Lm   *)
(*                         is the pair (beal_lm_u,(\j. beal_lm_pm Lm)); the  *)
(*                         statement does not use a constant for it.         *)
(*                                                                           *)
(* Inputs: Beal/beal_scaled_model.ml (beal_sm, beal_sm_iota, beal_sm_uu,     *)
(* beal_sm_lab, the theorems BEAL_SM_UU, BEAL_SM_LAB;                        *)
(* through it Beal/beal_local_model.ml: beal_lm_pm,                          *)
(* BEAL_LM_PM); Beal/beal_probe_calculus_definitions.ml (through it          *)
(* Beal/beal_probe_calculus_series.ml: beal_pc_series, and                   *)
(* Beal/beal_probe_calculus_series_products.ml: beal_pc_series_pack).        *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 8 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_scaled_model.ml";;
needs "Beal/beal_probe_calculus_definitions.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The series of a scaled model.                                             *)
(* ------------------------------------------------------------------------- *)

(* The total series for the probe calculus *)
let beal_sm_series = new_definition
 `beal_sm_series (Z:beal_sm) =
    (beal_sm_uu Z,(\z:beal_sm_iota. beal_lm_pm (beal_sm_lab Z (FST z))))`;;

(* ------------------------------------------------------------------------- *)
(* What the encoding needs.                                                  *)
(* ------------------------------------------------------------------------- *)

(* The net of the series (for every tuple Z) *)
let BEAL_SM_SERIES_U = prove
 (`!(Z:beal_sm). FST (beal_sm_series Z) = beal_sm_uu Z`,
  REWRITE_TAC[beal_sm_series]);;

(* The laboratory at a total index (for every tuple Z) *)
let BEAL_SM_SERIES_LAB = prove
 (`!(Z:beal_sm) z.
        SND (beal_sm_series Z) z = beal_lm_pm (beal_sm_lab Z (FST z))`,
  REWRITE_TAC[beal_sm_series]);;

(* The series of a scaled model is a series *)
let BEAL_SM_SERIES = prove
 (`!(k:K ring) v kappa (Z:beal_sm).
        beal_sm_scaled_model k v kappa Z ==> beal_pc_series (beal_sm_series Z)`,
  ASM_SMT_TAC[beal_pc_series; BEAL_SM_SERIES_U; BEAL_SM_SERIES_LAB; BEAL_SM_UU;
    BEAL_SM_LAB; BEAL_LM_PM]);;

(* The series is the packed series of the series of the laboratories (for    *)
(* every tuple Z)                                                            *)
let BEAL_SM_SERIES_PACK = prove
 (`!(Z:beal_sm).
        beal_sm_series Z =
        beal_pc_series_pack (beal_sm_u Z) (beal_lm_u:((B)beal_lm_iota)net)
                            (\i j. beal_lm_pm (beal_sm_lab Z i))`,
  REWRITE_TAC[beal_sm_series; beal_pc_series_pack; beal_sm_uu]);;

type_invention_error := false;;
