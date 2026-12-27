(* ========================================================================= *)
(* Integrability for the stage radial measures: the Bose measure of a local  *)
(* model lives on the positive reals, and every radial function at level 0   *)
(* is integrable for it.                                                     *)
(*                                                                           *)
(*   BEAL_SENS_MU_AE_POS               the measure lives on the positive     *)
(*                                     reals                                 *)
(*   BEAL_SENS_INTEGRAL_READY          a radial function at level 0 is       *)
(*                                     integrable                            *)
(*   BEAL_SENS_MU_AE_POS_OF_LAWS, BEAL_SENS_INTEGRAL_READY_OF_LAWS           *)
(*                                     the same from the hypothesis          *)
(*                                     beal_lm_bose_laws p Lm                *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - A local model is Lm:beal_lm with beal_lm_local_model p Lm (it contains  *)
(*   prime p, the price model and the characteristic); the sector is si.     *)
(* - The measure is its density beal_lm_mu Lm si b (Beal/beal_bose.ml; a     *)
(*   measure for all arguments: BEAL_LM_MU_MEAS). That 0 < r holds almost    *)
(*   everywhere for rho is beal_meas_ae rho (\r. &0 < r); f integrable for   *)
(*   rho is beal_meas_integrable_on rho (:real) f; f radial at level 0 is    *)
(*   beal_prof_radial (&0) f.                                                *)
(* - The hypotheses are the typing only. The Bose laws are the theorems of   *)
(*   Beal/beal_bose_existence.ml, which this file needs (its needs closure   *)
(*   does not contain this file: no load cycle). Each of the two theorems    *)
(*   is proved first in the form _OF_LAWS with the hypothesis                *)
(*   beal_lm_bose_laws p Lm, and then from it with BEAL_BOSE_LAWS.           *)
(* Inputs: Beal/beal_bose.ml (beal_lm_mu, beal_lm_bose_laws and the          *)
(* projections BEAL_LM_BOSE_LAWS_MU_LE_LOG_HAAR, _MU_ICI_LT_TOP);            *)
(* Beal/beal_profile_radial.ml (beal_prof_radial,                            *)
(* BEAL_PROF_RADIAL_INTEGRABLE; with Beal/beal_profile_log_haar.ml:          *)
(* BEAL_PROF_LOG_HAAR_AE_POS, and Beal/beal_lib_meas.ml: BEAL_MEAS_AE_LE);   *)
(* the Bose laws of Beal/beal_bose_existence.ml.                             *)
(* Used in Beal/beal_sensor_toll.ml and Beal/beal_sensor_formula_limit.ml.   *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_bose.ml";;
needs "Beal/beal_profile_radial.ml";;
needs "Beal/beal_bose_existence.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The two statements from the hypothesis beal_lm_bose_laws p Lm.            *)
(* ------------------------------------------------------------------------- *)

(* From BEAL_LM_BOSE_LAWS_MU_LE_LOG_HAAR *)
let BEAL_SENS_MU_AE_POS_OF_LAWS = prove
 (`!p (Lm:beal_lm) si b.
        beal_lm_bose_laws p Lm
        ==> beal_meas_ae (beal_lm_mu Lm si b) (\r. &0 < r)`,
  ASM_SMT_TAC[BEAL_MEAS_AE_LE; BEAL_PROF_LOG_HAAR_AE_POS; BEAL_LM_MU_MEAS;
    BEAL_LM_BOSE_LAWS_MU_LE_LOG_HAAR]);;

(* From BEAL_SENS_MU_AE_POS_OF_LAWS and BEAL_LM_BOSE_LAWS_MU_ICI_LT_TOP *)
let BEAL_SENS_INTEGRAL_READY_OF_LAWS = prove
 (`!p (Lm:beal_lm) si b f.
        beal_lm_bose_laws p Lm /\ beal_prof_radial (&0) f
        ==> beal_meas_integrable_on (beal_lm_mu Lm si b) (:real) f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`&0`; `f:real->real`; `beal_lm_mu (Lm:beal_lm) si b`]
    BEAL_PROF_RADIAL_INTEGRABLE) THEN
  ASM_SMT_TAC[BEAL_LM_MU_MEAS; BEAL_SENS_MU_AE_POS_OF_LAWS;
    BEAL_LM_BOSE_LAWS_MU_ICI_LT_TOP; FUN_EQ_THM]);;

(* ------------------------------------------------------------------------- *)
(* The two theorems, with the Bose laws (BEAL_BOSE_LAWS).                    *)
(* ------------------------------------------------------------------------- *)

let BEAL_SENS_MU_AE_POS = prove
 (`!p (Lm:beal_lm) si b.
        beal_lm_local_model p Lm
        ==> beal_meas_ae (beal_lm_mu Lm si b) (\r. &0 < r)`,
  ASM_SMT_TAC[BEAL_SENS_MU_AE_POS_OF_LAWS; BEAL_BOSE_LAWS]);;

let BEAL_SENS_INTEGRAL_READY = prove
 (`!p (Lm:beal_lm) si b f.
        beal_lm_local_model p Lm /\ beal_prof_radial (&0) f
        ==> beal_meas_integrable_on (beal_lm_mu Lm si b) (:real) f`,
  ASM_SMT_TAC[BEAL_SENS_INTEGRAL_READY_OF_LAWS; BEAL_BOSE_LAWS]);;

type_invention_error := false;;
