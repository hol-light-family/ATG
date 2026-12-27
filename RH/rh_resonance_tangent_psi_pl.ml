(* ========================================================================= *)
(* The conditioning profile psi postcomposed with a PL function is again PL  *)
(* (psi is a finite maximum of affine functions):                            *)
(* RH_RESONANCE_PARAMS_PSI_IS_PL.                                            *)
(*                                                                           *)
(* Encoding. Pulse parameters and psi are those of                           *)
(* RH/rh_resonance_tangent_psi.ml (p:num#real with rh_resonance_params q p,  *)
(* psi is rh_resonance_params_psi q p); PL functions those of                *)
(* RH/rh_pressure_pl_basic.ml (rh_is_pl, and rh_pl_mk for the element of pl  *)
(* with a given function). psi after f:pl, as an element of pl, is           *)
(* rh_resonance_params_psi_pl q p f.                                         *)
(* RH_RESONANCE_PARAMS_PSI_IS_PL and RH_RESONANCE_PARAMS_PSI_PL_APPLY assume *)
(* rh_resonance_params q p (needed for psi to be a finite maximum);          *)
(* rh_resonance_params_psi_pl is defined for all p, and the hypothesis       *)
(* stands in its apply lemma.                                                *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_resonance_tangent_psi.ml";;
needs "RH/rh_pressure_pl_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_RESONANCE_PARAMS_PSI_IS_PL = prove
 (`!q p (f:real^2->real).
        rh_resonance_params q p /\ rh_is_pl f
        ==> rh_is_pl (\P. rh_resonance_params_psi q p (f P))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RH_RESONANCE_PARAMS_PSI_IS_MAX) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(\P:real^2. rh_resonance_params_psi q p (f P)) =
    rh_pl_fun (rh_pl_finset_sup (s:real->bool)
      (\i. rh_pl_add (rh_pl_smul ((a:real->real) i) (rh_pl_mk f))
                     (rh_pl_const ((b:real->real) i))))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[FUN_EQ_THM; RH_PL_SUP_PRIME_APPLY; RH_PL_ADD_APPLY;
      RH_PL_SMUL_APPLY; RH_PL_CONST_APPLY; RH_PL_MK_APPLY];
    REWRITE_TAC[RH_PL_FUN]]);;

let rh_resonance_params_psi_pl = new_definition
 `rh_resonance_params_psi_pl (q:num) (p:num#real) (f:pl) =
    rh_pl_mk (\P. rh_resonance_params_psi q p (rh_pl_fun f P))`;;

let RH_RESONANCE_PARAMS_PSI_PL_APPLY = prove
 (`!q p (f:pl) (P:real^2).
        rh_resonance_params q p
        ==> rh_pl_fun (rh_resonance_params_psi_pl q p f) P =
            rh_resonance_params_psi q p (rh_pl_fun f P)`,
  ASM_SMT_TAC[rh_resonance_params_psi_pl; RH_PL_MK_APPLY;
    RH_RESONANCE_PARAMS_PSI_IS_PL; RH_PL_FUN]);;
