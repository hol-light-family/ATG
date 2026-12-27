(* ========================================================================= *)
(* THE TOP FILE OF THE ANALYTIC PART: the spectral inequality                *)
(*     BEAL_SPECTRAL_INEQUALITY : |- beal_spectral_inequality,               *)
(* the statement of Beal/beal_spectral.ml from which the bridge derives the  *)
(* global inequality (BEAL_CYCLIC_BRIDGE) and the application layer Beal's   *)
(* conjecture.                                                               *)
(*                                                                           *)
(*   BEAL_SPECTRAL_INEQUALITY_OF_LAWS  the spectral inequality from three    *)
(*                                     explicit hypotheses                   *)
(*   beal_spectral_inequality_rule     the closing rule (an OCaml function)  *)
(*   BEAL_SPECTRAL_INEQUALITY          the spectral inequality               *)
(*                                                                           *)
(* The jet laws. Beal/beal_jet_bounds_local_jets.ml holds                    *)
(*   BEAL_JETS_JETS                                                          *)
(*     !(k:K ring) v kappa (Z:beal_sm).                                      *)
(*        galois_extension (subfield_generated k {},k) I /\                  *)
(*        beal_sm_scaled_model k v kappa Z ==> beal_jb_jet_api k v kappa Z   *)
(*   BEAL_JETS_JETS_FLAG_OVERLAP                                             *)
(*     !k emb. beal_spectral_field k /\                                      *)
(*             galois_extension (subfield_generated k {},k) I /\             *)
(*             beal_spectral_place_emb k emb                                 *)
(*             ==> beal_jb_jet_api_flag_overlap (:B) (:I) k emb              *)
(* This file has two parts.                                                  *)
(* (a) BEAL_SPECTRAL_INEQUALITY_OF_LAWS: the spectral inequality from three  *)
(*     explicit hypotheses, at any pair of types B, I:                       *)
(*       1. !k:complex ring. number_field k ==> ?P. beal_wp_system (:B) (:I) *)
(*          k P            this is BEAL_WP_FROM_INPUTS at the field type     *)
(*                         complex, which fixes B, I. It is a hypothesis     *)
(*                         because the two jet laws are needed at the types  *)
(*                         of the systems, and a quotation at the type       *)
(*                         complex cannot name them (the abbreviations       *)
(*                         beal_wp_arena, beal_wp_ix and beal_lm stand for   *)
(*                         types over the variables K and B).                *)
(*       2. the instance of BEAL_JETS_JETS at the field type complex and     *)
(*          the types B, I of the scaled models                              *)
(*       3. BEAL_JETS_JETS_FLAG_OVERLAP at B, I                              *)
(*     The hypothesis real_embeddings k = {} of the inequality is not used.  *)
(*     The OCaml function beal_spectral_inequality_rule jets fo takes the    *)
(*     two jet laws (in any polymorphic form that matches hypotheses 2       *)
(*     and 3), reads the types B, I off BEAL_WP_FROM_INPUTS, discharges the  *)
(*     three hypotheses and returns |- beal_spectral_inequality.             *)
(* (b) BEAL_SPECTRAL_INEQUALITY: the rule applied to the two jet laws.       *)
(*                                                                           *)
(* The proof of BEAL_SPECTRAL_INEQUALITY_OF_LAWS.                            *)
(* - k, emb, s with the five hypotheses of beal_spectral_inequality (the     *)
(*   family emb of the embeddings at the places is data of the statement).   *)
(* - A pricing system P with beal_wp_system (:B) (:I) k P, from the first    *)
(*   hypothesis (BEAL_WP_FROM_INPUTS of                                      *)
(*   Beal/beal_window_price_existence.ml, where the existence of Gauss       *)
(*   systems and the sensor formula are used).                               *)
(* - BEAL_SB_BOUND (Beal/beal_spectral_bound_global_estimate.ml) at          *)
(*   beal_wp_system_c P; its two hypotheses by BEAL_SB_SOURCE_OF_LAWS        *)
(*   (Beal/beal_spectral_bound_warm_comparisons.ml) with the two jet laws    *)
(*   and BEAL_NS_RULE (Beal/beal_neutral_substitution.ml), and by            *)
(*   BEAL_CAL_CALIBRATE (Beal/beal_calibration_calibrate.ml). The prime      *)
(*   estimate BEAL_PE_RESULT (Beal/beal_prime_estimate_main.ml) is used      *)
(*   inside those groups of files, not here.                                 *)
(* Encoding: everything is at the type complex; a pricing system is a tuple  *)
(* P with beal_wp_system (:B) (:I) k P (phantom types of its scaled          *)
(* models).                                                                  *)
(* Inputs: Beal/beal_spectral.ml (beal_spectral_inequality), the files of    *)
(* the theorems named above, and the needs lines of the law files            *)
(* Beal/beal_cone.ml (the cost laws), Beal/beal_bose_existence.ml (the Bose  *)
(* laws, the universal Bose laws), Beal/beal_gauss_existence.ml (the         *)
(* existence of Gauss systems), Beal/beal_profile_existence.ml (the profile  *)
(* laws), Beal/beal_degree_penalty.ml (the penalty bound),                   *)
(* Beal/beal_sensor_main.ml (the sensor formula) and of                      *)
(* Beal/beal_prime_estimate_main.ml: no theorem of these is cited here (the  *)
(* laws are theorems of their law files, and the files that use them have    *)
(* the needs lines).                                                         *)
(* Arithmetic priority: real. No natural-number binder.                      *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_spectral.ml";;
needs "Beal/beal_spectral_bound_warm_comparisons.ml";;
needs "Beal/beal_spectral_bound_global_estimate.ml";;
needs "Beal/beal_cone.ml";;                      (* the cost laws *)
needs "Beal/beal_bose_existence.ml";;   (* the Bose and universal Bose laws *)
needs "Beal/beal_gauss_existence.ml";;     (* the existence of Gauss systems *)
needs "Beal/beal_profile_existence.ml";;         (* the profile laws *)
needs "Beal/beal_degree_penalty.ml";;            (* the penalty bound *)
needs "Beal/beal_sensor_main.ml";;               (* the sensor formula *)
needs "Beal/beal_window_price_existence.ml";;
needs "Beal/beal_neutral_substitution.ml";;
needs "Beal/beal_prime_estimate_main.ml";;
needs "Beal/beal_jet_bounds_local_jets.ml";;     (* the jet laws *)
needs "Beal/beal_calibration_calibrate.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* (a) The spectral inequality from the two jet laws, at any pair of types   *)
(* B, I at which every number field inside the complex numbers has a pricing *)
(* system (first hypothesis: BEAL_WP_FROM_INPUTS, which fixes the types).    *)
(* ------------------------------------------------------------------------- *)

let BEAL_SPECTRAL_INEQUALITY_OF_LAWS = prove
 (`(!k:complex ring.
        number_field k ==> ?P. beal_wp_system (:B) (:I) k P) /\
   (!k v kappa (Z:beal_sm_cx).
        galois_extension (subfield_generated k {},k) I /\
        beal_sm_scaled_model k v kappa Z
        ==> beal_jb_jet_api k v kappa Z) /\
   (!k emb.
        beal_spectral_field k /\
        galois_extension (subfield_generated k {},k) I /\
        beal_spectral_place_emb k emb
        ==> beal_jb_jet_api_flag_overlap (:B) (:I) k emb)
   ==> beal_spectral_inequality`,
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sys")
   (CONJUNCTS_THEN2 (LABEL_TAC "jets") (LABEL_TAC "fo"))) THEN
  REWRITE_TAC[beal_spectral_inequality] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  FIRST_ASSUM(fun th -> USE_THEN "sys" (X_CHOOSE_TAC
   `P:(beal_env->((complex)beal_wp_cmd#real->num)->real)#
      ((complex->bool)->real->
       beal_env->((complex)beal_wp_cmd#real->num)->real)#
      (complex->bool)` o C MATCH_MP th)) THEN
  MATCH_MP_TAC BEAL_SB_BOUND THEN
  MAP_EVERY EXISTS_TAC
   [`emb:(complex->bool)->complex->real`;
    `beal_wp_system_c
      (P:(beal_env->((complex)beal_wp_cmd#real->num)->real)#
         ((complex->bool)->real->
          beal_env->((complex)beal_wp_cmd#real->num)->real)#
         (complex->bool))`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_SB_SOURCE_OF_LAWS THEN
    EXISTS_TAC `emb:(complex->bool)->complex->real` THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [USE_THEN "fo" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_SMT_TAC[];
      MP_TAC BEAL_NS_RULE THEN
      ASM_SMT_TAC[]];
    ASM_SIMP_TAC[BEAL_CAL_CALIBRATE]]);;

(* ------------------------------------------------------------------------- *)
(* The closing rule: from the two jet laws (in any polymorphic form that     *)
(* matches the last two hypotheses of (a)) to the spectral inequality. The   *)
(* types B, I are read off the theorem BEAL_WP_FROM_INPUTS of                *)
(* Beal/beal_window_price_existence.ml at the field type complex, which      *)
(* discharges the first hypothesis of (a).                                   *)
(* ------------------------------------------------------------------------- *)

let beal_spectral_inequality_rule (jets:thm) (fo:thm) : thm =
  let wp = INST_TYPE [`:complex`,`:K`] BEAL_WP_FROM_INPUTS in
  let ph = snd(strip_comb(snd(dest_exists(snd(dest_imp(snd(dest_forall
             (concl wp)))))))) in
  let tyb = hd(snd(dest_type(type_of(el 0 ph))))
  and tyi = hd(snd(dest_type(type_of(el 1 ph)))) in
  let th = INST_TYPE [tyb,`:B`; tyi,`:I`] BEAL_SPECTRAL_INEQUALITY_OF_LAWS in
  let hs = conjuncts(fst(dest_imp(concl th))) in
  let close h c = prove(h,MATCH_ACCEPT_TAC c) in
  MP th (end_itlist CONJ (map2 close hs [wp; jets; fo]));;

(* ------------------------------------------------------------------------- *)
(* (b) THE SPECTRAL INEQUALITY: the rule at the two jet laws BEAL_JETS_JETS  *)
(* and BEAL_JETS_JETS_FLAG_OVERLAP of Beal/beal_jet_bounds_local_jets.ml.    *)
(* ------------------------------------------------------------------------- *)

let BEAL_SPECTRAL_INEQUALITY = prove
 (`beal_spectral_inequality`,
  ACCEPT_TAC(beal_spectral_inequality_rule BEAL_JETS_JETS
                                           BEAL_JETS_JETS_FLAG_OVERLAP));;

type_invention_error := false;;
