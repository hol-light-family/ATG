(* ========================================================================= *)
(* The profile laws: every scaled model, over every number field, at every   *)
(* finite place and for every kappa, has the window laws. The law is a       *)
(* closed theorem of this file, with the typing as hypothesis (it is not     *)
(* bundled in a HOL constant),                                               *)
(*                                                                           *)
(*   BEAL_PROFILES_LAWS    !(k:K ring) v kappa (Z:beal_sm).                  *)
(*                             beal_sm_scaled_model k v kappa Z              *)
(*                             ==> beal_sm_window_laws k v kappa Z           *)
(*                                                                           *)
(* polymorphic in the type K of the number field, the type B of the arena    *)
(* and the index type I. beal_sm_window_laws k v kappa Z                     *)
(* (Beal/beal_profile_rules.ml) is the conjunction of the eighteen window    *)
(* rules; its projections BEAL_SM_WINDOW_LAWS_WIN_CONST to _INTERP_VIEW      *)
(* apply to the conclusion by MATCH_MP.                                      *)
(*                                                                           *)
(* How the law is used (the recipe in the head of                            *)
(* Beal/beal_profile_rules.ml).                                              *)
(*  1. A statement about one scaled model with the window laws has the       *)
(*     hypothesis beal_sm_window_laws k v kappa Z next to the typing; a file *)
(*     with such statements only needs Beal/beal_profile_rules.ml and not    *)
(*     this file.                                                            *)
(*  2. A statement that uses the profile laws has the typing only; in its    *)
(*     proof the window laws of a scaled model Z are                         *)
(*         MATCH_MP BEAL_PROFILES_LAWS (typing of Z)                         *)
(*     and the file has the needs line of this file.                         *)
(*  3. An auxiliary lemma with the explicit hypothesis                       *)
(*     beal_sm_window_laws k v kappa Z (BEAL_JETS_LOWER_OF_LAWS and others   *)
(*     named .._OF_LAWS) is closed by MATCH_MP with this law.                *)
(* No load cycle: the needs closure of this file contains no file with the   *)
(* needs line of this file; in particular Beal/beal_profile_laws.ml and      *)
(* Beal/beal_profile_hinge.ml (both of the first kind) are not below this    *)
(* file.                                                                     *)
(*                                                                           *)
(* The proof: each of the eighteen rules is the theorem BEAL_SM_ZOOMING_...  *)
(* with the same name, which the zoom files state with the text of the rule  *)
(* under the hypothesis beal_sm_scaled_model k v kappa Z:                    *)
(*   BEAL_SM_ZOOMING_WIN_CONST, _WIN_MONO_AE, _WIN_SUP, _WIN_INF,            *)
(*   _WIN_RAISE, _WIN_RES, _WIN_SHIFT, _WIN_LEN_SUB, _WIN_CAP_MU,            *)
(*   _WIN_HINGE                         Beal/beal_profile_zoom_basic.ml      *)
(*   _WIN_PULL_SCALE, _WIN_PULL_UNARY_LE, _WIN_PULL_UNARY,                   *)
(*   _WIN_PULL_BILIN_LE                 Beal/beal_profile_zoom_scale.ml      *)
(*   _HAS_VIEW_BILIN_MIXED, _HAS_WIN_FROB, _INTERP_VIEW                      *)
(*                                      Beal/beal_profile_zoom_apply.ml      *)
(*   _AT_OF_WIN                         Beal/beal_profile_zoom_saturation.ml *)
(* with three reshapings: for _WIN_CAP_MU the measure of the stage is        *)
(* folded (beal_sm_zooming_nu); for _INTERP_VIEW the hypothesis              *)
(* 0 <= t <= 1 of the rule is discarded; for _AT_OF_WIN the hypothesis on    *)
(* the labels of the rule (three conjuncts with the operations of            *)
(* beal_sm_ring Z) is turned into the condition beal_lm_saturation_labels    *)
(* of the laboratory (BEAL_SM_LAB_RING).                                     *)
(* The Bose laws: the law has the typing only; the proofs of the zoom files  *)
(* use them (Beal/beal_profile_zoom_basic.ml cites BEAL_BOSE_LAWS and        *)
(* BEAL_BOSE_TENDS_MU), and the file has the needs line of                   *)
(* Beal/beal_bose_existence.ml (it is loaded through the zoom files too).    *)
(* Inputs: Beal/beal_profile_rules.ml (beal_sm_window_laws),                 *)
(* Beal/beal_profile_zoom_saturation.ml (and through it the zoom files and   *)
(* Beal/beal_profile_saturation.ml), Beal/beal_bose_existence.ml.            *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_profile_rules.ml";;
needs "Beal/beal_profile_zoom_saturation.ml";;
needs "Beal/beal_bose_existence.ml";;        (* the Bose laws *)
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The profile laws.                                                         *)
(* ------------------------------------------------------------------------- *)

(* a rule of beal_sm_window_laws from the theorem BEAL_SM_ZOOMING_... with   *)
(* the same name: the theorem th has the text of the rule under the          *)
(* hypothesis beal_sm_scaled_model k v kappa Z, which is an assumption       *)
let BEAL_PROFILES_FIELD_TAC th =
  let ex = MAP_EVERY EXISTS_TAC [`k:K ring`; `v:K->bool`; `kappa:real`] in
  (DISCH_THEN(fun hyp -> MATCH_MP_TAC th THEN ex THEN
                         ASM_REWRITE_TAC[hyp] THEN NO_TAC)) ORELSE
  (MATCH_MP_TAC th THEN ex THEN ASM_REWRITE_TAC[] THEN NO_TAC);;

(* Every scaled model has the window laws (from the theorems                 *)
(* BEAL_SM_ZOOMING_... of the zoom files)                                    *)
let BEAL_PROFILES_LAWS = prove
 (`!(k:K ring) v kappa (Z:beal_sm).
        beal_sm_scaled_model k v kappa Z ==> beal_sm_window_laws k v kappa Z`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[beal_sm_window_laws;
    GSYM BEAL_SM_ZOOMING_NU] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [BEAL_PROFILES_FIELD_TAC BEAL_SM_ZOOMING_WIN_CONST;
    BEAL_PROFILES_FIELD_TAC BEAL_SM_ZOOMING_WIN_MONO_AE;
    BEAL_PROFILES_FIELD_TAC BEAL_SM_ZOOMING_WIN_SUP;
    BEAL_PROFILES_FIELD_TAC BEAL_SM_ZOOMING_WIN_INF;
    BEAL_PROFILES_FIELD_TAC BEAL_SM_ZOOMING_WIN_RAISE;
    BEAL_PROFILES_FIELD_TAC BEAL_SM_ZOOMING_WIN_RES;
    BEAL_PROFILES_FIELD_TAC BEAL_SM_ZOOMING_WIN_SHIFT;
    BEAL_PROFILES_FIELD_TAC BEAL_SM_ZOOMING_WIN_LEN_SUB;
    BEAL_PROFILES_FIELD_TAC BEAL_SM_ZOOMING_WIN_CAP_MU;
    BEAL_PROFILES_FIELD_TAC BEAL_SM_ZOOMING_WIN_HINGE;
    BEAL_PROFILES_FIELD_TAC BEAL_SM_ZOOMING_WIN_PULL_SCALE;
    BEAL_PROFILES_FIELD_TAC BEAL_SM_ZOOMING_WIN_PULL_UNARY_LE;
    BEAL_PROFILES_FIELD_TAC BEAL_SM_ZOOMING_WIN_PULL_UNARY;
    BEAL_PROFILES_FIELD_TAC BEAL_SM_ZOOMING_WIN_PULL_BILIN_LE;
    DISCH_THEN(fun hyp ->
      MATCH_MP_TAC BEAL_SM_ZOOMING_HAS_VIEW_BILIN_MIXED THEN
      MAP_EVERY EXISTS_TAC
       [`k:K ring`; `v:K->bool`; `kappa:real`; `si:beal_sector`;
        `sj:beal_sector`; `u:real`; `v':real`; `f:real->real`;
        `g:real->real`] THEN
      ASM_REWRITE_TAC[hyp]);
    BEAL_PROFILES_FIELD_TAC BEAL_SM_ZOOMING_HAS_WIN_FROB;
    DISCH_THEN(fun hyp ->
      MATCH_MP_TAC BEAL_SM_ZOOMING_AT_OF_WIN THEN
      MAP_EVERY EXISTS_TAC
       [`k:K ring`; `v:K->bool`; `kappa:real`; `Y:idx->bool`;
        `si:beal_sector`; `s:real->bool`; `q:num`; `l:I->idx->B`] THEN
      ASM_REWRITE_TAC[hyp] THEN
      MP_TAC(el 5 (CONJUNCTS hyp))) THEN
    ASM_SMT_TAC[EVENTUALLY_MONO; beal_lm_saturation_labels;
      BEAL_SM_LAB_RING];
    BEAL_PROFILES_FIELD_TAC BEAL_SM_ZOOMING_INTERP_VIEW]);;

type_invention_error := false;;
