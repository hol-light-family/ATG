(* ========================================================================= *)
(* The jet laws hold: every scaled model of a Galois number field has them.  *)
(* The six laws are stated as the two predicates of                          *)
(* Beal/beal_jet_bounds_jet_laws.ml, beal_jb_jet_api k v kappa Z (the five   *)
(* laws for ONE scaled model) and beal_jb_jet_api_flag_overlap (:B) (:I) k   *)
(* emb (the sixth law, at the type complex, with the types B, I of the       *)
(* scaled models as phantom arguments). That they hold is the two theorems   *)
(* of this file,                                                             *)
(*                                                                           *)
(*   BEAL_JETS_JETS              !(k:K ring) v kappa (Z:beal_sm).            *)
(*                                 galois_extension                          *)
(*                                   (subfield_generated k {},k) I /\        *)
(*                                 beal_sm_scaled_model k v kappa Z          *)
(*                                 ==> beal_jb_jet_api k v kappa Z           *)
(*   BEAL_JETS_JETS_FLAG_OVERLAP !k emb. beal_spectral_field k /\            *)
(*                                 galois_extension                          *)
(*                                   (subfield_generated k {},k) I /\        *)
(*                                 beal_spectral_place_emb k emb             *)
(*                                 ==> beal_jb_jet_api_flag_overlap          *)
(*                                       (:B) (:I) k emb                     *)
(*                                                                           *)
(* polymorphic in the type K of the number field (the first), the type B of  *)
(* the arena and the index type I. The statements are the ones given in the  *)
(* head of Beal/beal_jet_bounds_jet_laws.ml, which the files above cite. NO  *)
(* HYPOTHESIS BEYOND THESE: the first needs no embedding datum and no        *)
(* hypothesis on the real places (number_field k and the place come from     *)
(* beal_sm_scaled_model); the second has the typing of the family emb of the *)
(* inputs.                                                                   *)
(*                                                                           *)
(* HOW THE LAWS ARE USED (see the head of Beal/beal_jet_bounds_jet_laws.ml). *)
(*  1. A statement that uses them has the typing only (number_field k or     *)
(*     beal_spectral_field k, galois_extension (subfield_generated k {},k)   *)
(*     I, the scaled models, beal_spectral_place_emb k emb where the sixth   *)
(*     law is used).                                                         *)
(*  2. In its proof the law of the taper packs is BEAL_JB_JET_API_TAPER      *)
(*     (MATCH_MP BEAL_JETS_JETS (CONJ galois model)) applied to the          *)
(*     hypotheses, likewise the other four; the sixth law is                 *)
(*     BEAL_JB_JET_API_FLAG_OVERLAP (MATCH_MP BEAL_JETS_JETS_FLAG_OVERLAP    *)
(*     (typing)) at the types B, I of the scaled models of that file.        *)
(*  3. The file has the needs line of this file. In some files an auxiliary  *)
(*     lemma .._OF_LAWS with the explicit hypothesis beal_jb_jet_api k v     *)
(*     kappa Z (or for all models, or beal_jb_jet_api_flag_overlap (:B) (:I) *)
(*     k emb) gives the statement by MATCH_MP with these laws.               *)
(* NO LOAD CYCLE: the files that this file needs, directly or through        *)
(* others, contain none of the files that have the needs line of this file   *)
(* (Beal/beal_calibration_taper_thermal.ml, _taper.ml, _sweep_tag.ml,        *)
(* _sweep.ml, _calibrate.ml;                                                 *)
(* Beal/beal_neutral_substitution_denominator_cost.ml, _transmission.ml,     *)
(* _tile.ml, _gap.ml and Beal/beal_neutral_substitution.ml;                  *)
(* Beal/beal_spectral_bound_setup.ml, _markers.ml, _warm_comparisons.ml,     *)
(* _inequality.ml).                                                          *)
(*                                                                           *)
(* THE PROOF. BEAL_JETS_JETS_LOWER is the lower jet interface                *)
(* beal_jets_lower at the type R := ((int->cp)#K->int)->bool of the ring of  *)
(* the constructed prism, from BEAL_JETS_LOWER of Beal/beal_jets_lower.ml    *)
(* with the witness beal_jets_fontaine_prism k p av and BEAL_JETS_PRISMS of  *)
(* Beal/beal_jets_prism_construction.ml. Then each law (named here by its    *)
(* projection BEAL_JB_JET_API_...) is the theorem that has the hypothesis    *)
(* beal_jets_lower, at that type R (the phantom type R of beal_jets_lower in *)
(* these theorems is instantiated before they are matched):                  *)
(*   _TAPER                  BEAL_JETS_TAPER                                 *)
(*   _SWEEP                  BEAL_JETS_SWEEP                                 *)
(*   _REALIZES_PROFILE_FROB  BEAL_JETS_REALIZES_PROFILE_FROB_IFF (left to    *)
(*                           right)                                          *)
(*   _FEEDS_FROB             BEAL_JETS_FEEDS_FROB                            *)
(*   _COVERS                 BEAL_JETS_COVERS                                *)
(*   _FLAG_OVERLAP           BEAL_JETS_FLAG_OVERLAP                          *)
(* These six stand, in this order, in Beal/beal_jet_bounds_taper.ml,         *)
(* Beal/beal_jet_bounds_sweep.ml, Beal/beal_jet_bounds_frobenius.ml (two),   *)
(* Beal/beal_jet_bounds_cover.ml, Beal/beal_jet_bounds_flag_overlap.ml.      *)
(* Inputs: Beal/beal_jet_bounds_jet_laws.ml (the two predicates),            *)
(* Beal/beal_profile_rules.ml, Beal/beal_jets_prism_construction.ml          *)
(* (BEAL_JETS_PRISMS), Beal/beal_jets_lower.ml (BEAL_JETS_LOWER), the files  *)
(* of the six theorems named above (Beal/beal_jet_bounds_frobenius.ml        *)
(* through Beal/beal_jet_bounds_cover.ml), Beal/beal_profile_existence.ml    *)
(* (the profile laws; it is loaded through the files below too).             *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_jet_bounds_jet_laws.ml";;
needs "Beal/beal_profile_rules.ml";;
needs "Beal/beal_jets_prism_construction.ml";;
needs "Beal/beal_jets_lower.ml";;
needs "Beal/beal_jet_bounds_taper.ml";;
needs "Beal/beal_jet_bounds_sweep.ml";;
needs "Beal/beal_jet_bounds_flag_overlap.ml";;
needs "Beal/beal_jet_bounds_cover.ml";;
needs "Beal/beal_profile_existence.ml";;      (* the profile laws *)
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The lower jet interface of a Galois number field.                         *)
(* ------------------------------------------------------------------------- *)

(* The lower jet interface at the type R of the ring of the constructed      *)
(* prism (the first step of the two proofs below)                            *)
let BEAL_JETS_JETS_LOWER = prove
 (`!(k:K ring).
        number_field k /\ galois_extension (subfield_generated k {},k) I
        ==> beal_jets_lower (:((int->cp)#K->int)->bool) (:B) (:I) k`,
  ASM_SMT_TAC[BEAL_JETS_LOWER; BEAL_JETS_PRISMS]);;

(* ------------------------------------------------------------------------- *)
(* The jet laws.                                                             *)
(* ------------------------------------------------------------------------- *)

(* Every scaled model of a Galois number field has the five jet laws (from   *)
(* BEAL_JETS_TAPER, BEAL_JETS_SWEEP, BEAL_JETS_REALIZES_PROFILE_FROB_IFF,    *)
(* BEAL_JETS_FEEDS_FROB, BEAL_JETS_COVERS)                                   *)
let BEAL_JETS_JETS = prove
 (`!(k:K ring) v kappa (Z:beal_sm).
        galois_extension (subfield_generated k {},k) I /\
        beal_sm_scaled_model k v kappa Z
        ==> beal_jb_jet_api k v kappa Z`,
  let inst = INST_TYPE [`:((int->cp)#K->int)->bool`,`:R`] in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  REWRITE_TAC[beal_jb_jet_api] THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC(inst BEAL_JETS_TAPER) THEN
    EXISTS_TAC `kappa:real` THEN ASM_SIMP_TAC[BEAL_JETS_JETS_LOWER];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC(inst BEAL_JETS_SWEEP) THEN
    EXISTS_TAC `kappa:real` THEN ASM_SIMP_TAC[BEAL_JETS_JETS_LOWER];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`;
      `W:beal_sm_world`; `c:beal_cut`; `g:real->real`;
      `x:beal_sm_iota->beal_sm_samples->K`]
      (inst BEAL_JETS_REALIZES_PROFILE_FROB_IFF)) THEN
    ASM_SIMP_TAC[BEAL_JETS_JETS_LOWER];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC(inst BEAL_JETS_FEEDS_FROB) THEN
    MAP_EVERY EXISTS_TAC [`kappa:real`; `a:real`; `t:real`] THEN
    ASM_SIMP_TAC[BEAL_JETS_JETS_LOWER];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC(inst BEAL_JETS_COVERS) THEN
    ASM_SMT_TAC[BEAL_JETS_JETS_LOWER]]);;

(* The sixth jet law, at the types B, I of the scaled models (from           *)
(* BEAL_JETS_FLAG_OVERLAP)                                                   *)
let BEAL_JETS_JETS_FLAG_OVERLAP = prove
 (`!k emb.
        beal_spectral_field k /\
        galois_extension (subfield_generated k {},k) I /\
        beal_spectral_place_emb k emb
        ==> beal_jb_jet_api_flag_overlap (:B) (:I) k emb`,
  ASM_SMT_TAC[BEAL_SPECTRAL_FIELD_NUMBER_FIELD; BEAL_JETS_JETS_LOWER;
    beal_jb_jet_api_flag_overlap; BEAL_JETS_FLAG_OVERLAP]);;

type_invention_error := false;;
