(* ========================================================================= *)
(* The setup of the warm comparisons: at a place, leaf packs at a depth and  *)
(* flag overlaps at given depths are available in every scaled model; a      *)
(* scene is prepared when they are available at all its small places; a      *)
(* prepared scene exists (from the jet law of the flag overlaps, which is    *)
(* the explicit hypothesis beal_jb_jet_api_flag_overlap (:B) (:I) k emb).    *)
(*                                                                           *)
(*   beal_sb_leaf_ready (:B) (:I) k s v l loss                               *)
(*                                 leaf packs at the depth l are available   *)
(*                                 in every scaled model at the place v      *)
(*   beal_sb_has_overlap (:B) (:I) k s v t U loss M                          *)
(*                                 flag overlaps at the depths t, U are      *)
(*                                 available in every scaled model at v, for *)
(*                                 the moduli that M divides                 *)
(*   beal_sb_prepared (:B) (:I) k s z                                        *)
(*                                 the scene z is prepared                   *)
(*                                 (BEAL_SB_PREPARED_LEAF, _FLAG_OVERLAP)    *)
(*   BEAL_SB_EXISTS_PREPARED_OF_LAWS                                         *)
(*                                 a prepared scene exists                   *)
(*                                                                           *)
(* Encoding (that of Beal/beal_jet_bounds_jet_laws.ml and                    *)
(* Beal/beal_spectral_bound_comparison.ml).                                  *)
(* - At the type complex. beal_sb_leaf_ready and beal_sb_has_overlap         *)
(*   quantify over ALL scaled models at the place v. A HOL formula cannot    *)
(*   quantify over types, so the three predicates have the arena type B and  *)
(*   the outer index type I of the models as PHANTOM arguments (the form of  *)
(*   beal_jb_jet_api_flag_overlap): the definitions have two set variables   *)
(*   bty:B->bool, ity:I->bool, which they do not use, and every use is at    *)
(*   the universal sets (:B) (:I). A scaled model at the type complex is     *)
(*   annotated (Z:(complex->B)#(I)net#(I->beal_lm)#(I->real)#(I->real))      *)
(*   with beal_sm_scaled_model k v kappa Z and &0 < kappa; the sector is si; *)
(*   the moduli are the m with ~(m = 0) and M divides m; that a leaf pack is *)
(*   available is ?lp. beal_sm_leaf_pack k Z kappa s si l loss lp and that a *)
(*   flag overlap is available is ?P. beal_sm_flag_overlap k v Z kappa s c d *)
(*   t U loss m P (the packs are data with validity predicates). The bodies  *)
(*   of the two definitions are literally the bodies of the two eventual     *)
(*   statements inside beal_jb_jet_api_flag_overlap.                         *)
(* - beal_sb_prepared (:B) (:I) k s z is the conjunction of its two          *)
(*   conditions, with the quantifier over v IN tr_arith_fin_place k /\       *)
(*   v IN beal_sb_scene_small z, and one projection per condition.           *)
(* - The jet laws. BEAL_SB_EXISTS_PREPARED_OF_LAWS has the law of the flag   *)
(*   overlaps as the explicit hypothesis                                     *)
(*   beal_jb_jet_api_flag_overlap (:B) (:I) k emb, for the family emb of the *)
(*   input; the law is the conclusion of BEAL_JETS_JETS_FLAG_OVERLAP of      *)
(*   Beal/beal_jet_bounds_local_jets.ml (whose hypotheses are                *)
(*   beal_spectral_field k, galois_extension (subfield_generated k {},k) I,  *)
(*   beal_spectral_place_emb k emb). No load cycle arises: the needs         *)
(*   closure of Beal/beal_jet_bounds_local_jets.ml does not contain this     *)
(*   file.                                                                   *)
(* - The statements with a scene are polymorphic in B and I; the files that  *)
(*   use them (Beal/beal_spectral_bound_markers.ml,                          *)
(*   Beal/beal_spectral_bound_exchange.ml,                                   *)
(*   Beal/beal_spectral_bound_warm_comparisons.ml) use them at the types of  *)
(*   their scaled models (in the last, those of its pricing system:          *)
(*   beal_wp_system (:B) (:I) k P).                                          *)
(* Lemmas: BEAL_SB_LEAF_READY, BEAL_SB_HAS_OVERLAP (the two propositions     *)
(* applied to one scaled model); BEAL_SB_HAS_OVERLAP_DIVIDES (the modulus    *)
(* may be replaced by a multiple).                                           *)
(* Inputs: Beal/beal_spectral_bound_discriminant.ml (BEAL_SB_EXISTS_COVERS;  *)
(* through it the scenes of Beal/beal_spectral_bound_comparison.ml),         *)
(* Beal/beal_jet_bounds_jet_laws.ml (beal_sm_leaf_pack,                      *)
(* beal_sm_flag_overlap, beal_jb_jet_api_flag_overlap); the jet laws         *)
(* (Beal/beal_jet_bounds_local_jets.ml).                                     *)
(* The proof of BEAL_SB_EXISTS_PREPARED_OF_LAWS. small from                  *)
(* BEAL_SB_EXISTS_COVERS; a bound b of the weights from                      *)
(* BEAL_SPECTRAL_INPUT_EXISTS_BOUND_W; t = max width (b / &2) + &1 (so the   *)
(* weights are below 2 t at every place); the law at (s,v,t) for every       *)
(* place v (BEAL_JB_JET_API_FLAG_OVERLAP): after unfolding, its two          *)
(* eventual statements are literally the eventual statements of              *)
(* beal_sb_leaf_ready in the depth l and of ?q. 0 < q /\                     *)
(* beal_sb_has_overlap .. q in the depth U; the loss by SKOLEM_THM; the      *)
(* conjunction over the finite set small (RH_PRICE_LIMIT_FORALL of           *)
(* Tensor/rh_price_limit.ml)                                                 *)
(* with the eventual statements &0 < l and t < U, t + b / &2 < U; a point    *)
(* of each (EVENTUALLY_HAPPENS, TRIVIAL_LIMIT_AT_POSINFINITY); the moduli    *)
(* q v by SKOLEM_THM; M = nproduct small q, positive (NPRODUCT_POS_LT) and   *)
(* a multiple of every q v with v IN small (NPRODUCT_DELETE); the scene      *)
(* (small,t,U,l,loss,M) by BEAL_SB_SCENE_TUPLE; beal_sb_prepared by          *)
(* unfolding, with BEAL_SB_HAS_OVERLAP_DIVIDES for the modulus.              *)
(* Arithmetic priority: real. Natural-number binders (m, M, N) annotated.    *)
(* ========================================================================= *)
(* Pruned for this repository: 9 of the 10 theorems of this file are kept.   *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_spectral_bound_discriminant.ml";;
needs "Beal/beal_jet_bounds_jet_laws.ml";;
needs "Beal/beal_jet_bounds_local_jets.ml";;     (* the jet laws *)
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Availability of the leaf packs and of the flag overlaps at a place, for   *)
(* every scaled model at that place.                                         *)
(* ------------------------------------------------------------------------- *)

(* Leaf packs are available at v. The quantifier over all scaled models at   *)
(* v ranges over the models with arena type B and outer index type I         *)
(* (phantom arguments, used at (:B) (:I)).                                   *)
let beal_sb_leaf_ready = new_definition
 `beal_sb_leaf_ready (bty:B->bool) (ity:I->bool) (k:complex ring)
                     (s:beal_input) (v:complex->bool) (l:real) (loss:real) <=>
    !kappa (Z:beal_sm_cx) si.
        beal_sm_scaled_model k v kappa Z /\ &0 < kappa
        ==> ?lp. beal_sm_leaf_pack k Z kappa s si l loss lp`;;

(* Flag overlaps are available at v, for the moduli that M divides *)
let beal_sb_has_overlap = new_definition
 `beal_sb_has_overlap (bty:B->bool) (ity:I->bool) (k:complex ring)
                      (s:beal_input) (v:complex->bool) (t:real) (U:real)
                      (loss:real) (M:num) <=>
    !kappa (Z:beal_sm_cx)
     (m:num) c d.
        beal_sm_scaled_model k v kappa Z /\ &0 < kappa /\
        ~(m = 0) /\ M divides m /\ &0 <= d
        ==> ?P. beal_sm_flag_overlap k v Z kappa s c d t U loss m P`;;

(* The scene z is prepared *)
let beal_sb_prepared = new_definition
 `beal_sb_prepared (bty:B->bool) (ity:I->bool) (k:complex ring)
                   (s:beal_input) (z:beal_sb_scene) <=>
    (!v. v IN tr_arith_fin_place k /\ v IN beal_sb_scene_small z
         ==> beal_sb_leaf_ready bty ity k s v (beal_sb_scene_low z)
                                (beal_sb_scene_loss z v)) /\
    (!v. v IN tr_arith_fin_place k /\ v IN beal_sb_scene_small z
         ==> beal_sb_has_overlap bty ity k s v (beal_sb_scene_t z)
                                 (beal_sb_scene_u z) (beal_sb_scene_loss z v)
                                 (beal_sb_scene_m z))`;;

let BEAL_SB_PREPARED_LEAF = prove
 (`!k s z.
        beal_sb_prepared (:B) (:I) k s z
        ==> (!v. v IN tr_arith_fin_place k /\ v IN beal_sb_scene_small z
                 ==> beal_sb_leaf_ready (:B) (:I) k s v (beal_sb_scene_low z)
                                        (beal_sb_scene_loss z v))`,
  ASM_SMT_TAC[beal_sb_prepared]);;

let BEAL_SB_PREPARED_FLAG_OVERLAP = prove
 (`!k s z.
        beal_sb_prepared (:B) (:I) k s z
        ==> (!v. v IN tr_arith_fin_place k /\ v IN beal_sb_scene_small z
                 ==> beal_sb_has_overlap (:B) (:I) k s v (beal_sb_scene_t z)
                       (beal_sb_scene_u z) (beal_sb_scene_loss z v)
                       (beal_sb_scene_m z))`,
  ASM_SMT_TAC[beal_sb_prepared]);;

(* The two propositions applied to one scaled model *)
let BEAL_SB_LEAF_READY = prove
 (`!k s v l loss kappa
    (Z:beal_sm_cx) si.
        beal_sb_leaf_ready (:B) (:I) k s v l loss /\
        beal_sm_scaled_model k v kappa Z /\ &0 < kappa
        ==> ?lp. beal_sm_leaf_pack k Z kappa s si l loss lp`,
  REWRITE_TAC[beal_sb_leaf_ready] THEN MESON_TAC[]);;

let BEAL_SB_HAS_OVERLAP = prove
 (`!k s v t U loss (M:num) kappa
    (Z:beal_sm_cx) (m:num) c d.
        beal_sb_has_overlap (:B) (:I) k s v t U loss M /\
        beal_sm_scaled_model k v kappa Z /\ &0 < kappa /\
        ~(m = 0) /\ M divides m /\ &0 <= d
        ==> ?P. beal_sm_flag_overlap k v Z kappa s c d t U loss m P`,
  REWRITE_TAC[beal_sb_has_overlap] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A prepared scene exists.                                                  *)
(* ------------------------------------------------------------------------- *)

(* The modulus of beal_sb_has_overlap may be replaced by a multiple *)
let BEAL_SB_HAS_OVERLAP_DIVIDES = prove
 (`!k s v t U loss (M:num) (N:num).
        beal_sb_has_overlap (:B) (:I) k s v t U loss M /\ M divides N
        ==> beal_sb_has_overlap (:B) (:I) k s v t U loss N`,
  ASM_SMT_TAC[beal_sb_has_overlap; DIVIDES_TRANS]);;

(* A prepared scene exists, with the jet law as the explicit hypothesis      *)
(* beal_jb_jet_api_flag_overlap (:B) (:I) k emb                              *)
let BEAL_SB_EXISTS_PREPARED_OF_LAWS = prove
 (`!k emb s.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_jb_jet_api_flag_overlap (:B) (:I) k emb
        ==> ?z. beal_sb_scene k s z /\ beal_sb_prepared (:B) (:I) k s z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_SB_EXISTS_COVERS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `small:(complex->bool)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL BEAL_SPECTRAL_INPUT_EXISTS_BOUND_W) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:real` (LABEL_TAC "bw")) THEN
  ABBREV_TAC
   `t = max (beal_band_width (beal_spectral_input_band s)) (b / &2) + &1` THEN
  SUBGOAL_THEN
   `beal_band_width (beal_spectral_input_band s) < t /\ b / &2 < t`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN tr_arith_fin_place k
        ==> beal_spectral_flag_w (beal_spectral_input_flag s v) / &2 < t`
  (LABEL_TAC "wt") THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN tr_arith_fin_place k
        ==> ?loss. eventually
                    (\l. beal_sb_leaf_ready (:B) (:I) k s v l loss)
                    at_posinfinity /\
                   eventually
                    (\U. ?q:num. 0 < q /\
                                 beal_sb_has_overlap (:B) (:I) k s v t U
                                                     loss q)
                    at_posinfinity`
  MP_TAC THENL
   [X_GEN_TAC `v:complex->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`s:beal_input`; `v:complex->bool`; `t:real`] o
      MATCH_MP BEAL_JB_JET_API_FLAG_OVERLAP) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; beal_sb_leaf_ready; beal_sb_has_overlap] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  GEN_REWRITE_TAC LAND_CONV [SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `loss:(complex->bool)->real` (LABEL_TAC "law")) THEN
  SUBGOAL_THEN
   `?l. &0 < l /\
        !v. v IN small
            ==> beal_sb_leaf_ready (:B) (:I) k s v l
                  ((loss:(complex->bool)->real) v)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[TRIVIAL_LIMIT_AT_POSINFINITY]
      (ISPEC `at_posinfinity` EVENTUALLY_HAPPENS)) THEN
    REWRITE_TAC[EVENTUALLY_AND] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[EVENTUALLY_AT_POSINFINITY];
      MATCH_MP_TAC RH_PRICE_LIMIT_FORALL THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?U. (t < U /\ t + b / &2 < U) /\
        !v. v IN small
            ==> ?q:num. 0 < q /\
                        beal_sb_has_overlap (:B) (:I) k s v t U
                          ((loss:(complex->bool)->real) v) q`
  (X_CHOOSE_THEN `U:real` (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC)) THENL
   [MATCH_MP_TAC(REWRITE_RULE[TRIVIAL_LIMIT_AT_POSINFINITY]
      (ISPEC `at_posinfinity` EVENTUALLY_HAPPENS)) THEN
    REWRITE_TAC[EVENTUALLY_AND] THEN CONJ_TAC THENL
     [REWRITE_TAC[EVENTUALLY_AT_POSINFINITY] THEN CONJ_TAC THENL
       [EXISTS_TAC `t + &1`; EXISTS_TAC `t + b / &2 + &1`] THEN
      REAL_ARITH_TAC;
      MATCH_MP_TAC RH_PRICE_LIMIT_FORALL THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  GEN_REWRITE_TAC LAND_CONV [SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `qq:(complex->bool)->num` (LABEL_TAC "ov")) THEN
  EXISTS_TAC
   `((small:(complex->bool)->bool),(t:real),(U:real),(l:real),
     (loss:(complex->bool)->real),
     nproduct small (qq:(complex->bool)->num)):beal_sb_scene` THEN
  ASM_REWRITE_TAC[BEAL_SB_SCENE_TUPLE; beal_sb_prepared;
    BEAL_SB_SCENE_CLAUSES] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    MATCH_MP_TAC NPRODUCT_POS_LT THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[];
    X_GEN_TAC `v:complex->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC BEAL_SB_HAS_OVERLAP_DIVIDES THEN
    ASM_SMT_TAC[divides; NPRODUCT_DELETE]]);;

type_invention_error := false;;
