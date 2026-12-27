(* ========================================================================= *)
(* The leaf pack. For a ready frame of a scaled model and a fold of the band *)
(* of the input that is active at depth 1 and scale 1/2, the marker of depth *)
(* 1 of the frame is a leaf pack at the modulus p^n (n = beal_jets_budget_n  *)
(* b): its capacity is [K:Q] len t - 2 loss, and a tuple that has it         *)
(* supplies the ordinary window of height t on the half-scaled band at every *)
(* conjugate. Hence, for an available prism, every scaled model at the place *)
(* has leaf packs for all large t, with the same loss.                       *)
(*                                                                           *)
(*   BEAL_JETS_READY_LEAF_PACK   the leaf pack of a ready frame              *)
(*   BEAL_JETS_EVENTUALLY_LEAF   leaf packs for all large t                  *)
(*                                                                           *)
(* Encoding (Beal/beal_jet_bounds_mark.ml, Beal/beal_jet_bounds_bridge.ml,   *)
(* Beal/beal_jet_bounds_jet_laws.ml).                                        *)
(* - The input s puts the file at the type complex with THE PLACE DATUM OF   *)
(*   THE INPUT (\x. x, emb v). The scaled model is Z (its type written out:  *)
(*   the abbreviation beal_sm has the type variable K) with                  *)
(*   beal_sm_scaled_model k v kappa Z; the frame is tt with beal_jets_frame  *)
(*   (beal_sm_series Z) k p (emb v) P b tt, where p is                       *)
(*   tr_arith_fin_place_res_prime k v; that the frame is ready is            *)
(*   beal_jets_ready k v (\x. x) kappa Z b tt: the model block of            *)
(*   Beal/beal_jet_bounds_bridge.ml at the datum of the input, with the      *)
(*   complex block of Beal/beal_jet_bounds_mark.ml.                          *)
(* - That the fold ff is active at depth 1 and scale 1/2 is                  *)
(*   beal_jets_fold_active k p (emb v) s ff P b 1 g t (&1 / &2), with the    *)
(*   strips g D typed on the parts of the fold; the loss of the fold is      *)
(*   beal_jets_fold_loss k p (emb v) s ff P.                                 *)
(* - That there is a leaf pack is ?lp. beal_sm_leaf_pack k Z kappa s si t    *)
(*   loss lp (the pack is the pair (N,probe); the predicate contains         *)
(*   &0 < kappa). The proof takes N = p EXP beal_jets_budget_n b and the     *)
(*   marker beal_jets_frame_mark (beal_sm_series Z) k p s P b tt ff si 1 g   *)
(*   on the family of the pack.                                              *)
(* - That the prism P is available is beal_jets_available (:B) (:I) k v      *)
(*   (\x. x) (emb v) P at the types B, I of the scaled models of the         *)
(*   statement (see the head of Beal/beal_jet_bounds_lower.ml); the          *)
(*   statement under eventually quantifies over the scaled models of these   *)
(*   types, as beal_jb_jet_api_flag_overlap of                               *)
(*   Beal/beal_jet_bounds_jet_laws.ml does: the conclusion of                *)
(*   BEAL_JETS_EVENTUALLY_LEAF is literally the first eventual statement of  *)
(*   that law.                                                               *)
(* - That k is Galois over Q is galois_extension (subfield_generated k {},k) *)
(*   I.                                                                      *)
(* - The profile laws: the proof of BEAL_JETS_READY_LEAF_PACK uses           *)
(*   BEAL_SM_REALIZES_PROFILE_OF_COVER, which has the hypothesis             *)
(*   beal_sm_window_laws k v kappa Z. The statements have the typing only,   *)
(*   and the proof takes the window laws of Z by MATCH_MP BEAL_PROFILES_LAWS *)
(*   (typing of Z).                                                          *)
(* - Typing is explicit: the complex block, the model block, the fold, the   *)
(*   strips g D.                                                             *)
(* Inputs: Beal/beal_jet_bounds_mark.ml (BEAL_JETS_FRAME_MARK, _MARK_LE,     *)
(* _CAP_MARK, beal_jets_fold_active, BEAL_JETS_FOLD_EVENTUALLY_ACTIVE,       *)
(* beal_jets_fold_loss; through it Beal/beal_jet_bounds_bridge.ml:           *)
(* beal_jets_ready, BEAL_JETS_READY_IFF_REALIZES_PROFILE,                    *)
(* BEAL_JETS_SCALED_WIN, Beal/beal_jet_bounds_lower.ml:                      *)
(* beal_jets_available, and the folds: BEAL_JETS_FOLD_TILE_COVER),           *)
(* Beal/beal_jet_bounds_jet_laws.ml (beal_sm_leaf_pack),                     *)
(* Beal/beal_profile_existence.ml (the profile laws).                        *)
(* Tools of the proof of BEAL_JETS_EVENTUALLY_LEAF, used in                  *)
(* Beal/beal_jet_bounds_flag_overlap.ml too: beal_jb_leaf_frame_tm,          *)
(* BEAL_JB_LEAF_BUDGET_TAC, BEAL_JB_LEAF_FRAME_TAC.                          *)
(* Arithmetic priority: real. No natural-number binder (the depth is the     *)
(* numeral 1).                                                               *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_jet_bounds_mark.ml";;
needs "Beal/beal_jet_bounds_jet_laws.ml";;
needs "Beal/beal_profile_existence.ml";;      (* the profile laws *)
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The leaf pack of a ready frame.                                           *)
(* ------------------------------------------------------------------------- *)

let BEAL_JETS_READY_LEAF_PACK = prove
 (`!k emb s v kappa
    (Z:beal_sm_cx)
    (P:beal_prism_cx)
    b tt ff g t si.
        beal_spectral_field k /\ beal_spectral_place_emb k emb /\
        beal_spectral_input k emb s /\ v IN tr_arith_fin_place k /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) (emb v) P /\
        galois_extension (subfield_generated k {},k) I /\
        beal_sm_scaled_model k v kappa Z /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame (beal_sm_series Z) k (tr_arith_fin_place_res_prime k v) (emb v) P b tt /\
        beal_jets_ready k v (\x. x) kappa Z b tt /\
        beal_jets_fold (tr_arith_fin_place_res_prime k v) (beal_spectral_input_band s) ff /\
        (!D. D IN beal_jets_fold_parts ff ==> beal_jets_strip b (g D)) /\
        beal_jets_fold_active k (tr_arith_fin_place_res_prime k v) (emb v) s ff P b 1 g t (&1 / &2)
        ==> ?lp. beal_sm_leaf_pack k Z kappa s si t
                   (beal_jets_fold_loss k (tr_arith_fin_place_res_prime k v) (emb v) s ff P) lp`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  MP_TAC(ISPECL [`k:complex ring`; `v:complex->bool`]
    TR_ARITH_FIN_PLACE_RES_PRIME) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `~(tr_arith_fin_place_res_prime (k:complex ring) v EXP
      beal_jets_budget_n b = 0)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `beal_place_abs_emb k v (\x:complex. x) (emb v)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PLACE_ABS_EMB_ID; beal_spectral_field; beal_spectral_place_emb];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_FOLD_FINITE_PARTS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_FOLD_FINITE_SHIFTS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [beal_jets_ready]) THEN
  MP_TAC(INST [`1`,`j:num`] (SPEC_ALL (ISPEC `beal_sm_series (Z:beal_sm_cx)`
    BEAL_JETS_FRAME_MARK))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "mk") THEN
  USE_THEN "mk" (ASSUME_TAC o MATCH_MP BEAL_PC_B_PROBE_GROUPS) THEN
  USE_THEN "mk" (fun th -> EXISTS_TAC
    (mk_pair(`tr_arith_fin_place_res_prime (k:complex ring) v EXP
              beal_jets_budget_n b`,rand(concl th)))) THEN
  ASM_REWRITE_TAC[beal_sm_leaf_pack; BEAL_SM_LEAF_PACK_CLAUSES] THEN
  USE_THEN "mk" (fun th -> REWRITE_TAC[MATCH_MP BEAL_PC_B_PROBE_RAW th;
                                       MATCH_MP BEAL_PC_B_PROBE_FLOOR th]) THEN
  CONJ_TAC THENL
   [(* the capacity, by BEAL_JETS_FRAME_CAP_MARK *)
    REWRITE_TAC[GSYM BEAL_SM_SERIES_U] THEN
      MATCH_MP_TAC BEAL_ASYM_EQ_TRANS THEN
      W(fun (asl,w) ->
         let args = snd(strip_comb(rand(rator(lhand(snd(dest_exists w)))))) in
         EXISTS_TAC (list_mk_icomb "beal_pc_probe_len"
                      [el 0 args; el 1 args; el 2 args; el 3 args])) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC BEAL_PC_PROBE_CAP_ZERO THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "mk" (fun th -> FIRST_ASSUM(fun se ->
        MP_TAC(MATCH_MP BEAL_PC_B_PROBE_LEN_RAW (CONJ se th)))) THEN
      MP_TAC(INST [`1`,`j:num`; `&1 / &2`,`x:real`] (SPEC_ALL (ISPEC
        `beal_sm_series (Z:beal_sm_cx)` BEAL_JETS_FRAME_CAP_MARK))) THEN
      ASM_REWRITE_TAC[ARITH] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
      ASM_SMT_TAC[];
    ALL_TAC] THEN
  (* the supply, by BEAL_SM_REALIZES_PROFILE_OF_COVER *)
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xi") (CONJUNCTS_THEN2
    (LABEL_TAC "xt") (CONJUNCTS_THEN2 (LABEL_TAC "xa") (CONJUNCTS_THEN2
    (LABEL_TAC "hp") ASSUME_TAC)))) THEN
  SUBGOAL_THEN
   `beal_spectral_input_slot_ix s ta IN beal_spectral_input_rows s`
  ASSUME_TAC THENL [ASM_SMT_TAC[BEAL_SPECTRAL_INPUT_SLOT_IX]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PROFILES_LAWS) THEN
  USE_THEN "mk" (fun mk -> USE_THEN "hp" (fun hp ->
    ASSUME_TAC(CONJUNCT1(MATCH_MP BEAL_PC_PROBE_NORMAL
      (CONJ (MATCH_MP BEAL_PC_B_PROBE_RAW mk)
            (REWRITE_RULE[beal_pc_world_has] hp)))))) THEN
  W(fun (asl,w) ->
     let args = snd(strip_comb w) in
     MP_TAC(ISPECL
      [`k:complex ring`; `v:complex->bool`; `kappa:real`; el 1 args;
       el 2 args; el 3 args; el 4 args;
       `{(D:beal_band,m:num) | D IN beal_jets_fold_parts ff /\
                               m IN beal_jets_fold_shifts ff D}`;
       `\(i:beal_band#num) r.
           (g:beal_band->real->real) (FST i)
             (r / beal_jets_freq (k:complex ring) v kappa (SND i))`;
       el 5 args] BEAL_SM_REALIZES_PROFILE_OF_COVER)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[FORALL_PAIR_THM; EXISTS_PAIR_THM; IN_ELIM_PAIR_THM] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_PRODUCT_DEPENDENT];
    (* the pieces are realized (BEAL_JETS_READY_IFF_REALIZES_PROFILE) *)
    MAP_EVERY X_GEN_TAC [`D:beal_band`; `m:num`] THEN STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o SPECL [`D:beal_band`; `m:num`] o
        MATCH_MP BEAL_JETS_FOLD_ACTIVE_SHIFTS_OK) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      W(fun (asl,w) ->
        let args = snd(strip_comb w) in
        let xj = rator(rator(rand(snd(dest_abs(snd(dest_abs(el 5 args))))))) in
        USE_THEN "mk" (fun mk ->
          let margs = snd(strip_comb(rand(concl mk))) in
          MP_TAC(ISPECL
           [`k:complex ring`; `v:complex->bool`; `\x:complex. x`;
            `(emb:(complex->bool)->complex->real) v`; `kappa:real`; el 1 args;
            el 4 margs; el 5 margs; el 6 margs; el 2 args; el 3 args; `m:num`;
            `ta:complex->complex`; `(g:beal_band->real->real) D`; xj]
           BEAL_JETS_READY_IFF_REALIZES_PROFILE))) THEN
      ASM_SIMP_TAC[BEAL_CUT_FULL_I; BEAL_CUT_FULL_J] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
       `beal_jets_branch k (\x. x) m ta IN beal_jets_slot k /\
        FST (beal_jets_branch k (\x. x) m ta) = m`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[BEAL_JETS_BRANCH]; ALL_TAC] THEN
      REWRITE_TAC[GSYM beal_jets_branch] THEN
      W(fun (asl,w) ->
        let args = snd(strip_comb w) in
        SUBGOAL_THEN
         (list_mk_icomb "beal_pc_b_probe"
            [el 0 args; `si:beal_sector`; el 1 args; el 4 args])
        (LABEL_TAC "jt") THENL
         [ASM_SIMP_TAC[BEAL_JETS_FRAME_JET];
          ALL_TAC] THEN
        MP_TAC(ISPECL
         [el 0 args; el 1 args; el 2 args; `si:beal_sector`; el 4 args;
          el 5 args] BEAL_PC_WORLD_SUPPLIES_FULL)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    (* by BEAL_JETS_FRAME_MARK_LE and BEAL_PC_B_PROBE_HAS_PULL *)
    USE_THEN "mk" (fun mk ->
        let margs = snd(strip_comb(rand(concl mk))) in
        MP_TAC(ISPECL (margs @ [rand(concl mk)]) BEAL_JETS_FRAME_MARK_LE)) THEN
      ASM_REWRITE_TAC[BEAL_PC_PROBE_LE_REFL] THEN
      DISCH_THEN(MP_TAC o SPECL [`D:beal_band`; `m:num`; `ta:complex->complex`]) THEN
      ASM_REWRITE_TAC[beal_pc_probe_le] THEN
      USE_THEN "hp" (fun hp ->
        DISCH_THEN(MP_TAC o C MATCH_MP (REWRITE_RULE[beal_pc_world_has] hp))) THEN
      W(fun (asl,w) ->
        let a = lhand w in
        let y = rand a and ww = rand(rator a) in
        let pargs = snd(strip_comb(rator(rator a))) in
        MP_TAC(REWRITE_RULE[beal_pc_world_has] (ISPECL
         [el 0 pargs; ww; el 1 pargs; el 2 pargs; el 3 pargs; el 4 pargs;
          el 5 pargs; y] BEAL_PC_B_PROBE_HAS_PULL))) THEN
      ASM_SIMP_TAC[BEAL_JETS_FRAME_ENTRY; beal_pc_world_has; beal_jets_frame_push;
        beal_jets_frame_global; beal_jets_frame_entry; TR_BASIC_IXAPP_IXFUN;
        BEAL_SPECTRAL_INPUT_ROWS_FINITE];
    MAP_EVERY X_GEN_TAC [`D:beal_band`; `m:num`] THEN STRIP_TAC THEN
      MATCH_MP_TAC BEAL_PROF_WINDOW_TO_RADIAL THEN
      MATCH_MP_TAC BEAL_JETS_SCALED_WIN THEN
      EXISTS_TAC `b:beal_budget` THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[BEAL_PROF_WINDOW_TO_RADIAL; BEAL_BAND_WINDOW_UP];
    (* the cover, by cases r in the scaled band *)
    X_GEN_TAC `r:real` THEN DISCH_TAC THEN
      SUBGOAL_THEN `&0 < kappa / &2` ASSUME_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN
       `!m:num. &0 < &(tr_arith_fin_place_res_prime (k:complex ring) v) pow m`
      ASSUME_TAC THENL
       [ASM_SMT_TAC[REAL_POW_LT; PRIME_IMP_NZ];
        ALL_TAC] THEN
      ASM_CASES_TAC
       `r IN beal_band_set
               (beal_band_scale (beal_spectral_input_band s) (kappa / &2))`
      THENL
       [MP_TAC(SPECL [`beal_spectral_input_band s`; `kappa / &2`; `r:real`]
          BEAL_BAND_MEM_SCALE) THEN
        ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
        MP_TAC(SPECL
         [`tr_arith_fin_place_res_prime (k:complex ring) v`;
          `beal_spectral_input_band s`; `ff:beal_fold`; `r / (kappa / &2)`]
         BEAL_JETS_FOLD_TILE_COVER) THEN
        ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `D:beal_band` THEN
        MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m:num` THEN
        STRIP_TAC THEN ASM_SIMP_TAC[BEAL_BAND_UP_OF_MEM] THEN
        SUBGOAL_THEN
         `(g:beal_band->real->real) D
            (r / beal_jets_freq (k:complex ring) v kappa m) = t`
        SUBST1_TAC THENL
         [MATCH_MP_TAC BEAL_JETS_STRIP_FLAT_OF_MEM THEN
          EXISTS_TAC `beal_band_scale D (&1 / &2)` THEN CONJ_TAC THENL
           [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP BEAL_JETS_FOLD_ACTIVE_FLAT) THEN
            ASM_REWRITE_TAC[];
            ALL_TAC] THEN
          SIMP_TAC[BEAL_BAND_MEM_SCALE; REAL_ARITH `&0 < &1 / &2`] THEN
          FIRST_X_ASSUM(MP_TAC o check (fun th ->
            free_in `beal_jets_tile` (concl th))) THEN
          ASM_SIMP_TAC[beal_jets_tile; beal_jets_factor; beal_jets_freq; BEAL_BAND_MEM_SCALE] THEN
          MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
          FIRST_X_ASSUM(MP_TAC o SPEC `m:num`) THEN
          UNDISCH_TAC `&0 < kappa` THEN CONV_TAC REAL_FIELD;
          FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_JETS_FOLD_ACTIVE_POS) THEN
          REAL_ARITH_TAC];
        MP_TAC(SPECL
         [`tr_arith_fin_place_res_prime (k:complex ring) v`;
          `beal_spectral_input_band s`; `ff:beal_fold`;
          `beal_band_lo (beal_spectral_input_band s)`]
         BEAL_JETS_FOLD_TILE_COVER) THEN
        ASM_REWRITE_TAC[BEAL_BAND_LO_MEM] THEN
        MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `D:beal_band` THEN
        MATCH_MP_TAC MONO_EXISTS THEN ASM_SMT_TAC[BEAL_BAND_UP_OF_NOT_MEM;
          BEAL_JETS_STRIP_NONNEG]]]);;

(* The frame variable tt of the scaled models over B, I, its type written    *)
(* out (used with the two tactics below, here and in                         *)
(* Beal/beal_jet_bounds_flag_overlap.ml)                                     *)
let beal_jb_leaf_frame_tm =
   `tt:(I#(B)beal_lm_iota->(idx)ring)#(I#(B)beal_lm_iota->idx->idx)#
        (R->I#(B)beal_lm_iota->idx)#
        (beal_sector->(real->real)->
         (B,I#(B)beal_lm_iota)beal_pc_world->
         (I#(B)beal_lm_iota->(B,I#(B)beal_lm_iota)beal_pc_samples->idx)->
         bool)#
        (num#(complex->complex)->beal_sector->(real->real)->
         (B,I#(B)beal_lm_iota)beal_pc_world->
         (I#(B)beal_lm_iota->(B,I#(B)beal_lm_iota)beal_pc_samples->idx)->
         bool)`;;

(* a valid budget b from the thresholds E0, m0, n0 of an ample statement     *)
(* that is the antecedent of the goal                                        *)
let BEAL_JB_LEAF_BUDGET_TAC : tactic =
  DISCH_THEN(X_CHOOSE_THEN `E0:real` (X_CHOOSE_THEN `m0:num`
    (X_CHOOSE_THEN `n0:num` MP_TAC))) THEN
  MP_TAC(ISPECL
   [`tr_arith_fin_place_res_prime (k:complex ring) v`; `E0:real`; `m0:num`;
    `n0:num`] BEAL_JETS_EXISTS_BUDGET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:beal_budget` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(MP_TAC o SPEC `b:beal_budget`) THEN ASM_REWRITE_TAC[];;

(* a frame tt for the budget b, by BEAL_JETS_AVAILABLE_FRAME at the place    *)
(* datum of the input                                                        *)
let BEAL_JB_LEAF_FRAME_TAC : tactic =
  MP_TAC(INST [`\x:complex. x`,`e:complex->complex`;
               `(emb:(complex->bool)->complex->real) v`,`av:complex->real`]
    (SPEC_ALL (ISPEC `k:complex ring` BEAL_JETS_AVAILABLE_FRAME))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN beal_jb_leaf_frame_tm STRIP_ASSUME_TAC);;

(* For an available prism: leaf packs for all large t, with the same loss *)
let BEAL_JETS_EVENTUALLY_LEAF = prove
 (`!k emb s v
    (P:beal_prism_cx)
    ff.
        beal_spectral_field k /\ beal_spectral_place_emb k emb /\
        beal_spectral_input k emb s /\ v IN tr_arith_fin_place k /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) (emb v) P /\
        galois_extension (subfield_generated k {},k) I /\
        beal_jets_available (:B) (:I) k v (\x. x) (emb v) P /\
        beal_jets_fold (tr_arith_fin_place_res_prime k v) (beal_spectral_input_band s) ff
        ==> eventually
             (\t. !kappa
                   (Z:beal_sm_cx)
                   si.
                     beal_sm_scaled_model k v kappa Z /\ &0 < kappa
                     ==> ?lp. beal_sm_leaf_pack k Z kappa s si t
                                (beal_jets_fold_loss k (tr_arith_fin_place_res_prime k v) (emb v) s ff P) lp)
             at_posinfinity`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  MP_TAC(ISPECL [`k:complex ring`; `v:complex->bool`]
    TR_ARITH_FIN_PLACE_RES_PRIME) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* eventually the fold is active at depth 1 and scale 1/2 *)
  MP_TAC(INST [`1`,`j:num`; `&1 / &2`,`x:real`]
    (SPEC_ALL BEAL_JETS_FOLD_EVENTUALLY_ACTIVE)) THEN
  ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV(LAND_CONV REAL_RAT_REDUCE_CONV)) THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `t:real` THEN REWRITE_TAC[BEAL_JETS_AMPLE_EVENTUALLY] THEN
  (* a valid budget b and a frame tt *)
  BEAL_JB_LEAF_BUDGET_TAC THEN
  DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  BEAL_JB_LEAF_FRAME_TAC THEN
  MATCH_MP_TAC BEAL_JETS_READY_LEAF_PACK THEN
  ASM_SMT_TAC[beal_jets_ready; BEAL_JETS_STRIP_RECT]);;

type_invention_error := false;;
