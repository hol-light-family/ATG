(* ========================================================================= *)
(* SATURATION OF ORDINARY WINDOWS ON CONJUGATES. A low window realized at    *)
(* all conjugates of a value is realized at all conjugates at every          *)
(* iterated Frobenius shift; a rectangle on a period realized at all         *)
(* conjugates gives the exact tap modulo p at its height; and so do          *)
(* rectangles on finitely many bands whose p-power multiples cover the       *)
(* frequencies (the law covers of the jet laws, here with the hypothesis     *)
(* beal_jets_lower).                                                         *)
(*                                                                           *)
(* Theorems: BEAL_JETS_REALIZES_PROFILE_ITER, BEAL_JETS_PERIOD_AT,           *)
(* BEAL_JETS_COVERS. The file has no definition.                             *)
(*                                                                           *)
(* Encoding (Beal/beal_jet_bounds_jet_laws.ml, the law covers:               *)
(* BEAL_JB_JET_API_COVERS; Beal/beal_jet_bounds_frobenius.ml).               *)
(* - The scaled model is Z:beal_sm with beal_sm_scaled_model k v kappa Z;    *)
(*   an element of the Galois group is sg IN group_carrier (galois_group     *)
(*   (subfield_generated k {},k) I) and its action on a value x is           *)
(*   \z w. sg (x z w); the full cut of the sector si is beal_cut_full si;    *)
(*   the exact tap modulo p at the height t is beal_pc_world_at              *)
(*   (beal_sm_series Z) W (beal_cone_up t) (\z w. beal_stap_mod_map k        *)
(*   (tr_arith_fin_place_res_prime k v) (x z w)); a power of p with a        *)
(*   natural exponent is pow, with an integer exponent zpow; a period is     *)
(*   beal_jets_period (tr_arith_fin_place_res_prime k v) D.                  *)
(* - The index set of BEAL_JETS_COVERS is a finite set Y of idx and          *)
(*   D:idx->beal_band is used on Y, as in the law covers of                  *)
(*   beal_jb_jet_api.                                                        *)
(* - The hypothesis on the lower bounds is beal_jets_lower (:R) (:B) (:I) k; *)
(*   that k is a Galois extension of the rationals is                        *)
(*   galois_extension (subfield_generated k {},k) I.                         *)
(* - THE PROFILE LAWS: the statements have no hypothesis for them. The       *)
(*   proof of BEAL_JETS_COVERS applies BEAL_SM_REALIZES_PROFILE_OF_COVER of  *)
(*   Beal/beal_scaled_model_profile_closure.ml, which has the window laws    *)
(*   of the model as a hypothesis: they are BEAL_PROFILES_LAWS of            *)
(*   Beal/beal_profile_existence.ml, loaded here (no load cycle).            *)
(* - BEAL_JETS_COVERS is the statement from which                            *)
(*   Beal/beal_jet_bounds_local_jets.ml proves the law covers of             *)
(*   beal_jb_jet_api: it has the hypotheses of that law in the same form,    *)
(*   the hypothesis beal_jets_lower, the Galois hypothesis and the scaled    *)
(*   model.                                                                  *)
(* - The integrality of x is a hypothesis of the three statements, as in     *)
(*   the law covers (it also follows from the hypothesis on the conjugates   *)
(*   at the unit of the Galois group; in BEAL_JETS_COVERS the set Y is not   *)
(*   empty because the bands cover).                                         *)
(* Inputs: Beal/beal_jet_bounds_frobenius.ml                                 *)
(* (BEAL_JETS_REALIZES_PROFILE_FROB_IFF; through it                          *)
(* Beal/beal_jet_bounds_requests.ml, Beal/beal_jet_bounds_bridge.ml:         *)
(* BEAL_JETS_AVAILABLE, BEAL_JETS_READY_OF_REALIZES_PROFILE,                 *)
(* BEAL_JETS_FRAME_SUPPLY_LIT), Beal/beal_jet_bounds_separation.ml           *)
(* (BEAL_JETS_FRAME_JOINT_UNRAM; through it Beal/beal_jet_bounds_aligned.ml, *)
(* Beal/beal_jet_bounds_jet.ml: BEAL_JETS_FRAME_LIT_BLOCK),                  *)
(* Beal/beal_profile_existence.ml (the profile laws).                        *)
(* Auxiliary: the lemma BEAL_JB_COVER_GROUPS (the additive groups of the     *)
(* residue rings modulo a power of a prime are finite abelian groups) and a  *)
(* type abbreviation for the quotations of the proofs                        *)
(* (beal_jb_cover_frame, removed again at the end of the file).              *)
(* Arithmetic priority: real. The natural-number binder n of                 *)
(* BEAL_JETS_REALIZES_PROFILE_ITER and the integer n of BEAL_JETS_COVERS     *)
(* are annotated.                                                            *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_jet_bounds_frobenius.ml";;
needs "Beal/beal_jet_bounds_separation.ml";;
needs "Beal/beal_profile_existence.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* All conjugates, at an iterated shift                                      *)
let BEAL_JETS_REALIZES_PROFILE_ITER = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W c f x (n:num).
        beal_jets_lower (:R) (:B) (:I) k /\
        galois_extension (subfield_generated k {},k) I /\
        beal_sm_scaled_model k v kappa Z /\ &0 < kappa /\
        tr_arith_fin_place_abv k v (ring_of_int k (number_field_discriminant k)) = &1 /\
        beal_prof_window (&0) f /\
        (!r. &0 < r ==> r * f r <= kappa * log(&(tr_arith_fin_place_res_prime k v))) /\
        (!z w. x z w IN ring_carrier (ring_of_integers k)) /\
        (!sg. sg IN group_carrier (galois_group (subfield_generated k {},k) I)
              ==> beal_sm_realizes_profile k Z W c f (\z w. sg (x z w)))
        ==> !sg. sg IN group_carrier (galois_group (subfield_generated k {},k) I)
                 ==> beal_sm_realizes_profile k Z W c
                       (\r. f (&(tr_arith_fin_place_res_prime k v) pow n * r))
                       (\z w. sg (x z w))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THENL
   [ASM_REWRITE_TAC[real_pow; REAL_MUL_LID; ETA_AX]; ALL_TAC] THEN
  X_GEN_TAC `sg:K->K` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_PRIME_GT o
    MATCH_MP BEAL_SM_RES_PRIME) THEN
  ABBREV_TAC `q = &(tr_arith_fin_place_res_prime (k:K ring) v) pow n` THEN
  SUBGOAL_THEN `&1 <= q` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_POW_LE_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\r. f (&(tr_arith_fin_place_res_prime (k:K ring) v) pow SUC n * r):real) =
    (\r. (\r. f (q * r)) (&(tr_arith_fin_place_res_prime k v) * r))`
  SUBST1_TAC THENL
   [EXPAND_TAC "q" THEN REWRITE_TAC[FUN_EQ_THM; real_pow] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(INST
   [`\r:real. (f:real->real) (q * r)`,`f:real->real`;
    `\(z:beal_sm_iota) (w:beal_sm_samples). (sg:K->K) (x z w)`,
    `x:beal_sm_iota->beal_sm_samples->K`]
   (SPEC_ALL BEAL_JETS_REALIZES_PROFILE_FROB_IFF)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[BEAL_PROF_WINDOW_DILATE];
      ALL_TAC] THEN
    X_GEN_TAC `r:real` THEN DISCH_TAC THEN
    TRANS_TAC REAL_LE_TRANS `(q * r) * (f:real->real) (q * r)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC(REAL_ARITH `&0 <= (q - &1) * r ==> r <= q * r`) THEN
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
        ASM_SMT_TAC[beal_prof_window; beal_prof_radial; REAL_LT_MUL]];
      ASM_SMT_TAC[REAL_LT_MUL]];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `beal_frob (k:K ring) v o (sg:K->K)`) THEN
  REWRITE_TAC[o_THM] THEN ASM_SMT_TAC[GROUP_MUL; BEAL_FROB; GALOIS_GROUP]);;

(* An abbreviation for the type of the frame of a scaled model, for the      *)
(* quotations in the proofs of this file; it is removed again at the end     *)
(* of the file.                                                              *)
new_type_abbrev("beal_jb_cover_frame",
 `:(beal_sm_iota->(idx)ring)#(beal_sm_iota->idx->idx)#
   (R->beal_sm_iota->idx)#
   (beal_sector->(real->real)->
    (B,beal_sm_iota)beal_pc_world->
    (beal_sm_iota->(B,beal_sm_iota)beal_pc_samples->idx)->bool)#
   (num#(K->complex)->beal_sector->(real->real)->
    (B,beal_sm_iota)beal_pc_world->
    (beal_sm_iota->(B,beal_sm_iota)beal_pc_samples->idx)->bool)`);;

(* the additive groups of the residue rings modulo a power of a prime: a     *)
(* family of finite abelian groups (the set J is not used)                   *)
let BEAL_JB_COVER_GROUPS = prove
 (`!(k:K ring) (p:num) (n:num) (J:idx->bool).
        number_field k /\ prime p
        ==> beal_pc_groups
              (\i:I. ring_additive_group (beal_stap_mod_ring k (p EXP n)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `\i:I. p EXP n`] BEAL_STAP_MOD_RING_GROUPS) THEN
  ASM_SMT_TAC[EXP_EQ_0; PRIME_0]);;

(* A rectangle on a period realized at all conjugates gives the exact tap    *)
(* modulo p at its height                                                    *)
let BEAL_JETS_PERIOD_AT = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W si D t x.
        beal_jets_lower (:R) (:B) (:I) k /\
        galois_extension (subfield_generated k {},k) I /\
        beal_sm_scaled_model k v kappa Z /\ &0 < kappa /\
        tr_arith_fin_place_abv k v (ring_of_int k (number_field_discriminant k)) = &1 /\
        beal_jets_period (tr_arith_fin_place_res_prime k v) D /\
        &0 <= t /\
        t * beal_band_hi D <= kappa * log(&(tr_arith_fin_place_res_prime k v)) /\
        (!z w. x z w IN ring_carrier (ring_of_integers k)) /\
        (!sg. sg IN group_carrier (galois_group (subfield_generated k {},k) I)
              ==> beal_sm_realizes_profile k Z W (beal_cut_full si)
                    (beal_band_up D (&0) t) (\z w. sg (x z w)))
        ==> beal_pc_world_at (beal_sm_series Z) W (beal_cone_up t)
              (\z w. beal_stap_mod_map k (tr_arith_fin_place_res_prime k v) (x z w))`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "real" o check (free_in `beal_band_up` o concl)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_FIN_PLACE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_RES_PRIME) THEN
  MP_TAC(SPEC_ALL BEAL_PLACE_ABS_EMB_EXISTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:K->complex`
    (X_CHOOSE_TAC `av:complex->real`)) THEN
  MP_TAC(SPEC_ALL BEAL_JETS_LOWER_PRISM) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:beal_prism` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_JETS_DISCR_NORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `p = tr_arith_fin_place_res_prime (k:K ring) v` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_PRIME_GT) THEN
  MP_TAC(INST [`log(&p)`,`E:real`; `0`,`s:num`; `1`,`n:num`]
    (SPEC_ALL BEAL_JETS_AVAILABLE)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_FRAME_GROUPS) THEN
  SUBGOAL_THEN `~(p EXP beal_jets_budget_n b = 0) /\ ~(p EXP 1 = 0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ]; ALL_TAC] THEN
  (* the scaled period and the rectangle on it *)
  SUBGOAL_THEN `&0 < inv kappa` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_LT_INV_EQ]; ALL_TAC] THEN
  ABBREV_TAC `R = beal_band_scale D (inv kappa)` THEN
  SUBGOAL_THEN
   `beal_jets_period p R /\ beal_band_hi R * t <= log(&p) /\
    (!r. r IN beal_band_set R <=> kappa * r IN beal_band_set D)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN
    ASM_SIMP_TAC[beal_jets_period; BEAL_BAND_LO_SCALE; BEAL_BAND_HI_SCALE;
                 BEAL_BAND_MEM_SCALE] THEN
    ASM_SMT_TAC[beal_jets_period; real_div; REAL_LE_LDIV_EQ; REAL_INV_INV];
    ALL_TAC] THEN
  ABBREV_TAC `g = beal_jets_strip_rect b R t` THEN
  SUBGOAL_THEN
   `beal_jets_strip b g /\ beal_jets_strip_flat g R t /\
    beal_jets_strip_on g R /\ beal_jets_strip_ceil g t`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_JETS_STRIP_RECT; BEAL_JETS_STRIP_RECT_FLAT;
     BEAL_JETS_STRIP_FLAT_ON_BAND; BEAL_JETS_STRIP_FLAT_CEIL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!r. &0 < r
        ==> g r <= beal_band_up D (&0) t
                     (beal_jets_freq (k:K ring) v kappa 0 * r)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_JETS_FREQ_ZERO; BEAL_BAND_UP; beal_jets_strip_ceil;
     beal_jets_strip_on];
    ALL_TAC] THEN
  (* the first jets of all branches *)
  SUBGOAL_THEN
   `!sg. sg IN complex_embeddings (k:K ring)
         ==> (0,sg) IN beal_jets_slot k /\
             beal_pc_b_probe (beal_sm_series (Z:beal_sm)) si
               (\z. ring_additive_group
                      (beal_jets_frame_x (tt:beal_jb_cover_frame) z))
               (beal_jets_frame_jet (beal_sm_series Z) k (P:beal_prism) b tt
                  si (0,sg) 1 g)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_JETS_FRAME_JET; beal_jets_slot; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!ta. ta IN group_carrier (galois_group (subfield_generated (k:K ring) {},k) I)
         ==> beal_pc_world_supplies (beal_sm_series (Z:beal_sm))
               (\z. ring_additive_group
                      (beal_jets_frame_x (tt:beal_jb_cover_frame) z))
               W (beal_cut_full si)
               (beal_jets_frame_jet (beal_sm_series Z) k (P:beal_prism) b tt
                  si (0,beal_jets_emb k e ta) 1 g)
               (beal_jets_frame_push k p b tt x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(INST [`beal_cut_full si`,`c:beal_cut`; `0`,`m:num`;
                 `beal_band_up D (&0) t`,`f:real->real`]
      (SPEC_ALL BEAL_JETS_READY_OF_REALIZES_PROFILE)) THEN
    ASM_SMT_TAC[BEAL_CUT_FULL_J; BEAL_BAND_WINDOW_UP; BEAL_JB_FROBENIUS_GAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(I:K->K) IN group_carrier (galois_group (subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [MESON_TAC[GROUP_ID; GALOIS_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_b_probe (beal_sm_series (Z:beal_sm)) si
      (\z. ring_additive_group (beal_jets_frame_x (tt:beal_jb_cover_frame) z))
      (beal_jets_frame_block (beal_sm_series Z) (P:beal_prism) b tt si 0 1 g)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_JETS_FRAME_BLOCK]; ALL_TAC] THEN
  (* the block of the first shift is supplied *)
  SUBGOAL_THEN
   `beal_pc_world_supplies (beal_sm_series (Z:beal_sm))
      (\z. ring_additive_group (beal_jets_frame_x (tt:beal_jb_cover_frame) z))
      W (beal_cut_full si)
      (beal_jets_frame_block (beal_sm_series Z) (P:beal_prism) b tt si 0 1 g)
      (beal_jets_frame_push (k:K ring) p b tt x)`
  ASSUME_TAC THENL
   [MP_TAC(INST [`0`,`m:num`; `1`,`j:num`] (SPEC_ALL
      (ISPEC `beal_sm_series (Z:beal_sm)` BEAL_JETS_FRAME_JOINT_UNRAM))) THEN
    ASM_SMT_TAC[beal_jets_frame_joint; BEAL_CUT_FULL_J;
      BEAL_PC_WORLD_SUPPLIES_FINSET_SUP; FINITE_COMPLEX_EMBEDDINGS; BEAL_JETS_EMB;
      BEAL_PC_WORLD_SUPPLIES_MONO; BEAL_PC_B_PROBE_BOT_LE; BEAL_PC_B_PROBE_BOT;
      BEAL_JETS_EMB_SURJ];
    ALL_TAC] THEN
  (* the value itself is realized: its typing, its floor, the world *)
  REMOVE_THEN "real" (MP_TAC o SPEC `I:K->K`) THEN
  ASM_REWRITE_TAC[I_THM; ETA_AX; beal_sm_realizes_profile; BEAL_CUT_FULL_I] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`; `k:K ring`; `p:num`; `av:complex->real`;
    `P:beal_prism`; `b:beal_budget`; `tt:beal_jb_cover_frame`;
    `W:beal_sm_world`; `beal_cut_full si`;
    `beal_jets_frame_block (beal_sm_series (Z:beal_sm)) (P:beal_prism) b
       (tt:beal_jb_cover_frame) si 0 1 g`; `x:beal_sm_iota->beal_sm_samples->K`]
   BEAL_JETS_FRAME_SUPPLY_LIT) THEN
  ASM_REWRITE_TAC[BEAL_CUT_FULL_J; BEAL_CUT_FULL_I] THEN
  MP_TAC(INST [`0`,`m:num`; `1`,`j:num`; `R:beal_band`,`D:beal_band`] (SPEC_ALL
    (ISPEC `beal_sm_series (Z:beal_sm)` BEAL_JETS_FRAME_LIT_BLOCK))) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[beal_jets_threshold; BEAL_JETS_STRIP_LOW_MONO;
     BEAL_JETS_STRIP_ON_LOW];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `p EXP 1`; `p EXP beal_jets_budget_n b`]
   (INST_TYPE [`:beal_sm_iota`,`:I`] BEAL_JETS_DOWN)) THEN
  ASM_SIMP_TAC[DIVIDES_EXP_LE_IMP] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!n. beal_pc_groups (\i:beal_sm_iota.
          ring_additive_group (beal_stap_mod_ring (k:K ring) (p EXP n)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[BEAL_JB_COVER_GROUPS]; ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_SUPPLIES_FULL; BEAL_PC_B_PROBE_HAS_PULL;
    BEAL_PC_B_PROBE_PULL; BEAL_PC_B_PROBE_TAP] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_RAW_TAP; BEAL_JETS_DOWN_MOD_O;
    DIVIDES_EXP_LE_IMP; BEAL_PC_WORLD_HAS_TAP; beal_pc_val;
    RING_ADDITIVE_GROUP; BEAL_STAP_MOD_MAP_IN] THEN
  SIMP_TAC[EXP_1]);;

(* Saturation of ordinary windows on conjugates                              *)
let BEAL_JETS_COVERS = prove
 (`!(k:K ring) v kappa (Z:beal_sm) (Y:idx->bool) (D:idx->beal_band) t W si x.
        beal_jets_lower (:R) (:B) (:I) k /\
        galois_extension (subfield_generated k {},k) I /\
        beal_sm_scaled_model k v kappa Z /\ &0 < kappa /\
        tr_arith_fin_place_abv k v (ring_of_int k (number_field_discriminant k)) = &1 /\
        FINITE Y /\
        &0 <= t /\
        (!r. &0 < r
             ==> ?i (n:int).
                    i IN Y /\
                    &(tr_arith_fin_place_res_prime k v) zpow n * r IN
                    beal_band_set (D i)) /\
        (!i. i IN Y
             ==> t * beal_band_hi (D i) <=
                 kappa * log(&(tr_arith_fin_place_res_prime k v))) /\
        (!z w. x z w IN ring_carrier (ring_of_integers k)) /\
        (!sg i.
            sg IN group_carrier (galois_group (subfield_generated k {},k) I) /\
            i IN Y
            ==> beal_sm_realizes_profile k Z W (beal_cut_full si)
                  (beal_band_up (D i) (&0) t) (\z w. sg (x z w)))
        ==> beal_pc_world_at (beal_sm_series Z) W (beal_cone_up t)
              (\z w. beal_stap_mod_map k (tr_arith_fin_place_res_prime k v) (x z w))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_RES_PRIME) THEN
  ABBREV_TAC `p = tr_arith_fin_place_res_prime (k:K ring) v` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_PRIME_GT) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_LOG_PRIME_POS) THEN
  SUBGOAL_THEN `&0 < &p /\ ~(&p = &0) /\ &1 <= &p` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  (* the least lower end and the greatest upper end *)
  SUBGOAL_THEN `~(Y:idx->bool = {})` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `IMAGE (\i:idx. beal_band_lo (D i)) Y` INF_FINITE) THEN
  MP_TAC(ISPEC `IMAGE (\i:idx. beal_band_hi (D i)) Y` SUP_FINITE) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY] THEN
  REWRITE_TAC[FORALL_IN_IMAGE; IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `z:idx`
    (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:idx`
    (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
  (* the period below the least lower end *)
  ABBREV_TAC `R = beal_jets_strip_period p (beal_band_lo (D (a:idx)) / &p)` THEN
  MP_TAC(ISPECL [`p:num`; `beal_band_lo (D (a:idx)) / &p`]
    BEAL_JETS_STRIP_PERIOD) THEN
  ASM_SIMP_TAC[REAL_LT_DIV; BEAL_BAND_POS; REAL_DIV_LMUL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < beal_band_lo R` ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_BAND_POS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`&p`; `beal_band_hi (D (z:idx)) / beal_band_lo R`]
    REAL_ARCH_POW) THEN
  ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  MP_TAC(INST [`R:beal_band`,`D:beal_band`] (SPEC_ALL BEAL_JETS_PERIOD_AT)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `t * beal_band_hi (D (a:idx))` THEN ASM_SMT_TAC[REAL_LE_LMUL;
      BEAL_BAND_LT];
    ALL_TAC] THEN
  X_GEN_TAC `sg:K->K` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`;
    `W:beal_sm_world`; `beal_cut_full si`; `beal_band_up R (&0) t`;
    `(Y:idx->bool) CROSS {n:num | n <= N}`;
    `\(j:idx#num) r. beal_band_up (D (FST j)) (&0) t (&p pow (SND j) * r)`;
    `\(z:beal_sm_iota) (w:beal_sm_samples).
        (sg:K->K) ((x:beal_sm_iota->beal_sm_samples->K) z w)`]
   BEAL_SM_REALIZES_PROFILE_OF_COVER) THEN
  ASM_SIMP_TAC[BEAL_PROFILES_LAWS; FINITE_CROSS; FINITE_NUMSEG_LE;
               BEAL_PROF_WINDOW_TO_RADIAL; BEAL_BAND_WINDOW_UP] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[FORALL_PAIR_THM; EXISTS_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [(* the iterated shifts of the windows of the cover *)
    MAP_EVERY X_GEN_TAC [`i:idx`; `n:num`] THEN STRIP_TAC THEN
    MP_TAC(INST [`beal_cut_full si`,`c:beal_cut`;
                 `beal_band_up (D (i:idx)) (&0) t`,`f:real->real`]
      (SPEC_ALL BEAL_JETS_REALIZES_PROFILE_ITER)) THEN
    ASM_REWRITE_TAC[BEAL_BAND_WINDOW_UP] THEN ANTS_TAC THENL
     [CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
      X_GEN_TAC `r:real` THEN DISCH_TAC THEN REWRITE_TAC[BEAL_BAND_UP] THEN
      COND_CASES_TAC THENL
       [ASM_SIMP_TAC[REAL_ARITH `&0 <= t ==> max (&0) t = t`] THEN
        MATCH_MP_TAC REAL_LE_TRANS THEN
        EXISTS_TAC `t * beal_band_hi (D (i:idx))` THEN ASM_SMT_TAC[REAL_LE_LMUL;
          BEAL_BAND_MEM_IFF];
        ASM_SMT_TAC[REAL_LE_MUL]];
      DISCH_THEN(MP_TAC o SPEC `sg:K->K`) THEN ASM_REWRITE_TAC[]];
    (* they are radial *)
    MAP_EVERY X_GEN_TAC [`i:idx`; `n:num`] THEN STRIP_TAC THEN
    MATCH_MP_TAC BEAL_PROF_WINDOW_TO_RADIAL THEN
    ASM_SIMP_TAC[BEAL_PROF_WINDOW_DILATE; BEAL_BAND_WINDOW_UP; REAL_POW_LT];
    (* they cover the window of the period *)
    X_GEN_TAC `r:real` THEN DISCH_TAC THEN
    ASM_CASES_TAC `r IN beal_band_set R` THENL
     [ALL_TAC;
      MAP_EVERY EXISTS_TAC [`a:idx`; `0`] THEN
      ASM_SMT_TAC[BEAL_BAND_UP_OF_NOT_MEM; BEAL_BAND_UP]] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `r:real` o check
      (fun th -> is_forall(concl th) &&
                 can (find_term (fun t -> t = `(zpow)`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:idx` (X_CHOOSE_THEN `n:int`
      STRIP_ASSUME_TAC)) THEN
    UNDISCH_TAC `r IN beal_band_set R` THEN
    ASM_REWRITE_TAC[BEAL_BAND_MEM_IFF] THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= (n:int)` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM INT_NOT_LT] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`&p`; `n:int`; `&0:int`] REAL_ZPOW_MONO) THEN
      ASM_SIMP_TAC[INT_LT_IMP_LE; REAL_ZPOW_0] THEN DISCH_TAC THEN
      SUBGOAL_THEN `&p zpow n * r <= &1 * r` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
        ALL_TAC] THEN
      ASM_SMT_TAC[BEAL_BAND_MEM_IFF];
      ALL_TAC] THEN
    FIRST_ASSUM(SUBST_ALL_TAC o SYM o MATCH_MP INT_OF_NUM_OF_INT) THEN
    ABBREV_TAC `m = num_of_int n` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[REAL_ZPOW_NUM]) THEN
    MAP_EVERY EXISTS_TAC [`i:idx`; `m:num`] THEN
    ASM_SIMP_TAC[BEAL_BAND_UP_OF_MEM; BEAL_BAND_MEM_IFF; REAL_LE_REFL] THEN
    REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `&p pow N * beal_band_lo (D (a:idx)) / &p <= &p pow m * r`
    MP_TAC THENL
     [ASM_SMT_TAC[REAL_LE_MUL2; REAL_POW_LE; REAL_POW_MONO; LT_IMP_LE];
      ALL_TAC] THEN
    ASM_SMT_TAC[BEAL_BAND_MEM_IFF]]);;

(* The type abbreviation of the proofs is removed again                      *)
remove_type_abbrev "beal_jb_cover_frame";;

type_invention_error := false;;
