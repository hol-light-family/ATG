(* ========================================================================= *)
(* REQUESTS TO A READY FRAME. A strip wants a band through a height at a     *)
(* frequency factor (beal_jets_strip_wants); the maximal leaf request        *)
(* clipped to the budget (beal_jets_strip_leaf); the condition               *)
(* beal_jets_strip_lit under which two leaf requests open the gate of an     *)
(* angle (BEAL_JETS_STRIP_WANTS_GATE); and, for a ready frame of a scaled    *)
(* model: a leaf window realized at a conjugate gives the first jet of the   *)
(* leaf request (BEAL_JETS_READY_LEAF), two leaf windows give the first jet  *)
(* and the second jet of a product at the middle sector                      *)
(* (BEAL_JETS_READY_MUL_ONE, _MUL_TWO), and a fed value (beal_sm_feeds)      *)
(* gives the second jet of every strip that wants the band of the slot       *)
(* (BEAL_JETS_READY_FEEDS).                                                  *)
(*                                                                           *)
(*   beal_jets_strip_wants g q D t    the strip g wants the band D through   *)
(*                                    the height t at the frequency factor q *)
(*   beal_jets_strip_leaf b q a D t   the maximal leaf request, clipped to   *)
(*                                    the budget b; it is a strip for 0 < q  *)
(*                                    (BEAL_JETS_STRIP_LEAF, _LEAF_LE)       *)
(*   beal_jets_strip_lit b a f q D t  the condition on the leaf energy of    *)
(*                                    the strip f (the budget b of f is an   *)
(*                                    argument: the definition has           *)
(*                                    beal_jets_budget_energy b;             *)
(*                                    BEAL_JETS_STRIP_LIT_BOT, _LIT_LEAF)    *)
(*                                                                           *)
(* Encoding (Beal/beal_jet_bounds_bridge.ml, Beal/beal_jet_bounds_strip.ml). *)
(* - A strip is its function g:real->real with beal_jets_strip b g;          *)
(*   beal_jets_strip_wants and beal_jets_strip_lit are predicates on         *)
(*   functions; the leaf request is the clip of the dilated window           *)
(*   \r. beal_band_up (beal_angle_leaf a D) (&0) t (q * r). Membership of r  *)
(*   in a band D is r IN beal_band_set D; closed intervals are               *)
(*   real_interval[x,y], as in beal_jets_strip_gate                          *)
(*   (Beal/beal_jet_bounds_frame.ml).                                        *)
(* - The statements on ready frames have the model block of                  *)
(*   Beal/beal_jet_bounds_bridge.ml:                                         *)
(*       beal_place_abs_emb k v e av /\ beal_sm_scaled_model k v kappa Z /\  *)
(*       beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\        *)
(*       beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\            *)
(*       beal_jets_frame (beal_sm_series Z) k                                *)
(*                       (tr_arith_fin_place_res_prime k v) av P b tt /\     *)
(*       beal_jets_ready k v e kappa Z b tt                                  *)
(*   with the binder !(k:K ring) v e av kappa (Z:beal_sm) (P:beal_prism) b   *)
(*   tt (the type of tt is inferred). An automorphism ta of the number field *)
(*   is ta IN group_carrier (galois_group (subfield_generated k {},k) I);    *)
(*   the conjugate of x by the inverse of ta is \z w. inverse ta (x z w);    *)
(*   the product of x and y is \z w. ring_mul k (x z w) (y z w); the slot of *)
(*   m and ta is (m,beal_jets_emb k e ta); the push of x to the frame is     *)
(*   beal_jets_frame_push k (tr_arith_fin_place_res_prime k v) b tt x; that  *)
(*   the world W supplies x for A at the cut c is                            *)
(*   beal_pc_world_supplies (beal_sm_series Z)                               *)
(*   (\z. ring_additive_group (beal_jets_frame_x tt z)) W c A x; that W has  *)
(*   x for A is beal_pc_world_has W A x.                                     *)
(* - The cut of an angle is beal_angle_cut a (Beal/beal_packet.ml). It is    *)
(*   the same cut as beal_jets_output a of Beal/beal_jet_bounds_gate.ml      *)
(*   (both are beal_cut_mk (beal_angle_all a) (beal_angle_mid a) by          *)
(*   definition), in which the gate statements of that file are written.     *)
(* - A slot of a packet is s:beal_packet_slot (the pair of the automorphism  *)
(*   and the band; Beal/beal_packet.ml), not to be confused with the slots   *)
(*   (m,branch) of a prism; that x is fed is beal_sm_feeds k Z W c s t x     *)
(*   (Beal/beal_jet_bounds_jet_laws.ml).                                     *)
(* - The profile laws: the statements on ready frames have the typing only;  *)
(*   the file needs Beal/beal_profile_existence.ml, and the proofs here use  *)
(*   the profile laws only through BEAL_JETS_READY_OF_REALIZES_PROFILE of    *)
(*   Beal/beal_jet_bounds_bridge.ml.                                         *)
(* - Typing is explicit: beal_jets_strip b for the strips f, f', g of        *)
(*   BEAL_JETS_STRIP_WANTS_GATE and for g in BEAL_JETS_READY_MUL_ONE,        *)
(*   _MUL_TWO, _FEEDS; the integrality of the world values x, y where a      *)
(*   value is pushed (BEAL_JETS_READY_LEAF, _MUL_ONE, _MUL_TWO; in           *)
(*   BEAL_JETS_READY_FEEDS it follows from beal_sm_feeds, which is           *)
(*   normalized and also gives the world and the slot).                      *)
(* - BEAL_JETS_STRIP_LEAF_LE, _LIT_BOT, _LIT_LEAF are facts about            *)
(*   functions: no budget or strip hypothesis.                               *)
(* Inputs: Beal/beal_jet_bounds_bridge.ml (beal_jets_ready,                  *)
(* beal_jets_frame_push, beal_jets_freq, the bridge; through it gates, jets, *)
(* frames, strips), Beal/beal_jet_bounds_marker_readings.ml (through it      *)
(* beal_sm_feeds and the packs of Beal/beal_jet_bounds_jet_laws.ml, slots,   *)
(* beal_angle_leaf and beal_angle_cut), Beal/beal_profile_existence.ml (the  *)
(* profile laws).                                                            *)
(* A type abbreviation for the quotations of the proof of                    *)
(* BEAL_JETS_READY_FEEDS (beal_jb_requests_frame, removed again at the end   *)
(* of the file) is of this file alone.                                       *)
(* Arithmetic priority: real. The natural-number binder m is annotated.      *)
(* ========================================================================= *)
(* Pruned for this repository: 13 of the 14 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_jet_bounds_bridge.ml";;
needs "Beal/beal_jet_bounds_marker_readings.ml";;
needs "Beal/beal_profile_existence.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Requests of strips.                                                       *)
(* ------------------------------------------------------------------------- *)

(* Jet profile on a band through height t (at the given relative-to-absolute *)
(* frequency conversion factor)                                              *)
let beal_jets_strip_wants = new_definition
 `beal_jets_strip_wants (g:real->real) (q:real) (D:beal_band) (t:real) <=>
    beal_jets_strip_ceil g t /\
    (!r. &0 < r /\ ~(q * r IN beal_band_set D) ==> g r = &0)`;;

(* Maximal leaf request, clipped to the budget *)
let beal_jets_strip_leaf = new_definition
 `beal_jets_strip_leaf (b:beal_budget) (q:real) (a:beal_angle) (D:beal_band)
                       (t:real) =
    beal_jets_strip_clip b
      (\r. beal_band_up (beal_angle_leaf a D) (&0) t (q * r))`;;

(* The leaf request is a strip *)
let BEAL_JETS_STRIP_LEAF = prove
 (`!(p:num) b q a D t.
        beal_jets_budget p b /\ &0 < q
        ==> beal_jets_strip b (beal_jets_strip_leaf b q a D t)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_jets_strip_leaf] THEN
  MATCH_MP_TAC BEAL_JETS_STRIP_CLIP THEN EXISTS_TAC `p:num` THEN
  ASM_SMT_TAC[BEAL_PROF_WINDOW_DILATE; BEAL_BAND_WINDOW_UP]);;

let BEAL_JETS_STRIP_LEAF_LE = prove
 (`!b q a D t r.
        &0 < q /\ &0 < r
        ==> beal_jets_strip_leaf b q a D t r <=
            beal_band_up (beal_angle_leaf a D) (&0) t (q * r)`,
  ASM_SIMP_TAC[beal_jets_strip_leaf; BEAL_JETS_STRIP_CLIP_APPLY] THEN
  REAL_ARITH_TAC);;

let BEAL_JETS_STRIP_RATIO_POS = prove
 (`!a. &0 < (&1 - beal_angle_eta a) / &2`,
  ASM_SMT_TAC[BEAL_ANGLE_SMALL]);;

(* The leaf energy that a strip f gives on the shares of the frequencies of  *)
(* a band, through height t                                                  *)
let beal_jets_strip_lit = new_definition
 `beal_jets_strip_lit (b:beal_budget) (a:beal_angle) (f:real->real) (q:real)
                      (D:beal_band) (t:real) <=>
    !r r'. &0 < r /\ q * r IN beal_band_set D /\
           r' IN real_interval[(&1 - beal_angle_eta a) / &2 * r,
                               (&1 + beal_angle_eta a) / &2 * r]
           ==> min (r * ((&1 - beal_angle_eta a) / &2 * t))
                   (beal_jets_budget_energy b) <= r' * f r'`;;

let BEAL_JETS_STRIP_LIT_BOT = prove
 (`!b a q D. beal_jets_strip_lit b a beal_jets_strip_bot q D (&0)`,
  ASM_SMT_TAC[beal_jets_strip_lit; beal_jets_strip_bot]);;

let BEAL_JETS_STRIP_LIT_LEAF = prove
 (`!b q a D t.
        &0 < q /\ &0 <= t
        ==> beal_jets_strip_lit b a (beal_jets_strip_leaf b q a D t) q D t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[beal_jets_strip_lit; IN_REAL_INTERVAL] THEN
  MAP_EVERY X_GEN_TAC [`r:real`; `r':real`] THEN
  REWRITE_TAC[BEAL_BAND_MEM_IFF] THEN STRIP_TAC THEN
  MP_TAC(SPEC `a:beal_angle` BEAL_ANGLE_POS) THEN
  MP_TAC(SPEC `a:beal_angle` BEAL_ANGLE_SMALL) THEN
  REPEAT DISCH_TAC THEN
  ABBREV_TAC `c1 = (&1 - beal_angle_eta a) / &2` THEN
  ABBREV_TAC `c2 = (&1 + beal_angle_eta a) / &2` THEN
  SUBGOAL_THEN `&0 < c1 /\ &0 < c2` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["c1"; "c2"] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < r'` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `c1 * r:real` THEN
    ASM_SIMP_TAC[REAL_LT_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `q * r' IN beal_band_set (beal_angle_leaf a D)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[BEAL_BAND_MEM_IFF; BEAL_ANGLE_LEAF_LO;
                    BEAL_ANGLE_LEAF_HI] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `q * (c1 * r):real` THEN
      ASM_SIMP_TAC[REAL_LE_LMUL; REAL_LT_IMP_LE] THEN
      ONCE_REWRITE_TAC[REAL_ARITH `q * (c1 * r) = c1 * (q * r):real`] THEN
      ASM_SIMP_TAC[REAL_LE_LMUL; REAL_LT_IMP_LE];
      MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `q * (c2 * r):real` THEN
      ASM_SIMP_TAC[REAL_LE_LMUL; REAL_LT_IMP_LE] THEN
      ONCE_REWRITE_TAC[REAL_ARITH `q * (c2 * r) = c2 * (q * r):real`] THEN
      ASM_SIMP_TAC[REAL_LT_LMUL]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[beal_jets_strip_leaf; BEAL_JETS_STRIP_CLIP_APPLY; BEAL_BAND_UP_OF_MEM;
    REAL_ARITH `&0 <= t ==> max (&0) t = t`] THEN
  SUBGOAL_THEN
   `r' * min t (beal_jets_budget_energy b / r') =
    min (r' * t) (beal_jets_budget_energy b)`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `beal_jets_budget_energy b = r' * (beal_jets_budget_energy b / r')`
     (fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th])
    THENL [UNDISCH_TAC `&0 < r'` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    ASM_SMT_TAC[real_min; REAL_LE_LMUL_EQ];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `x <= y ==> min x e <= min y e`) THEN
  ASM_SMT_TAC[REAL_MUL_ASSOC; REAL_LE_RMUL]);;

let BEAL_JETS_STRIP_WANTS_GATE = prove
 (`!b a f f' g q D t l u.
        beal_jets_strip b f /\ beal_jets_strip b f' /\ beal_jets_strip b g /\
        beal_jets_strip_wants g q D t /\
        t <= (&1 - beal_angle_eta a) / &2 * (l + u) /\
        beal_jets_strip_lit b a f q D l /\ beal_jets_strip_lit b a f' q D u
        ==> beal_jets_strip_gate a f f' g`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_jets_strip_wants; beal_jets_strip_ceil;
              beal_jets_strip_gate; IN_REAL_INTERVAL] THEN
  STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`r1:real`; `r2:real`; `r:real`] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_JETS_STRIP_RATIO_POS) THEN DISCH_TAC THEN
  ASM_CASES_TAC `q * r IN beal_band_set D` THENL
   [MP_TAC(SPECL [`r:real`; `r1:real`]
     (GEN_REWRITE_RULE I [beal_jets_strip_lit]
       (ASSUME `beal_jets_strip_lit b a f q D l`))) THEN
    MP_TAC(SPECL [`r:real`; `r2:real`]
     (GEN_REWRITE_RULE I [beal_jets_strip_lit]
       (ASSUME `beal_jets_strip_lit b a f' q D u`))) THEN
    ASM_SIMP_TAC[IN_REAL_INTERVAL] THEN
    SUBGOAL_THEN `r * g r <= beal_jets_budget_energy b` MP_TAC THENL
     [ASM_SMT_TAC[beal_jets_strip];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `r * g r <= r * ((&1 - beal_angle_eta a) / &2 * l) +
                 r * ((&1 - beal_angle_eta a) / &2 * u)`
    MP_TAC THENL
     [REWRITE_TAC[GSYM REAL_ADD_LDISTRIB] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `t:real` THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SMT_TAC[REAL_LE_MUL; BEAL_JETS_STRIP_NONNEG];
    ASM_SMT_TAC[REAL_LE_MUL; BEAL_JETS_STRIP_NONNEG]]);;

(* ------------------------------------------------------------------------- *)
(* Requests to a ready frame.                                                *)
(* ------------------------------------------------------------------------- *)

(* A leaf window realized at a conjugate gives the first jet of the leaf *)
(* request *)
let BEAL_JETS_READY_LEAF = prove
 (`!(k:K ring) v e av kappa (Z:beal_sm) (P:beal_prism) b tt W si (m:num) ta
    a D t x.
        beal_place_abs_emb k v e av /\ beal_sm_scaled_model k v kappa Z /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame (beal_sm_series Z) k
          (tr_arith_fin_place_res_prime k v) av P b tt /\
        beal_jets_ready k v e kappa Z b tt /\
        m <= beal_jets_budget_shifts b /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I) /\
        (!z w. x z w IN ring_carrier (ring_of_integers k)) /\
        beal_sm_realizes_profile k Z W (beal_cut_full si)
          (beal_band_up (beal_angle_leaf a D) (&0) t)
          (\z w. inverse ta (x z w))
        ==> beal_pc_world_has W
              (beal_jets_frame_jet (beal_sm_series Z) k P b tt si
                 (m,beal_jets_emb k e ta) 1
                 (beal_jets_strip_leaf b (beal_jets_freq k v kappa m) a D t))
              (beal_jets_frame_push k (tr_arith_fin_place_res_prime k v) b tt x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_READY_POS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  SUBGOAL_THEN
   `beal_jets_strip b
      (beal_jets_strip_leaf b (beal_jets_freq (k:K ring) v kappa m) a D t)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_JETS_STRIP_LEAF; BEAL_JETS_FREQ_POS; BEAL_PLACE_ABS_EMB_NUMBER_FIELD;
     BEAL_PLACE_ABS_EMB_FIN_PLACE];
    ALL_TAC] THEN
  MP_TAC(INST
   [`beal_cut_full si`,`c:beal_cut`;
    `beal_jets_strip_leaf b (beal_jets_freq (k:K ring) v kappa m) a D t`,
    `g:real->real`;
    `beal_band_up (beal_angle_leaf a D) (&0) t`,`f:real->real`]
   (SPEC_ALL BEAL_JETS_READY_OF_REALIZES_PROFILE)) THEN
  ASM_SIMP_TAC[BEAL_BAND_WINDOW_UP; BEAL_CUT_FULL_J; BEAL_JETS_STRIP_LEAF_LE;
    BEAL_JETS_FREQ_POS; BEAL_PC_WORLD_SUPPLIES_FULL; BEAL_JETS_FRAME_JET; beal_jets_slot;
    IN_ELIM_THM; BEAL_JETS_EMB; BEAL_PLACE_ABS_EMB_NUMBER_FIELD;
      BEAL_PLACE_ABS_EMB_FIN_PLACE]);;

(* Two leaf windows give the first jet of a product at the middle sector *)
let BEAL_JETS_READY_MUL_ONE = prove
 (`!(k:K ring) v e av kappa (Z:beal_sm) (P:beal_prism) b tt W (m:num) ta
    a D g t l u x y.
        beal_place_abs_emb k v e av /\ beal_sm_scaled_model k v kappa Z /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame (beal_sm_series Z) k
          (tr_arith_fin_place_res_prime k v) av P b tt /\
        beal_jets_ready k v e kappa Z b tt /\
        m <= beal_jets_budget_shifts b /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I) /\
        beal_jets_strip b g /\
        (!z w. x z w IN ring_carrier (ring_of_integers k)) /\
        (!z w. y z w IN ring_carrier (ring_of_integers k)) /\
        beal_sm_realizes_profile k Z W (beal_cut_full (beal_angle_left a))
          (beal_band_up (beal_angle_leaf a D) (&0) l)
          (\z w. inverse ta (x z w)) /\
        beal_sm_realizes_profile k Z W (beal_cut_full (beal_angle_right a))
          (beal_band_up (beal_angle_leaf a D) (&0) u)
          (\z w. inverse ta (y z w)) /\
        &0 <= l /\ &0 <= u /\
        beal_jets_strip_wants g (beal_jets_freq k v kappa m) D t /\
        t <= (&1 - beal_angle_eta a) / &2 * (l + u)
        ==> beal_pc_world_supplies (beal_sm_series Z)
              (\z. ring_additive_group (beal_jets_frame_x tt z)) W (beal_angle_cut a)
              (beal_jets_frame_jet (beal_sm_series Z) k P b tt (beal_angle_mid a)
                 (m,beal_jets_emb k e ta) 1 g)
              (beal_jets_frame_push k (tr_arith_fin_place_res_prime k v) b tt
                 (\z w. ring_mul k (x z w) (y z w)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `number_field (k:K ring) /\ v IN tr_arith_fin_place k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PLACE_ABS_EMB_NUMBER_FIELD;
                  BEAL_PLACE_ABS_EMB_FIN_PLACE];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_READY_POS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  MP_TAC(INST [`beal_angle_left a`,`si:beal_sector`; `l:real`,`t:real`]
   (SPEC_ALL BEAL_JETS_READY_LEAF)) THEN
  MP_TAC(INST
   [`beal_angle_right a`,`si:beal_sector`; `u:real`,`t:real`;
    `y:beal_sm_iota->beal_sm_samples->K`, `x:beal_sm_iota->beal_sm_samples->K`]
   (SPEC_ALL BEAL_JETS_READY_LEAF)) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `q = beal_jets_freq (k:K ring) v kappa m` THEN
  SUBGOAL_THEN `&0 < q` ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN ASM_SIMP_TAC[BEAL_JETS_FREQ_POS]; ALL_TAC] THEN
  REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[BEAL_JETS_FRAME_PUSH_MUL; beal_angle_cut] THEN
  MATCH_MP_TAC(REWRITE_RULE[beal_jets_output] BEAL_JETS_FRAME_GATE_ONE) THEN
  MAP_EVERY EXISTS_TAC
   [`tr_arith_fin_place_res_prime (k:K ring) v`; `av:complex->real`;
    `beal_jets_strip_leaf b q a D l`; `beal_jets_strip_leaf b q a D u`] THEN
  ASM_REWRITE_TAC[beal_jets_slot; IN_ELIM_THM; ETA_AX] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_JETS_EMB];
    ASM_SIMP_TAC[BEAL_JETS_STRIP_LEAF];
    ASM_SIMP_TAC[BEAL_JETS_STRIP_LEAF];
    MATCH_MP_TAC BEAL_JETS_STRIP_WANTS_GATE THEN
    MAP_EVERY EXISTS_TAC
     [`b:beal_budget`; `q:real`; `D:beal_band`; `t:real`; `l:real`;
      `u:real`] THEN
    ASM_SMT_TAC[BEAL_JETS_STRIP_LIT_LEAF; BEAL_JETS_STRIP_LEAF]]);;

(* Two leaf windows give the second jet of a product at the middle sector *)
let BEAL_JETS_READY_MUL_TWO = prove
 (`!(k:K ring) v e av kappa (Z:beal_sm) (P:beal_prism) b tt W (m:num) ta
    a D g t l u x y.
        beal_place_abs_emb k v e av /\ beal_sm_scaled_model k v kappa Z /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame (beal_sm_series Z) k
          (tr_arith_fin_place_res_prime k v) av P b tt /\
        beal_jets_ready k v e kappa Z b tt /\
        m <= beal_jets_budget_shifts b /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I) /\
        beal_jets_strip b g /\
        (!z w. x z w IN ring_carrier (ring_of_integers k)) /\
        (!z w. y z w IN ring_carrier (ring_of_integers k)) /\
        beal_sm_realizes_profile k Z W (beal_cut_full (beal_angle_left a))
          (beal_band_up (beal_angle_leaf a D) (&0) l)
          (\z w. inverse ta (x z w)) /\
        beal_sm_realizes_profile k Z W (beal_cut_full (beal_angle_right a))
          (beal_band_up (beal_angle_leaf a D) (&0) u)
          (\z w. inverse ta (y z w)) /\
        &0 <= l /\ &0 <= u /\
        beal_jets_strip_wants g (beal_jets_freq k v kappa m) D t /\
        t <= (&1 - beal_angle_eta a) / &2 * min l u
        ==> beal_pc_world_supplies (beal_sm_series Z)
              (\z. ring_additive_group (beal_jets_frame_x tt z)) W (beal_angle_cut a)
              (beal_jets_frame_jet (beal_sm_series Z) k P b tt (beal_angle_mid a)
                 (m,beal_jets_emb k e ta) 2 g)
              (beal_jets_frame_push k (tr_arith_fin_place_res_prime k v) b tt
                 (\z w. ring_mul k (x z w) (y z w)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_READY_POS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  MP_TAC(INST [`beal_angle_left a`,`si:beal_sector`; `l:real`,`t:real`]
   (SPEC_ALL BEAL_JETS_READY_LEAF)) THEN
  MP_TAC(INST
   [`beal_angle_right a`,`si:beal_sector`; `u:real`,`t:real`;
    `y:beal_sm_iota->beal_sm_samples->K`, `x:beal_sm_iota->beal_sm_samples->K`]
   (SPEC_ALL BEAL_JETS_READY_LEAF)) THEN
  ASM_SIMP_TAC[BEAL_PLACE_ABS_EMB_NUMBER_FIELD; BEAL_PLACE_ABS_EMB_FIN_PLACE] THEN
  ABBREV_TAC `q = beal_jets_freq (k:K ring) v kappa m` THEN
  SUBGOAL_THEN `&0 < q` ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN ASM_SIMP_TAC[BEAL_JETS_FREQ_POS; BEAL_PLACE_ABS_EMB_NUMBER_FIELD;
     BEAL_PLACE_ABS_EMB_FIN_PLACE]; ALL_TAC] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `t <= (&1 - beal_angle_eta a) / &2 * (l + &0) /\
    t <= (&1 - beal_angle_eta a) / &2 * (&0 + u)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
     `t <= x ==> x <= y ==> t <= y`)) THEN
    ASM_SMT_TAC[REAL_LE_LMUL; BEAL_JETS_STRIP_RATIO_POS; BEAL_PLACE_ABS_EMB_NUMBER_FIELD;
      BEAL_PLACE_ABS_EMB_FIN_PLACE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_JETS_FRAME_PUSH_MUL; beal_angle_cut; BEAL_PLACE_ABS_EMB_NUMBER_FIELD;
    BEAL_PLACE_ABS_EMB_FIN_PLACE] THEN
  MATCH_MP_TAC(REWRITE_RULE[beal_jets_output] BEAL_JETS_FRAME_GATE_TWO) THEN
  MAP_EVERY EXISTS_TAC
   [`tr_arith_fin_place_res_prime (k:K ring) v`; `av:complex->real`;
    `beal_jets_strip_leaf b q a D l`; `beal_jets_strip_leaf b q a D u`] THEN
  ASM_SIMP_TAC[beal_jets_slot; IN_ELIM_THM; ETA_AX; BEAL_JETS_STRIP_LEAF;
    BEAL_PLACE_ABS_EMB_NUMBER_FIELD; BEAL_PLACE_ABS_EMB_FIN_PLACE] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_JETS_EMB; BEAL_PLACE_ABS_EMB_NUMBER_FIELD; BEAL_PLACE_ABS_EMB_FIN_PLACE];
    MATCH_MP_TAC BEAL_JETS_STRIP_WANTS_GATE THEN
    MAP_EVERY EXISTS_TAC
     [`b:beal_budget`; `q:real`; `D:beal_band`; `t:real`; `l:real`;
      `&0`] THEN
    ASM_SIMP_TAC[BEAL_JETS_STRIP_LIT_LEAF; BEAL_JETS_STRIP_LIT_BOT; BEAL_JETS_STRIP_LEAF;
      BEAL_JETS_STRIP_BOT; BEAL_PLACE_ABS_EMB_NUMBER_FIELD; BEAL_PLACE_ABS_EMB_FIN_PLACE];
    MATCH_MP_TAC BEAL_JETS_STRIP_WANTS_GATE THEN
    MAP_EVERY EXISTS_TAC
     [`b:beal_budget`; `q:real`; `D:beal_band`; `t:real`; `&0`;
      `u:real`] THEN
    ASM_SIMP_TAC[BEAL_JETS_STRIP_LIT_LEAF; BEAL_JETS_STRIP_LIT_BOT; BEAL_JETS_STRIP_LEAF;
      BEAL_JETS_STRIP_BOT; BEAL_PLACE_ABS_EMB_NUMBER_FIELD; BEAL_PLACE_ABS_EMB_FIN_PLACE]]);;

(* An abbreviation for the type of the frame of a scaled model, for the      *)
(* quotations in the proof of BEAL_JETS_READY_FEEDS; it is removed again at  *)
(* the end of the file.                                                      *)
new_type_abbrev("beal_jb_requests_frame",
 `:(beal_sm_iota->(idx)ring)#(beal_sm_iota->idx->idx)#
   (R->beal_sm_iota->idx)#
   (beal_sector->(real->real)->
    (B,beal_sm_iota)beal_pc_world->
    (beal_sm_iota->(B,beal_sm_iota)beal_pc_samples->idx)->bool)#
   (num#(K->complex)->beal_sector->(real->real)->
    (B,beal_sm_iota)beal_pc_world->
    (beal_sm_iota->(B,beal_sm_iota)beal_pc_samples->idx)->bool)`);;

(* A fed value gives the second jet of every strip that wants the band of *)
(* the slot *)
let BEAL_JETS_READY_FEEDS = prove
 (`!(k:K ring) v e av kappa (Z:beal_sm) (P:beal_prism) b tt W (m:num) c s
    g t x.
        beal_place_abs_emb k v e av /\ beal_sm_scaled_model k v kappa Z /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame (beal_sm_series Z) k
          (tr_arith_fin_place_res_prime k v) av P b tt /\
        beal_jets_ready k v e kappa Z b tt /\
        m <= beal_jets_budget_shifts b /\
        beal_jets_strip b g /\
        beal_sm_feeds k Z W c s t x /\
        beal_jets_strip_wants g (beal_jets_freq k v kappa m)
                              (beal_packet_slot_band s) t
        ==> beal_pc_world_supplies (beal_sm_series Z)
              (\z. ring_additive_group (beal_jets_frame_x tt z)) W c
              (beal_jets_frame_jet (beal_sm_series Z) k P b tt (beal_cut_j c)
                 (m,beal_jets_emb k e (beal_packet_slot_sigma s)) 2 g)
              (beal_jets_frame_push k (tr_arith_fin_place_res_prime k v) b tt x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `number_field (k:K ring) /\ v IN tr_arith_fin_place k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PLACE_ABS_EMB_NUMBER_FIELD;
                  BEAL_PLACE_ABS_EMB_FIN_PLACE];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_READY_POS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  ABBREV_TAC `p = tr_arith_fin_place_res_prime (k:K ring) v` THEN
  SUBGOAL_THEN
   `!si s. beal_packet_slot (k:K ring) s
           ==> (m,beal_jets_emb k e (beal_packet_slot_sigma s)) IN
               beal_jets_slot k /\
               beal_pc_b_probe (beal_sm_series (Z:beal_sm)) si
                 (\z. ring_additive_group
                        (beal_jets_frame_x (tt:beal_jb_requests_frame) z))
                 (beal_jets_frame_jet (beal_sm_series Z) k (P:beal_prism) b tt
                    si (m,beal_jets_emb k e (beal_packet_slot_sigma s)) 2 g)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[beal_packet_slot] THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [REWRITE_TAC[beal_jets_slot; IN_ELIM_THM] THEN
      MATCH_MP_TAC BEAL_JETS_EMB THEN
      MAP_EVERY EXISTS_TAC [`v:K->bool`; `av:complex->real`] THEN
      ASM_REWRITE_TAC[];
      DISCH_TAC THEN MATCH_MP_TAC BEAL_JETS_FRAME_JET THEN
      MAP_EVERY EXISTS_TAC [`p:num`; `av:complex->real`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  UNDISCH_TAC
   `beal_jets_strip_wants g (beal_jets_freq (k:K ring) v kappa m)
      (beal_packet_slot_band (s:beal_packet_slot)) t` THEN
  UNDISCH_TAC `beal_sm_feeds (k:K ring) (Z:beal_sm) W c s t x` THEN
  MAP_EVERY (fun t -> SPEC_TAC(t,t))
   [`x:beal_sm_iota->beal_sm_samples->K`; `t:real`;
    `s:beal_packet_slot`; `c:beal_cut`] THEN
  W(fun (asl,w) ->
      let vs,bod = strip_forall w in
      let pred = list_mk_abs(vs,rand bod) in
      MATCH_MP_TAC(BETA_RULE(ISPECL
       [`k:K ring`; `Z:beal_sm`; `W:beal_sm_world`; pred]
       (derive_strong_induction
         (BEAL_SM_FEEDS_RULES,BEAL_SM_FEEDS_INDUCT))))) THEN
  REPEAT CONJ_TAC THENL
   [(* exact *)
    REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_JETS_FRAME_SUPPLY_EXACT THEN
    MAP_EVERY EXISTS_TAC [`av:complex->real`; `P:beal_prism`; `t:real`] THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC BEAL_JETS_FRAME_CEIL_JET THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `av:complex->real`] THEN
    ASM_SIMP_TAC[] THEN ASM_MESON_TAC[beal_jets_strip_wants];
    (* add *)
    REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_FEEDS_SLOT) THEN
    ASM_SIMP_TAC[BEAL_JETS_FRAME_PUSH_ADD; BEAL_SM_FEEDS_VAL] THEN
    MATCH_MP_TAC BEAL_JB_GATE_SUPPLIES_RING_ADD THEN ASM_SIMP_TAC[ETA_AX];
    (* smul *)
    REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_FEEDS_SLOT) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_FEEDS_VAL) THEN
    MATCH_MP_TAC BEAL_JETS_FRAME_SUPPLY_SMUL THEN
    MAP_EVERY EXISTS_TAC [`av:complex->real`; `P:beal_prism`] THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC BEAL_JETS_FRAME_STABLE_JET THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `av:complex->real`] THEN
    ASM_SIMP_TAC[];
    (* mul *)
    REWRITE_TAC[BEAL_ANGLE_CUT_J] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= t` ASSUME_TAC THENL
     [ASM_MESON_TAC[BEAL_JETS_STRIP_CEIL_NONNEG; beal_jets_strip_wants];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= h` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    EXPAND_TAC "p" THEN MATCH_MP_TAC BEAL_JETS_READY_MUL_TWO THEN
    MAP_EVERY EXISTS_TAC
     [`av:complex->real`; `kappa:real`; `beal_packet_slot_band (s:beal_packet_slot)`; `t:real`;
      `h:real`; `h:real`] THEN
    ASM_REWRITE_TAC[GSYM beal_packet_slot] THEN
    REWRITE_TAC[REAL_ARITH `min h h = h`] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1 / &4 * h` THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    MP_TAC(SPEC `a:beal_angle` BEAL_ANGLE_SMALL) THEN REAL_ARITH_TAC]);;

(* The type abbreviation of the proofs is removed again                      *)
remove_type_abbrev "beal_jb_requests_frame";;

type_invention_error := false;;
