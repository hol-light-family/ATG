(* ========================================================================= *)
(* The Frobenius shift. Twisting a conjugate by the inverse of the           *)
(* Frobenius element multiplies the frequency by p: the first jet at the     *)
(* next shift and the twisted branch lies inside the j-jet of the branch     *)
(* under a j-fold energy bound (contact of the two slots:                    *)
(* BEAL_JETS_FRAME_JET_TWIST). From it: the Frobenius shift of ordinary      *)
(* windows at low energy and of marker supplies                              *)
(* (BEAL_JETS_REALIZES_PROFILE_FROB_IFF, BEAL_JETS_FEEDS_FROB: two of the    *)
(* jet laws, here with the hypothesis beal_jets_lower).                      *)
(*                                                                           *)
(*   beal_jets_twist k v ta      twisting the slot to multiply frequency by  *)
(*                               p (BEAL_JETS_TWIST: an element of the       *)
(*                               Galois group)                               *)
(* Theorems: BEAL_JETS_SUPPLY_OF_COOL, BEAL_JETS_FRAME_ONE,                  *)
(* BEAL_JETS_FREQ_STEP, _STEP_THRESHOLD, BEAL_JETS_TWIST, _TWIST_SPEC,       *)
(* BEAL_JETS_FRAME_JET_TWIST, BEAL_JETS_READY_REALIZES_PROFILE_IFF (not      *)
(* BEAL_JETS_READY_IFF_REALIZES_PROFILE, which is a theorem of               *)
(* Beal/beal_jet_bounds_bridge.ml), BEAL_JETS_REALIZES_PROFILE_FROB_IFF,     *)
(* BEAL_JETS_FEEDS_FROB.                                                     *)
(*                                                                           *)
(* Encoding (Beal/beal_jet_bounds_bridge.ml, Beal/beal_jet_bounds_lower.ml). *)
(* - The Galois group is galois_group (subfield_generated k {},k) I: its     *)
(*   product is composition and its inverse is inverse (Library/galois.ml),  *)
(*   so beal_jets_twist k v ta is ta o inverse (beal_frob k v), with         *)
(*   beal_frob of Beal/beal_frobenius.ml (always an element of the group).   *)
(*   That the field is Galois is galois_extension                            *)
(*   (subfield_generated k {},k) I, a hypothesis of BEAL_JETS_TWIST_SPEC,    *)
(*   BEAL_JETS_FRAME_JET_TWIST, BEAL_JETS_REALIZES_PROFILE_FROB_IFF and      *)
(*   BEAL_JETS_FEEDS_FROB (not of BEAL_JETS_READY_REALIZES_PROFILE_IFF; the  *)
(*   definition of beal_jets_twist does not use it).                         *)
(* - The place datum is (e,av) with beal_place_abs_emb k v e av; the         *)
(*   embedding of a branch ta is beal_jets_emb k e ta; the size of a         *)
(*   difference of values of two branches is av of the complex number (the   *)
(*   form of BEAL_JETS_PRISM_CONTACT_FROB, to which BEAL_JETS_TWIST_SPEC is  *)
(*   applied).                                                               *)
(* - BEAL_JETS_SUPPLY_OF_COOL uses only the series: it is stated for an      *)
(*   arbitrary series L and prime p with the frame block of                  *)
(*   Beal/beal_jet_bounds_curved.ml (as the supply rules of                  *)
(*   Beal/beal_jet_bounds_bridge.ml). BEAL_JETS_FRAME_JET_TWIST is stated    *)
(*   for an arbitrary series with THE PLACE FRAME BLOCK                      *)
(*       beal_pc_series L /\ beal_place_abs_emb k v e av /\                  *)
(*       beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\        *)
(*       beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\            *)
(*       beal_jets_frame L k (tr_arith_fin_place_res_prime k v) av P b tt    *)
(*   (it does not need the series of a scaled model).                        *)
(*   BEAL_JETS_READY_REALIZES_PROFILE_IFF has the model block of             *)
(*   Beal/beal_jet_bounds_bridge.ml.                                         *)
(* - That the discriminant has absolute value 1 at v is                      *)
(*   tr_arith_fin_place_abv k v (ring_of_int k                               *)
(*   (number_field_discriminant k)) = &1 (BEAL_JETS_DISCR_NORM of            *)
(*   Beal/beal_jet_bounds_bridge.ml turns it into the form of the            *)
(*   conditions of the prism); the threshold is beal_jets_threshold          *)
(*   (tr_arith_fin_place_res_prime k v) 1; the Frobenius element acts on     *)
(*   values as \z w. beal_frob k v (x z w), and after the inverse of the     *)
(*   automorphism of a slot as \z w. beal_frob k v                           *)
(*   (inverse (beal_packet_slot_sigma s) (x z w)), as in the laws of         *)
(*   Beal/beal_jet_bounds_jet_laws.ml.                                       *)
(* - The hypotheses beal_jets_lower (:R) (:B) (:I) k and, for a place        *)
(*   datum, beal_jets_available (:B) (:I) k v e av P are those of the        *)
(*   header of Beal/beal_jet_bounds_lower.ml; R is a type variable that      *)
(*   occurs only there.                                                      *)
(* - The profile laws: Beal/beal_profile_existence.ml is loaded.             *)
(*   BEAL_JETS_REALIZES_PROFILE_FROB_IFF and BEAL_JETS_FEEDS_FROB are the    *)
(*   two statements from which Beal/beal_jet_bounds_local_jets.ml proves     *)
(*   the conjuncts of beal_jb_jet_api with the projections                   *)
(*   BEAL_JB_JET_API_REALIZES_PROFILE_FROB and _FEEDS_FROB: they have the    *)
(*   hypotheses of those conjuncts, the hypothesis beal_jets_lower, the      *)
(*   Galois hypothesis and the scaled model.                                 *)
(* - BEAL_JETS_FRAME_ONE: the existential names the predicates of the        *)
(*   budget and of the frame and beal_jets_strip b g; the prism has its      *)
(*   validity as a hypothesis.                                               *)
(* - Integrality of x is a hypothesis of                                     *)
(*   BEAL_JETS_READY_REALIZES_PROFILE_IFF (as in the statements of           *)
(*   Beal/beal_jet_bounds_bridge.ml). BEAL_JETS_REALIZES_PROFILE_FROB_IFF    *)
(*   has NO such hypothesis: each side of the equivalence implies it         *)
(*   (beal_sm_realizes_profile is normalized and the Frobenius element       *)
(*   permutes the integers); BEAL_JETS_FEEDS_FROB gets it from               *)
(*   beal_sm_feeds.                                                          *)
(* - BEAL_JETS_TWIST_SPEC has x in the integers of k;                        *)
(*   BEAL_JETS_STEP_THRESHOLD has number_field k and v a finite place (the   *)
(*   prime is positive).                                                     *)
(* Inputs: Beal/beal_jet_bounds_requests.ml (beal_jets_strip_wants,          *)
(* BEAL_JETS_READY_FEEDS; through it Beal/beal_jet_bounds_bridge.ml,         *)
(* Beal/beal_jet_bounds_marker_readings.ml and                               *)
(* Beal/beal_jet_bounds_jet_laws.ml with beal_frob),                         *)
(* Beal/beal_profile_existence.ml (the profile laws).                        *)
(* Lemmas (prefix BEAL_JB_FROBENIUS_): _GAL (an element of the Galois group  *)
(* and its inverse are                                                       *)
(* permutations of the field that preserve the integers), _SETUP (what the   *)
(* hypothesis beal_jets_lower gives for a scaled model and a window: the     *)
(* beginning of the proofs of BEAL_JETS_REALIZES_PROFILE_FROB_IFF and        *)
(* BEAL_JETS_FEEDS_FROB); and a type abbreviation for the quotations of the  *)
(* proofs (beal_jb_frobenius_frame, removed again at the end of the file).   *)
(* Arithmetic priority: real. The natural-number binders m, j are annotated. *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_jet_bounds_requests.ml";;
needs "Beal/beal_profile_existence.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Supply through cooled probes; a frame with one shift.                     *)
(* ------------------------------------------------------------------------- *)

(* An abbreviation for the type of the frame of a scaled model, for the      *)
(* quotations in the proofs of this file; it is removed again at the end of  *)
(* the file.                                                                 *)
new_type_abbrev("beal_jb_frobenius_frame",
 `:(beal_sm_iota->(idx)ring)#(beal_sm_iota->idx->idx)#
   (R->beal_sm_iota->idx)#
   (beal_sector->(real->real)->
    (B,beal_sm_iota)beal_pc_world->
    (beal_sm_iota->(B,beal_sm_iota)beal_pc_samples->idx)->bool)#
   (num#(K->complex)->beal_sector->(real->real)->
    (B,beal_sm_iota)beal_pc_world->
    (beal_sm_iota->(B,beal_sm_iota)beal_pc_samples->idx)->bool)`);;

let BEAL_JETS_SUPPLY_OF_COOL = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) W c
    A B t x.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        beal_pc_b_probe L (beal_cut_j c) (\i. ring_additive_group (beal_jets_frame_x tt i)) A /\
        beal_pc_b_probe L (beal_cut_j c) (\i. ring_additive_group (beal_jets_frame_x tt i)) B /\
        &0 <= t /\
        beal_pc_world_has_tap_mod L k W c t 0 x /\
        beal_pc_world_supplies L (\i. ring_additive_group (beal_jets_frame_x tt i)) W c B
          (beal_jets_frame_push k p b tt x) /\
        beal_pc_probe_le
          (beal_pc_b_probe_cool L (beal_cut_j c) (\i. ring_additive_group (beal_jets_frame_x tt i)) A t)
          (beal_pc_b_probe_cool L (beal_cut_j c) (\i. ring_additive_group (beal_jets_frame_x tt i)) B t)
        ==> beal_pc_world_supplies L (\i. ring_additive_group (beal_jets_frame_x tt i)) W c A
              (beal_jets_frame_push k p b tt x)`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_TYPING_TAC THEN
  ABBREV_TAC
   `X = \i:I. ring_additive_group (beal_jets_frame_x (tt:beal_frame) i)` THEN
  ABBREV_TAC
   `T0 = beal_pc_probe_tap (L:beal_series) (beal_cut_j c) X (beal_cone_up t)` THEN
  SUBGOAL_THEN
   `beal_pc_probe (L:beal_series) (beal_cut_j c) X A /\
    beal_pc_probe L (beal_cut_j c) X B /\
    beal_pc_probe L (beal_cut_j c) X T0`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_PROBE_TAP; BEAL_PC_B_PROBE_RAW];
    ALL_TAC] THEN
  REWRITE_TAC[beal_pc_world_supplies] THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_MONO THEN
  EXISTS_TAC
   `beal_pc_probe_focus (L:beal_series) (beal_cut_j c) X
      (beal_pc_probe_sup B T0) (beal_cut_i c) (vec 0)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_PC_PROBE_FOCUS_SUP; BEAL_CUT_LE; BEAL_PC_WORLD_HAS_SUP] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[GSYM beal_pc_world_supplies]; ALL_TAC] THEN
    MAP_EVERY EXPAND_TAC ["T0"; "X"] THEN
    REWRITE_TAC[GSYM beal_pc_probe_mask; beal_jets_frame_push] THEN
    MATCH_MP_TAC BEAL_PC_WORLD_HAS_TAP_MOD_SEND_EXACT THEN
    ASM_SMT_TAC[NUMBER_FIELD_IMP_FIELD; GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP;
      BEAL_JETS_FRAME_GLOBAL];
    ASM_SMT_TAC[BEAL_PC_PROBE_FOCUS_MONO; BEAL_CUT_LE; BEAL_PC_PROBE_SUP; BEAL_PC_PROBE_LE_TRANS;
      BEAL_PC_PROBE_LE_SUP_LEFT; BEAL_PC_B_PROBE_SHIFT_COOL; BEAL_PC_PROBE_SHIFT_LE_SHIFT_IFF;
        BEAL_PC_B_PROBE_RAW; BEAL_PC_B_PROBE_COOL]]);;

(* A ready frame with one shift and a strip that is a given window at the    *)
(* frequency of the first shift                                              *)
let BEAL_JETS_FRAME_ONE = prove
 (`!(k:K ring) v e av (P:beal_prism) kappa (Z:beal_sm) f.
        beal_place_abs_emb k v e av /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\
        beal_jets_available (:B) (:I) k v e av P /\
        beal_sm_scaled_model k v kappa Z /\ &0 < kappa /\
        beal_prof_window (&0) f
        ==> ?b tt g.
                beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
                beal_jets_frame (beal_sm_series Z) k (tr_arith_fin_place_res_prime k v) av P b tt /\
                beal_jets_strip b g /\
                beal_jets_ready k v e kappa Z b tt /\
                1 <= beal_jets_budget_shifts b /\
                (!r. &0 < r ==> g r = f (beal_jets_freq k v kappa 1 * r))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `q = beal_jets_freq (k:K ring) v kappa 1` THEN
  SUBGOAL_THEN `&0 < q` ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN ASM_SIMP_TAC[BEAL_JETS_FREQ_POS; BEAL_PLACE_ABS_EMB_NUMBER_FIELD;
      BEAL_PLACE_ABS_EMB_FIN_PLACE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`&0`; `f:real->real`; `q:real`] BEAL_PROF_WINDOW_DILATE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN MP_TAC th) THEN
  REWRITE_TAC[beal_prof_window; beal_prof_radial] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (X_CHOOSE_TAC `M:real`) (K ALL_TAC))))
   (X_CHOOSE_TAC `u:real`)) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `e:K->complex`; `av:complex->real`;
    `P:beal_prism`; `kappa:real`; `Z:beal_sm`;
    `max u (&1) * max M (&0)`; `1`; `0`] BEAL_JETS_AVAILABLE) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:beal_budget` THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC `beal_jets_strip_clip b (\r. (f:real->real) (q * r))` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_JETS_STRIP_CLIP];
    ALL_TAC] THEN
  X_GEN_TAC `r:real` THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_JETS_STRIP_CLIP_OF_LOW THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_BUDGET_POS) THEN
  ASM_CASES_TAC `u <= r` THENL
   [ASM_SIMP_TAC[REAL_MUL_RZERO; REAL_LT_IMP_LE]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `max u (&1) * max M (&0)` THEN ASM_SMT_TAC[REAL_LE_MUL2]);;

let BEAL_JETS_FREQ_STEP = prove
 (`!(k:K ring) v kappa r.
        &(tr_arith_fin_place_res_prime k v) * (beal_jets_freq k v kappa 0 * r) =
        beal_jets_freq k v kappa 1 * r`,
  REWRITE_TAC[beal_jets_freq; real_pow; REAL_POW_1] THEN REAL_ARITH_TAC);;

let BEAL_JETS_STEP_THRESHOLD = prove
 (`!(k:K ring) v kappa r d C.
        number_field k /\ v IN tr_arith_fin_place k /\ &0 < kappa /\
        beal_jets_freq k v kappa 1 * r * d <= kappa * C
        ==> r * d <= C / &(tr_arith_fin_place_res_prime k v)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_jets_freq; REAL_POW_1] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ; TR_ARITH_FIN_PLACE_RES_PRIME_POS] THEN
  MATCH_MP_TAC REAL_LE_LCANCEL_IMP THEN EXISTS_TAC `kappa:real` THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The twist by the Frobenius element.                                       *)
(* ------------------------------------------------------------------------- *)

(* Twisting the slot to multiply frequency by p *)
let beal_jets_twist = new_definition
 `beal_jets_twist (k:K ring) (v:K->bool) (ta:K->K) =
    ta o inverse (beal_frob k v)`;;

(* The twist is an element of the Galois group *)
let BEAL_JETS_TWIST = prove
 (`!(k:K ring) v ta.
        ta IN group_carrier (galois_group (subfield_generated k {},k) I)
        ==> beal_jets_twist k v ta IN group_carrier (galois_group (subfield_generated k {},k) I)`,
  ASM_SMT_TAC[beal_jets_twist; GROUP_INV; BEAL_FROB; GALOIS_GROUP; GROUP_MUL]);;

(* an element of the Galois group and its inverse: permutations of the       *)
(* field that preserve the integers                                          *)
let BEAL_JB_FROBENIUS_GAL = prove
 (`!(k:K ring) ta.
        ta IN group_carrier (galois_group (subfield_generated k {},k) I)
        ==> ta permutes ring_carrier k /\
            inverse ta permutes ring_carrier k /\
            inverse ta IN
            group_carrier (galois_group (subfield_generated k {},k) I) /\
            (!x. ta (inverse ta x) = x) /\ (!x. inverse ta (ta x) = x) /\
            (!x. x IN ring_carrier k ==> ta x IN ring_carrier k) /\
            (!x. x IN ring_carrier k ==> inverse ta x IN ring_carrier k) /\
            (!x. x IN ring_carrier (ring_of_integers k)
                 ==> ta x IN ring_carrier (ring_of_integers k)) /\
            (!x. x IN ring_carrier (ring_of_integers k)
                 ==> inverse ta x IN ring_carrier (ring_of_integers k))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_GROUP_RING_OF_INTEGERS) THEN
  MP_TAC(ISPECL [`I:K->K`; `subfield_generated (k:K ring) {}`; `k:K ring`;
                 `inverse (ta:K->K)`] GALOIS_GROUP_RING_OF_INTEGERS) THEN
  ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; GALOIS_GROUP] THEN ASM_SMT_TAC[IN_GALOIS_GROUP;
    PERMUTES_INVERSES;
    PERMUTES_IN_IMAGE; GROUP_INV; GALOIS_GROUP]);;

let BEAL_JETS_TWIST_SPEC = prove
 (`!(k:K ring) v e av ta x.
        beal_place_abs_emb k v e av /\ galois_extension (subfield_generated k {},k) I /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I) /\
        x IN ring_carrier (ring_of_integers k)
        ==> av (beal_jets_emb k e (beal_jets_twist k v ta) x -
                beal_jets_emb k e ta x pow (tr_arith_fin_place_res_prime k v)) < &1`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PLACE_ABS_EMB_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PLACE_ABS_EMB_FIN_PLACE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PLACE_ABS_EMB_HOM) THEN
  MP_TAC(SPEC_ALL BEAL_JB_FROBENIUS_GAL) THEN
  MP_TAC(ISPECL [`k:K ring`; `beal_frob (k:K ring) v`]
    BEAL_JB_FROBENIUS_GAL) THEN
  ASM_REWRITE_TAC[BEAL_FROB] THEN
  ABBREV_TAC `fr = beal_frob (k:K ring) v` THEN
  ABBREV_TAC `p = tr_arith_fin_place_res_prime (k:K ring) v` THEN
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `y = inverse (ta:K->K) x` THEN
  SUBGOAL_THEN
   `(x:K) IN ring_carrier k /\
    (y:K) IN ring_carrier (ring_of_integers k) /\ y IN ring_carrier k /\
    (fr:K->K) y IN ring_carrier k /\
    ring_pow k y p IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_jets_emb (k:K ring) e (beal_jets_twist k v ta) x = e ((fr:K->K) y) /\
    beal_jets_emb k e ta x = e y`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_SIMP_TAC[BEAL_JETS_EMB_APPLY] THEN AP_TERM_TAC THEN
    ASM_REWRITE_TAC[beal_jets_twist] THEN
    MP_TAC(ISPECL [`(ta:K->K) o inverse (fr:K->K)`; `ring_carrier (k:K ring)`]
      PERMUTES_INVERSE_EQ) THEN
    ASM_SMT_TAC[PERMUTES_COMPOSE; o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(e:K->complex) ((fr:K->K) y) - e y pow p =
    e (ring_sub k (fr y) (ring_pow k y p))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_POW; algebraic_numbers;
     RING_SUB_SUBRING_GENERATED; RING_POW_SUBRING_GENERATED; COMPLEX_RING_SUB; COMPLEX_RING_POW];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `e:K->complex`; `av:complex->real`;
    `ring_sub k ((fr:K->K) y) (ring_pow k y p)`] BEAL_PLACE_ABS_EMB_NORM) THEN
  ASM_SMT_TAC[RING_SUB; BEAL_FROB_SPEC]);;

(* Contact with the next-shift slot moves its first jet inside this slot's   *)
(* j-jet, under a j-fold energy bound                                        *)
let BEAL_JETS_FRAME_JET_TWIST = prove
 (`!(L:beal_series) (k:K ring) v e av (P:beal_prism) b (tt:beal_frame) si
    ta (j:num) g.
        beal_pc_series L /\ beal_place_abs_emb k v e av /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame L k (tr_arith_fin_place_res_prime k v) av P b tt /\
        galois_extension (subfield_generated k {},k) I /\
        tr_arith_fin_place_abv k v (ring_of_int k (number_field_discriminant k)) = &1 /\
        1 <= beal_jets_budget_shifts b /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I) /\
        j <= 2 /\ beal_jets_strip b g /\
        beal_jets_strip_low g (&j * beal_jets_threshold (tr_arith_fin_place_res_prime k v) 1)
        ==> beal_pc_probe_le
              (beal_jets_frame_jet L k P b tt si
                 (1,beal_jets_emb k e (beal_jets_twist k v ta)) 1 g)
              (beal_jets_frame_jet L k P b tt si
                 (0,beal_jets_emb k e ta) j g)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_JETS_DISCR_NORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(GEN `x:K` (SPEC_ALL BEAL_JETS_TWIST_SPEC)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `p = tr_arith_fin_place_res_prime (k:K ring) v` THEN
  BEAL_JETS_FRAME_TYPING_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_PRISM_PABS) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [BEAL_PABS]) THEN
  SUBGOAL_THEN `integral_domain (pbeal_cp av) /\ &0 < &p`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[PBEAL_M4_CP_DOMAIN; PRIME_IMP_NZ];
    ALL_TAC] THEN
  ABBREV_TAC `h = beal_jets_emb (k:K ring) e (beal_jets_twist k v ta)` THEN
  ABBREV_TAC `g0 = beal_jets_emb (k:K ring) e ta` THEN
  SUBGOAL_THEN
   `(h:K->complex) IN complex_embeddings k /\
    (g0:K->complex) IN complex_embeddings k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_JETS_EMB; BEAL_JETS_TWIST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(1,(h:K->complex)) IN beal_jets_slot k /\
    (0,(g0:K->complex)) IN beal_jets_slot k`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[beal_jets_slot; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `pbeal_cnorm av
      (beal_jets_prism_ev (P:beal_prism) (1,(h:K->complex))
         (beal_jets_prism_eta P (0,(g0:K->complex)))) = inv (&p)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:K ring`; `p:num`; `av:complex->real`; `P:beal_prism`; `0`;
      `g0:K->complex`; `h:K->complex`] BEAL_JETS_PRISM_CONTACT_FROB) THEN
    ASM_SIMP_TAC[ADD_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC BEAL_JETS_CP_NORM_P THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_jets_prism_w p av (P:beal_prism) (1,(h:K->complex))
      (beal_jets_prism_eta P (0,(g0:K->complex))) =
    beal_jets_threshold p 1`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[beal_jets_prism_w; beal_jets_threshold; lib_rlog; REAL_INV_EQ_0; REAL_LT_IMP_NZ;
      REAL_ABS_INV; LOG_INV; REAL_ARITH `&0 < x ==> abs x = x`; REAL_NEG_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow (beal_jets_prism_ring (P:beal_prism))
      (beal_jets_prism_eta P (0,(g0:K->complex))) j IN
    ring_carrier (beal_jets_prism_ring P)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW; BEAL_JETS_PRISM_ETA]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(beal_jets_prism_ev (P:beal_prism) (1,(h:K->complex))
        (ring_pow (beal_jets_prism_ring P)
           (beal_jets_prism_eta P (0,(g0:K->complex))) j) =
      ring_0 (pbeal_cp av))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:K ring`; `p:num`; `av:complex->real`; `P:beal_prism`;
      `(1,(h:K->complex))`] BEAL_JETS_PRISM_EV) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th; BEAL_JETS_PRISM_ETA] THEN
      MP_TAC(GEN_REWRITE_RULE I [ring_homomorphism] th)) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[INTEGRAL_DOMAIN_POW_EQ_0; BEAL_JETS_PRISM_EV_ETA_NE; BEAL_JETS_PRISM_ETA];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_JETS_FRAME_JET_EQ_KER; LE_0; BEAL_JETS_COEFF_LE_KER; BEAL_JETS_FRAME_JET;
    BEAL_JETS_FRAME_F; BEAL_JETS_FRAME_JET_LE; BEAL_JETS_FRAME_ONE_SCALAR; BEAL_JETS_PRISM_W_POW;
    BEAL_JETS_STRIP_TILT_EQ_BOT; BEAL_JETS_FRAME_JET_BOT; BEAL_JETS_PRISM_ETA]);;

(* ------------------------------------------------------------------------- *)
(* The Frobenius shift of windows and of marker supplies.                    *)
(* ------------------------------------------------------------------------- *)

(* For a ready frame: the window is realized at the values                   *)
(* inverse ta (x z w) iff the world supplies the first jet at the shift m    *)
(* and the branch ta (no Galois hypothesis)                                  *)
let BEAL_JETS_READY_REALIZES_PROFILE_IFF = prove
 (`!(k:K ring) v e av kappa (Z:beal_sm) (P:beal_prism) b tt W c (m:num) ta
    f g x.
        beal_place_abs_emb k v e av /\ beal_sm_scaled_model k v kappa Z /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame (beal_sm_series Z) k
          (tr_arith_fin_place_res_prime k v) av P b tt /\
        beal_jets_ready k v e kappa Z b tt /\
        m <= beal_jets_budget_shifts b /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I) /\
        beal_prof_window (&0) f /\ beal_jets_strip b g /\
        (!z w. x z w IN ring_carrier (ring_of_integers k)) /\
        (!r. &0 < r ==> g r = f (beal_jets_freq k v kappa m * r))
        ==> (beal_sm_realizes_profile k Z W c f (\z w. inverse ta (x z w)) <=>
             beal_pc_world_typed (beal_sm_series Z) W (beal_cut_i c) x /\
             beal_pc_world_at (beal_sm_series Z) W (vec 0) x /\
             beal_pc_world_supplies (beal_sm_series Z)
               (\z. ring_additive_group (beal_jets_frame_x tt z)) W c
               (beal_jets_frame_jet (beal_sm_series Z) k P b tt (beal_cut_j c)
                  (m,beal_jets_emb k e ta) 1 g)
               (beal_jets_frame_push k (tr_arith_fin_place_res_prime k v) b tt x))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[BEAL_JETS_READY_TYPED];
      ASM_SIMP_TAC[BEAL_JETS_READY_FLOOR];
      MATCH_MP_TAC BEAL_JETS_READY_OF_REALIZES_PROFILE THEN
      ASM_SMT_TAC[]];
    STRIP_TAC THEN
    MP_TAC(SPEC_ALL BEAL_JETS_READY_REALIZES_PROFILE) THEN
    ASM_SIMP_TAC[REAL_LE_REFL]]);;

(* what the hypothesis beal_jets_lower gives for a scaled model and a        *)
(* window (the beginning of the proofs of                                    *)
(* BEAL_JETS_REALIZES_PROFILE_FROB_IFF and BEAL_JETS_FEEDS_FROB): a place    *)
(* datum, a prism and a ready frame with one shift whose strip is the        *)
(* window at the frequency of the first shift                                *)
let BEAL_JB_FROBENIUS_SETUP = prove
 (`!(k:K ring) v kappa (Z:beal_sm) f.
        beal_jets_lower (:R) (:B) (:I) k /\
        beal_sm_scaled_model k v kappa Z /\ &0 < kappa /\
        beal_prof_window (&0) f
        ==> ?e av (P:beal_prism) b tt g.
                beal_place_abs_emb k v e av /\
                beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\
                beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
                beal_jets_frame (beal_sm_series Z) k
                  (tr_arith_fin_place_res_prime k v) av P b tt /\
                beal_jets_strip b g /\
                beal_jets_ready k v e kappa Z b tt /\
                1 <= beal_jets_budget_shifts b /\
                (!r. &0 < r ==> g r = f (beal_jets_freq k v kappa 1 * r))`,
  ASM_SMT_TAC[BEAL_SM_NUMBER_FIELD; BEAL_SM_FIN_PLACE; BEAL_PLACE_ABS_EMB_EXISTS;
    BEAL_JETS_LOWER_PRISM; BEAL_JETS_FRAME_ONE]);;

(* The Frobenius shift of ordinary windows at low energy *)
let BEAL_JETS_REALIZES_PROFILE_FROB_IFF = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W c f x.
        beal_jets_lower (:R) (:B) (:I) k /\
        galois_extension (subfield_generated k {},k) I /\
        beal_sm_scaled_model k v kappa Z /\ &0 < kappa /\
        tr_arith_fin_place_abv k v (ring_of_int k (number_field_discriminant k)) = &1 /\
        beal_prof_window (&0) f /\
        (!r. &0 < r ==> r * f r <= kappa * log(&(tr_arith_fin_place_res_prime k v)))
        ==> (beal_sm_realizes_profile k Z W c
               (\r. f (&(tr_arith_fin_place_res_prime k v) * r)) x <=>
             beal_sm_realizes_profile k Z W c f
               (\z w. beal_frob k v (x z w)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_JB_FROBENIUS_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_FIN_PLACE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_RES_PRIME) THEN
  MP_TAC(ISPECL [`k:K ring`; `beal_frob (k:K ring) v`]
    BEAL_JB_FROBENIUS_GAL) THEN
  REWRITE_TAC[BEAL_FROB] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(I:K->K) IN group_carrier (galois_group (subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [MESON_TAC[GROUP_ID; GALOIS_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `inverse (beal_jets_twist (k:K ring) v I) = beal_frob k v`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[beal_jets_twist; I_O_ID; PERMUTES_INVERSE_INVERSE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_jets_frame_jet (beal_sm_series (Z:beal_sm)) (k:K ring)
      (P:beal_prism) b (tt:beal_jb_frobenius_frame) (beal_cut_j c)
      (1,beal_jets_emb k e (beal_jets_twist k v I)) 1 g =
    beal_jets_frame_jet (beal_sm_series Z) k P b tt (beal_cut_j c)
      (0,beal_jets_emb k e I) 1 g`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_PC_B_PROBE_EQ_OF_CAP_LE THEN
    MAP_EVERY EXISTS_TAC
     [`beal_sm_series (Z:beal_sm)`; `beal_cut_j c`;
      `\z:beal_sm_iota. ring_additive_group
          (beal_jets_frame_x (tt:beal_jb_frobenius_frame) z)`] THEN
    ASM_SIMP_TAC[BEAL_JETS_FRAME_JET; BEAL_JETS_FRAME_CAP_ONE; LE_0;
                 REAL_LE_REFL; beal_jets_slot; IN_ELIM_THM; BEAL_JETS_EMB; BEAL_JETS_TWIST] THEN
    MATCH_MP_TAC BEAL_JETS_FRAME_JET_TWIST THEN
    EXISTS_TAC `av:complex->real` THEN
    ASM_SIMP_TAC[ARITH; REAL_MUL_LID; beal_jets_strip_low;
                    beal_jets_threshold; REAL_POW_1] THEN
    ASM_SMT_TAC[BEAL_JETS_STEP_THRESHOLD; REAL_MUL_ASSOC; REAL_LT_MUL; BEAL_JETS_FREQ_POS];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `!z w. (x:beal_sm_iota->beal_sm_samples->K) z w IN ring_carrier (ring_of_integers k)`
  THENL
   [MP_TAC(INST [`0`,`m:num`; `I:K->K`,`ta:K->K`;
      `\r. (f:real->real) (&(tr_arith_fin_place_res_prime (k:K ring) v) * r)`,
      `f:real->real`] (SPEC_ALL BEAL_JETS_READY_REALIZES_PROFILE_IFF)) THEN
    ASM_SIMP_TAC[LE_0; INVERSE_I; I_THM; ETA_AX; BEAL_PROF_WINDOW_DILATE;
      REAL_OF_NUM_LT; LT_NZ; PRIME_IMP_NZ; BEAL_JETS_FREQ_STEP] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(INST [`1`,`m:num`; `beal_jets_twist (k:K ring) v I`,`ta:K->K`]
      (SPEC_ALL BEAL_JETS_READY_REALIZES_PROFILE_IFF)) THEN
    ASM_SIMP_TAC[BEAL_JETS_TWIST] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
    ASM_SMT_TAC[beal_sm_realizes_profile]]);;

(* The Frobenius shift of marker supplies *)
let BEAL_JETS_FEEDS_FROB = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W c f s a t x.
        beal_jets_lower (:R) (:B) (:I) k /\
        galois_extension (subfield_generated k {},k) I /\
        beal_sm_scaled_model k v kappa Z /\ &0 < kappa /\
        tr_arith_fin_place_abv k v (ring_of_int k (number_field_discriminant k)) = &1 /\
        beal_prof_window (&0) f /\
        &0 <= a /\ a <= t /\
        (!r. &0 < r
             ==> r * (f r - a) <=
                 kappa * (&2 * log(&(tr_arith_fin_place_res_prime k v)))) /\
        (!r. &0 < r
             ==> f (&(tr_arith_fin_place_res_prime k v) * r) <=
                 beal_band_up (beal_packet_slot_band s) a t r) /\
        beal_sm_feeds k Z W c s t x /\
        beal_pc_world_has_tap_mod (beal_sm_series Z) k W c a 0 x
        ==> beal_sm_realizes_profile k Z W c f
              (\z w. beal_frob k v
                       (inverse (beal_packet_slot_sigma s) (x z w)))`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "en" o check (free_in `log` o concl)) THEN
  MP_TAC(SPEC_ALL BEAL_JB_FROBENIUS_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_FIN_PLACE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_RES_PRIME) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_PRIME_GT) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_LOG_PRIME_POS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_FEEDS_VAL) THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [beal_packet_slot] o
    MATCH_MP BEAL_SM_FEEDS_SLOT) THEN
  ABBREV_TAC `p = tr_arith_fin_place_res_prime (k:K ring) v` THEN
  ABBREV_TAC `sg = beal_packet_slot_sigma (s:beal_packet_slot)` THEN
  ABBREV_TAC `q1 = beal_jets_freq (k:K ring) v kappa 1` THEN
  SUBGOAL_THEN `!r. q1 * r = &p * kappa * r` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_JETS_FREQ_STEP; BEAL_JETS_FREQ_ZERO]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `beal_frob (k:K ring) v`]
    BEAL_JB_FROBENIUS_GAL) THEN
  REWRITE_TAC[BEAL_FROB] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `sg:K->K`] BEAL_JB_FROBENIUS_GAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `v:K->bool`; `sg:K->K`] BEAL_JETS_TWIST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!y. inverse (beal_jets_twist (k:K ring) v sg) y =
        beal_frob k v (inverse sg y)`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[beal_jets_twist] THEN
    MP_TAC(ISPECL [`(sg:K->K) o inverse (beal_frob (k:K ring) v)`;
                   `ring_carrier (k:K ring)`] PERMUTES_INVERSE_EQ) THEN
    ASM_SIMP_TAC[PERMUTES_COMPOSE; o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(1,beal_jets_emb (k:K ring) e (beal_jets_twist k v sg)) IN
    beal_jets_slot k /\
    (0,beal_jets_emb k e sg) IN beal_jets_slot k`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[beal_jets_slot; IN_ELIM_THM] THEN ASM_MESON_TAC[BEAL_JETS_EMB];
    ALL_TAC] THEN
  ABBREV_TAC
   `D = beal_band_scale (beal_packet_slot_band (s:beal_packet_slot))
                        (inv kappa)` THEN
  SUBGOAL_THEN
   `!r. r IN beal_band_set D <=>
        kappa * r IN beal_band_set (beal_packet_slot_band (s:beal_packet_slot))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_BAND_MEM_SCALE; REAL_LT_INV_EQ; real_div; REAL_INV_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!r. &0 < r
        ==> g r <= beal_band_up (beal_packet_slot_band (s:beal_packet_slot))
                                a t (kappa * r)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_jets_strip b (beal_jets_strip_cut g D) /\
    beal_jets_strip b (beal_jets_strip_cool g a) /\
    beal_jets_strip b (beal_jets_strip_cool (beal_jets_strip_cut g D) a)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_JETS_STRIP_CUT; BEAL_JETS_STRIP_COOL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_jets_strip_wants (beal_jets_strip_cut g D)
      (beal_jets_freq (k:K ring) v kappa 0)
      (beal_packet_slot_band (s:beal_packet_slot)) t`
  ASSUME_TAC THENL
   [REWRITE_TAC[beal_jets_strip_wants; beal_jets_strip_ceil;
                BEAL_JETS_FREQ_ZERO; beal_jets_strip_cut] THEN
    ASM_SMT_TAC[BEAL_BAND_UP_OF_MEM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_jets_strip_cool (beal_jets_strip_cut g D) a =
    beal_jets_strip_cool g a`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_JETS_STRIP_EXT_POS THEN EXISTS_TAC `b:beal_budget` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `r:real` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[BEAL_JETS_STRIP_COOL_APPLY] THEN
    ASM_SMT_TAC[beal_jets_strip_cut; BEAL_BAND_UP_OF_NOT_MEM];
    ALL_TAC] THEN
  MP_TAC(INST [`1`,`m:num`; `beal_jets_twist (k:K ring) v sg`,`ta:K->K`]
    (SPEC_ALL BEAL_JETS_READY_REALIZES_PROFILE_IFF)) THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_HAS_TAP_MOD_TYPED;
               BEAL_PC_WORLD_HAS_TAP_MOD_FLOOR] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC BEAL_JETS_SUPPLY_OF_COOL THEN
  MAP_EVERY EXISTS_TAC
   [`av:complex->real`; `P:beal_prism`;
    `beal_jets_frame_jet (beal_sm_series (Z:beal_sm)) (k:K ring)
       (P:beal_prism) b (tt:beal_jb_frobenius_frame) (beal_cut_j c)
       (0,beal_jets_emb k e sg) 2 (beal_jets_strip_cut g D)`;
    `a:real`] THEN
  ASM_SIMP_TAC[BEAL_JETS_FRAME_JET; BEAL_JETS_FRAME_JET_COOL] THEN
  CONJ_TAC THENL
   [MP_TAC(INST [`0`,`m:num`; `beal_jets_strip_cut g D`,`g:real->real`]
      (SPEC_ALL BEAL_JETS_READY_FEEDS)) THEN
    ASM_REWRITE_TAC[LE_0];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_JETS_FRAME_JET_TWIST THEN
  EXISTS_TAC `av:complex->real` THEN ASM_REWRITE_TAC[ARITH; beal_jets_strip_low;
    beal_jets_threshold; REAL_POW_1] THEN
  X_GEN_TAC `r:real` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[BEAL_JETS_STRIP_COOL_APPLY] THEN
  SUBGOAL_THEN `r * (g r - a) <= (&2 * log(&p)) / &p` MP_TAC THENL
   [MP_TAC(ISPECL
     [`k:K ring`; `v:K->bool`; `kappa:real`; `r:real`;
      `(g:real->real) r - a`; `&2 * log(&p)`] BEAL_JETS_STEP_THRESHOLD) THEN
    ASM_SMT_TAC[REAL_LT_MUL];
    ASM_SIMP_TAC[]] THEN
  ASM_SMT_TAC[REAL_LE_DIV; real_max]);;

(* The type abbreviation of the proofs is removed again                      *)
remove_type_abbrev "beal_jb_frobenius_frame";;

type_invention_error := false;;
