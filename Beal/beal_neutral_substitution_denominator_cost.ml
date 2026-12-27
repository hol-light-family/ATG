(* ========================================================================= *)
(* The cost of a denominator place: a two-layer feed, shifted up the         *)
(* Frobenius ladder, gives a window with a boost worth two denominators      *)
(* (BEAL_NS_TWO_LAYER); with it a loose row at a denominator place, applied  *)
(* to exactly tapped signals whose slot values are fed, realizes its profile *)
(* at the cooled height (BEAL_NS_REALIZES_ROW_OF_LOOSE).                     *)
(*                                                                           *)
(* The jet laws. Both theorems have the typing hypotheses only               *)
(* (galois_extension (subfield_generated k {},k) I, the scaled model), never *)
(* beal_jb_jet_api as a hypothesis (see Beal/beal_jet_bounds_jet_laws.ml).   *)
(* In the proof of BEAL_NS_TWO_LAYER the jet law is                          *)
(*   BEAL_JB_JET_API_FEEDS_FROB (MATCH_MP BEAL_JETS_JETS (galois /\ model))  *)
(* with BEAL_JETS_JETS of Beal/beal_jet_bounds_local_jets.ml;                *)
(* BEAL_NS_REALIZES_ROW_OF_LOOSE uses BEAL_NS_TWO_LAYER.                     *)
(*                                                                           *)
(* Encoding (that of Beal/beal_neutral_substitution_row_realization.ml).     *)
(* - BEAL_NS_TWO_LAYER is for a number field of any type (k:K ring; no input *)
(*   occurs); BEAL_NS_REALIZES_ROW_OF_LOOSE has the input s and is at the    *)
(*   type complex (k:complex ring with beal_spectral_field k, s:beal_input   *)
(*   with beal_spectral_input k emb s; the scaled model is annotated         *)
(*   (Z:(complex->B)#(I)net#(I->beal_lm)#(I->real)#(I->real))).              *)
(* - The window laws are the hypothesis beal_sm_window_laws k v kappa Z of   *)
(*   BEAL_NS_REALIZES_ROW_OF_LOOSE; BEAL_NS_TWO_LAYER has no window laws.    *)
(* - That the discriminant is a unit at v is tr_arith_fin_place_abv k v      *)
(*   (ring_of_int k (number_field_discriminant k)) = &1; the residue prime   *)
(*   of v is tr_arith_fin_place_res_prime k v; the slot is the pair          *)
(*   (ta,beal_band_scale bi kappa); the conclusion of BEAL_NS_TWO_LAYER is   *)
(*   about \z w. beal_frob k v (inverse ta (x z w)), the form of             *)
(*   BEAL_JB_JET_API_FEEDS_FROB after BEAL_PACKET_SLOT_CLAUSES.              *)
(* - The pair y of world values, its conjugate by sg and the slot values     *)
(*   (the row of the slot of ta applied to y) are written as in the          *)
(*   definition of beal_ns_supply (Beal/beal_neutral_substitution_rule.ml):  *)
(*   with the ring operations of k and the row                               *)
(*   beal_spectral_input_l s (beal_spectral_input_slot s ta).                *)
(* - A loose row chi at v: beal_ns_loose k s (beal_frob k) v chi.            *)
(* - BEAL_NS_TWO_LAYER: ta in the Galois group is not a hypothesis           *)
(*   (beal_sm_feeds gives the slot: BEAL_SM_FEEDS_SLOT), nor the integrality *)
(*   of x (beal_pc_world_has_tap_mod is normalized).                         *)
(* - BEAL_NS_REALIZES_ROW_OF_LOOSE: the typing of the row chi in k is        *)
(*   written out (it also follows from beal_ns_loose for a valid input).     *)
(* Inputs: Beal/beal_neutral_substitution_row_realization.ml                 *)
(* (beal_ns_realizes_row, BEAL_NS_REALIZES_ROW_OF_LINEAR_COMBINATION, the    *)
(* lemmas BEAL_NS_RR_...), Beal/beal_neutral_substitution_cooling.ml         *)
(* (beal_ns_cooling, BEAL_NS_COOLING_POS, BEAL_NS_COOLING_BUDGET;            *)
(* beal_ns_denominators through it), Beal/beal_jet_bounds_jet_laws.ml        *)
(* (beal_sm_feeds, BEAL_JB_JET_API_FEEDS_FROB; beal_frob through it), the    *)
(* jet laws of Beal/beal_jet_bounds_local_jets.ml (BEAL_JETS_JETS).          *)
(* Proof notes. BEAL_NS_TWO_LAYER: BEAL_JB_JET_API_FEEDS_FROB at g = the lid *)
(* profile, the slot (ta,beal_band_scale bi kappa), a := a * t,              *)
(* t := a * (t + dl); the two profile inequalities by cases on membership in *)
(* the scaled band (BEAL_BAND_LID_OF_MEM, _OF_NOT_MEM, BEAL_BAND_UP_OF_MEM,  *)
(* BEAL_BAND_MEM_SCALE, BEAL_NS_DENOMINATORS_BAND, BEAL_NS_COOLING_POS,      *)
(* BEAL_NS_COOLING_BUDGET, BEAL_BAND_WINDOW_LID).                            *)
(* BEAL_NS_REALIZES_ROW_OF_LOOSE: ta = sg^-1 * beal_frob k v (group_mul of   *)
(* the Galois group is composition); BEAL_SPECTRAL_INPUT_SLOT_EQ twice;      *)
(* BEAL_NS_TWO_LAYER (as BEAL_NS_DC_TWO_LAYER_FEEDS) at the slot value,      *)
(* exactly tapped by BEAL_PC_WORLD_HAS_TAP_MOD_ADD and _MUL_LEFT; then       *)
(* BEAL_NS_REALIZES_ROW_OF_LINEAR_COMBINATION (as BEAL_NS_DC_COMB3) at a     *)
(* three-element index set (the fed value with the coefficient a of          *)
(* beal_ns_loose, the two conjugates with the integral row b of              *)
(* beal_ns_loose; the profiles are windows by BEAL_BAND_WINDOW_LID,          *)
(* _WINDOW_UP); beal_ns_loose is written in complex arithmetic:              *)
(* BEAL_SPECTRAL_FIELD_CLAUSES.                                              *)
(* Lemmas: BEAL_NS_DC_LID_BOOST, _LID_UP (the two profile inequalities of    *)
(* BEAL_NS_TWO_LAYER), BEAL_NS_DC_TWO_LAYER_FEEDS (BEAL_NS_TWO_LAYER in the  *)
(* form applied to a fed value), BEAL_NS_DC_COMB3                            *)
(* (BEAL_NS_REALIZES_ROW_OF_LINEAR_COMBINATION for three terms),             *)
(* BEAL_NS_DC_LOOSE_ARITH. The proofs also use the lemmas BEAL_NS_RR_... of  *)
(* Beal/beal_neutral_substitution_row_realization.ml.                        *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_neutral_substitution_row_realization.ml";;
needs "Beal/beal_neutral_substitution_cooling.ml";;
needs "Beal/beal_jet_bounds_jet_laws.ml";;
needs "Beal/beal_jet_bounds_local_jets.ml";;   (* the jet laws *)
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the two profile inequalities of BEAL_NS_TWO_LAYER.                *)
(* ------------------------------------------------------------------------- *)

let BEAL_NS_DC_LID_BOOST = prove
 (`!D a c r. &0 <= a /\ &0 <= c /\ &0 < r
             ==> r * (beal_band_lid D (&0) a c r - a) <= c`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `r IN beal_band_set D` THEN
  ASM_SIMP_TAC[BEAL_BAND_LID_OF_MEM; BEAL_BAND_LID_OF_NOT_MEM] THENL
   [ASM_SIMP_TAC[REAL_ARITH
     `&0 <= a /\ &0 <= x ==> max (&0) (a + x) = a + x`; REAL_LE_DIV;
       REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    UNDISCH_TAC `&0 < r` THEN CONV_TAC REAL_FIELD;
    ASM_SMT_TAC[REAL_LE_MUL]]);;

let BEAL_NS_DC_LID_UP = prove
 (`!bi D kappa p t dl r.
        &0 < kappa /\ &0 < dl /\ &0 <= t /\
        p IN beal_ns_denominators bi D /\ &0 < r
        ==> beal_band_lid (beal_band_scale D kappa) (&0)
              (beal_ns_cooling bi dl p * t)
              (kappa * (&2 * log(&p))) (&p * r) <=
            beal_band_up (beal_band_scale bi kappa)
              (beal_ns_cooling bi dl p * t)
              (beal_ns_cooling bi dl p * (t + dl)) r`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_NS_DENOMINATORS_PRIME) THEN
  MP_TAC(SPEC_ALL BEAL_NS_COOLING_POS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `a = beal_ns_cooling bi dl p` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < &p` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_GE_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= a * t /\ a * t <= a * (t + dl)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE; REAL_LE_LMUL_EQ] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `&p * r IN beal_band_set (beal_band_scale D kappa)` THEN
  ASM_SIMP_TAC[BEAL_BAND_LID_OF_MEM; BEAL_BAND_LID_OF_NOT_MEM] THENL
   [ALL_TAC;
    REWRITE_TAC[BEAL_BAND_UP] THEN COND_CASES_TAC THEN ASM_REAL_ARITH_TAC] THEN
  SUBGOAL_THEN `(&p * r) / kappa IN beal_band_set D` ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_BAND_MEM_SCALE]; ALL_TAC] THEN
  SUBGOAL_THEN `r IN beal_band_set (beal_band_scale bi kappa)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_BAND_MEM_SCALE] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_NS_DENOMINATORS_BAND) THEN
    ASM_REWRITE_TAC[beal_band_le; SUBSET] THEN
    DISCH_THEN(MP_TAC o SPEC `(&p * r) / kappa`) THEN
    ASM_SIMP_TAC[BEAL_BAND_MEM_SCALE] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MAP_EVERY UNDISCH_TAC [`&0 < &p`; `&0 < kappa`] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_BAND_UP_OF_MEM] THEN
  MP_TAC(SPECL [`bi:beal_band`; `D:beal_band`; `dl:real`; `p:num`;
                `(&p * r) / kappa`] BEAL_NS_COOLING_BUDGET) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(kappa * &2 * log(&p)) / (&p * r) = &2 * log(&p) / ((&p * r) / kappa)`
  SUBST1_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`&0 < &p`; `&0 < kappa`; `&0 < r`] THEN
    CONV_TAC REAL_FIELD;
    ASM_REAL_ARITH_TAC]);;

(* Shift a two-layer feed up the Frobenius ladder; obtain a boost worth two  *)
(* denominators                                                              *)
let BEAL_NS_TWO_LAYER = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W c D bi a t dl ta x.
        galois_extension (subfield_generated k {},k) I /\
        beal_sm_scaled_model k v kappa Z /\
        &0 < kappa /\
        tr_arith_fin_place_abv k v
          (ring_of_int k (number_field_discriminant k)) = &1 /\
        tr_arith_fin_place_res_prime k v IN beal_ns_denominators bi D /\
        &0 < dl /\ &0 <= t /\
        a = beal_ns_cooling bi dl (tr_arith_fin_place_res_prime k v) /\
        beal_sm_feeds k Z W c (ta,beal_band_scale bi kappa) (a * (t + dl)) x /\
        beal_pc_world_has_tap_mod (beal_sm_series Z) k W c (a * t) 0 x
        ==> beal_sm_realizes_profile k Z W c
              (beal_band_lid (beal_band_scale D kappa) (&0) (a * t)
                 (kappa * (&2 * log(&(tr_arith_fin_place_res_prime k v)))))
              (\z w. beal_frob k v (inverse ta (x z w)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhand o concl)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_RES_PRIME) THEN
  ABBREV_TAC `p = tr_arith_fin_place_res_prime (k:K ring) v` THEN
  MP_TAC(SPEC_ALL BEAL_JETS_JETS) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP BEAL_JB_JET_API_FEEDS_FROB) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`beal_band_lid (beal_band_scale D kappa) (&0)
       (beal_ns_cooling bi dl p * t) (kappa * (&2 * log(&p)))`;
    `(ta:K->K),beal_band_scale bi kappa`;
    `beal_ns_cooling bi dl p * t`; `beal_ns_cooling bi dl p * (t + dl)`;
    `W:beal_sm_world`; `c:beal_cut`;
    `x:beal_sm_iota->beal_sm_samples->K`]) THEN
  ASM_SIMP_TAC[BEAL_PACKET_SLOT_CLAUSES] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[BEAL_BAND_WINDOW_LID] THEN
  ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_LMUL_EQ;
    BEAL_NS_DC_LID_BOOST; BEAL_NS_DC_LID_UP; LOG_POS; PRIME_GE_2;
      BEAL_NS_COOLING_POS]);;

(* ------------------------------------------------------------------------- *)
(* Lemmas: BEAL_NS_TWO_LAYER applied to a fed value, the form of             *)
(* BEAL_NS_REALIZES_ROW_OF_LINEAR_COMBINATION with three terms, the          *)
(* arithmetic of the fed term.                                               *)
(* ------------------------------------------------------------------------- *)

let BEAL_NS_DC_TWO_LAYER_FEEDS = prove
 (`!(k:K ring) (Z:beal_sm) W c bi kappa a t dl ta x.
        beal_sm_feeds k Z W c (ta,beal_band_scale bi kappa) (a * (t + dl)) x
        ==> !v D. galois_extension (subfield_generated k {},k) I /\
                  beal_sm_scaled_model k v kappa Z /\
                  &0 < kappa /\
                  tr_arith_fin_place_abv k v
                    (ring_of_int k (number_field_discriminant k)) = &1 /\
                  tr_arith_fin_place_res_prime k v IN
                  beal_ns_denominators bi D /\
                  &0 < dl /\ &0 <= t /\
                  a = beal_ns_cooling bi dl
                        (tr_arith_fin_place_res_prime k v) /\
                  beal_pc_world_has_tap_mod (beal_sm_series Z) k W c
                    (a * t) 0 x
                  ==> beal_sm_realizes_profile k Z W c
                        (beal_band_lid (beal_band_scale D kappa) (&0) (a * t)
                           (kappa *
                            (&2 * log(&(tr_arith_fin_place_res_prime k v)))))
                        (\z w. beal_frob k v (inverse ta (x z w)))`,
  ASM_SIMP_TAC[BEAL_NS_TWO_LAYER]);;

let BEAL_NS_DC_COMB3 = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W c D t chi y x0 x1 x2 a0 a1 a2 f0 f1 f2.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        FST chi IN ring_carrier k /\ SND chi IN ring_carrier k /\
        (!z w. FST y z w IN ring_carrier (ring_of_integers k)) /\
        (!z w. SND y z w IN ring_carrier (ring_of_integers k)) /\
        a0 IN ring_carrier k /\ a1 IN ring_carrier k /\
        a2 IN ring_carrier k /\
        beal_prof_window (&0) f0 /\ beal_prof_window (&0) f1 /\
        beal_prof_window (&0) f2 /\
        beal_sm_realizes_profile k Z W c f0 x0 /\
        beal_sm_realizes_profile k Z W c f1 x1 /\
        beal_sm_realizes_profile k Z W c f2 x2 /\
        (!z w. ring_add k (ring_mul k (FST chi) (FST y z w))
                          (ring_mul k (SND chi) (SND y z w)) =
               ring_add k (ring_mul k a0 (x0 z w))
                 (ring_add k (ring_mul k a1 (x1 z w))
                             (ring_mul k a2 (x2 z w)))) /\
        (~(a0 = ring_0 k)
         ==> !r. r IN beal_band_set D
                 ==> t * r + kappa * log(tr_arith_fin_place_abv k v a0) <=
                     f0 r * r) /\
        (~(a1 = ring_0 k)
         ==> !r. r IN beal_band_set D
                 ==> t * r + kappa * log(tr_arith_fin_place_abv k v a1) <=
                     f1 r * r) /\
        (~(a2 = ring_0 k)
         ==> !r. r IN beal_band_set D
                 ==> t * r + kappa * log(tr_arith_fin_place_abv k v a2) <=
                     f2 r * r)
        ==> beal_ns_realizes_row k v kappa Z W c D t chi y`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(INST_TYPE [`:num`,`:J`]
    BEAL_NS_REALIZES_ROW_OF_LINEAR_COMBINATION) THEN
  MAP_EVERY EXISTS_TAC
   [`{0,1,2}`;
    `\i:num. if i = 0 then x0 else if i = 1 then x1 else
             (x2:beal_sm_iota->beal_sm_samples->K)`;
    `\i:num. if i = 0 then a0 else if i = 1 then a1 else (a2:K)`;
    `\i:num. if i = 0 then f0 else if i = 1 then f1 else (f2:real->real)`] THEN
  ASM_SMT_TAC[FINITE_INSERT; FINITE_EMPTY; BEAL_SM_REALIZES_PROFILE_WORLD;
    BEAL_NS_RR_RING_SUM_3; RING_MUL; BEAL_NS_RR_INT_IN;
      BEAL_SM_REALIZES_PROFILE_VAL]);;

let BEAL_NS_DC_LOOSE_ARITH = prove
 (`!h r kappa l c.
        &0 < r /\ &0 <= kappa /\ l <= c
        ==> h * r + kappa * l <= max (&0) (h + (kappa * c) / r) * r`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h + (kappa * c) / r`; `max (&0) (h + (kappa * c) / r)`;
                `r:real`] REAL_LE_RMUL) THEN
  MP_TAC(SPECL [`kappa:real`; `l:real`; `c:real`] REAL_LE_LMUL) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_ARITH `x <= max (&0) x`] THEN
  SUBGOAL_THEN `(h + (kappa * c) / r) * r = h * r + kappa * c`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < r` THEN CONV_TAC REAL_FIELD; REAL_ARITH_TAC]);;

let BEAL_NS_REALIZES_ROW_OF_LOOSE = prove
 (`!k emb s v kappa
    (Z:beal_sm_cx)
    W c D a t dl sg y chi.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        galois_extension (subfield_generated k {},k) I /\
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        &0 < kappa /\
        tr_arith_fin_place_abv k v
          (ring_of_int k (number_field_discriminant k)) = &1 /\
        tr_arith_fin_place_res_prime k v IN
        beal_ns_denominators (beal_spectral_input_band s) D /\
        &0 < dl /\ &0 <= t /\
        a = beal_ns_cooling (beal_spectral_input_band s) dl
                            (tr_arith_fin_place_res_prime k v) /\
        sg IN group_carrier (galois_group (subfield_generated k {},k) I) /\
        beal_pc_world_has_tap_mod (beal_sm_series Z) k W c (a * t) 0 (FST y) /\
        beal_pc_world_has_tap_mod (beal_sm_series Z) k W c (a * t) 0 (SND y) /\
        (!ta. ta IN group_carrier (galois_group (subfield_generated k {},k) I)
              ==> beal_sm_feeds k Z W c
                    (ta,beal_band_scale (beal_spectral_input_band s) kappa)
                    (a * (t + dl))
                    (\z w. ring_add k
                             (ring_mul k
                                (FST(beal_spectral_input_l s
                                       (beal_spectral_input_slot s ta)))
                                (FST y z w))
                             (ring_mul k
                                (SND(beal_spectral_input_l s
                                       (beal_spectral_input_slot s ta)))
                                (SND y z w)))) /\
        FST chi IN ring_carrier k /\ SND chi IN ring_carrier k /\
        beal_ns_loose k s (beal_frob k) v chi
        ==> beal_ns_realizes_row k v kappa Z W c (beal_band_scale D kappa)
              (a * t) chi
              ((\z w. sg (FST y z w)),(\z w. sg (SND y z w)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhand o concl)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_FIN_PLACE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_RES_PRIME) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NONNEG) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  ABBREV_TAC `p = tr_arith_fin_place_res_prime (k:complex ring) v` THEN
  ABBREV_TAC `ac = beal_ns_cooling (beal_spectral_input_band s) dl p` THEN
  ABBREV_TAC `fr = beal_frob (k:complex ring) v` THEN
  SUBGOAL_THEN
   `(fr:complex->complex) IN
    group_carrier (galois_group (subfield_generated k {},k) I)`
  ASSUME_TAC THENL [ASM_SMT_TAC[BEAL_FROB]; ALL_TAC] THEN
  ABBREV_TAC
   `(ta:complex->complex) =
    inverse (sg:complex->complex) o (fr:complex->complex)` THEN
  SUBGOAL_THEN
   `(ta:complex->complex) IN
    group_carrier (galois_group (subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_GROUP_COMPOSE; GALOIS_GROUP_INVERSE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!u. (sg:complex->complex) (ta u) = fr u) /\
    (!u. (fr:complex->complex) (inverse ta u) = sg u)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`sg:complex->complex`; `ring_carrier (k:complex ring)`]
      PERMUTES_INVERSES) THEN
    MP_TAC(ISPECL [`ta:complex->complex`; `ring_carrier (k:complex ring)`]
      PERMUTES_INVERSES) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[GALOIS_GROUP_PERMUTES]; STRIP_TAC] THEN
    ANTS_TAC THENL [ASM_SMT_TAC[GALOIS_GROUP_PERMUTES]; STRIP_TAC] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [EXPAND_TAC "ta" THEN ASM_REWRITE_TAC[o_THM];
      DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `lt = beal_spectral_input_l s (beal_spectral_input_slot s
            (ta:complex->complex))` THEN
  ABBREV_TAC
   `lf = beal_spectral_input_l s (beal_spectral_input_slot s
            (fr:complex->complex))` THEN
  SUBGOAL_THEN
   `FST(lt:complex#complex) IN ring_carrier (ring_of_integers k) /\
    SND lt IN ring_carrier (ring_of_integers k) /\
    (sg:complex->complex) (FST lt) = FST(lf:complex#complex) /\
    sg (SND lt) = SND lf`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_SPECTRAL_INPUT_SLOT_EQ; BEAL_SPECTRAL_INPUT_L_INT;
     BEAL_SPECTRAL_INPUT_SLOT_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!z w. FST (y:(beal_sm_iota->beal_sm_samples->complex)#
                  (beal_sm_iota->beal_sm_samples->complex))
               z w IN ring_carrier (ring_of_integers k)) /\
    (!z w. SND y z w IN ring_carrier (ring_of_integers k))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_WORLD_HAS_TAP_MOD_VAL]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ta:complex->complex`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`v:complex->bool`; `D:beal_band`] o
             MATCH_MP BEAL_NS_DC_TWO_LAYER_FEEDS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_PC_WORLD_HAS_TAP_MOD_ADD;
      BEAL_PC_WORLD_HAS_TAP_MOD_MUL_LEFT; ETA_AX];
    DISCH_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [beal_ns_loose]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a1:complex` (X_CHOOSE_THEN `b:complex#complex`
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhand o concl)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FST; SND]) THEN
  EVERY_ASSUM(fun th ->
    try ASSUME_TAC(BETA_RULE(SPEC `beal_band_scale D kappa`
      (MATCH_MP BEAL_NS_RR_UP_CONJ
       (CONJ (ASSUME `beal_sm_scaled_model (k:complex ring) v kappa
          (Z:beal_sm_cx)`)
         (CONJ (ASSUME `beal_sm_window_laws (k:complex ring) v kappa
            (Z:beal_sm_cx)`)
           (CONJ (ASSUME `(sg:complex->complex) IN group_carrier
                    (galois_group (subfield_generated k {},k) I)`) th))))))
    with Failure _ -> ALL_TAC) THEN
  MP_TAC(ISPECL [`k:complex ring`; `sg:complex->complex`] BEAL_NS_RR_GAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:complex ring`; `v:complex->bool`] BEAL_NS_RR_ABV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  W(fun (asl,w) -> let x1,x2 = dest_pair(rand w) in
    MATCH_MP_TAC BEAL_NS_DC_COMB3 THEN MAP_EVERY EXISTS_TAC
   [`\(z:beal_sm_iota) (w:beal_sm_samples).
        (sg:complex->complex)
        (ring_add k (ring_mul k (FST(lt:complex#complex)) (FST y z w))
                    (ring_mul k (SND lt) (SND y z w)))`;
    x1; x2;
    `a1:complex`; `FST(b:complex#complex)`; `SND(b:complex#complex)`;
    `beal_band_lid (beal_band_scale D kappa) (&0) (ac * t)
       (kappa * (&2 * log(&p)))`;
    `beal_band_up (beal_band_scale D kappa) (&0) (ac * t)`;
    `beal_band_up (beal_band_scale D kappa) (&0) (ac * t)`]) THEN
  ASM_REWRITE_TAC[BEAL_BAND_WINDOW_LID; BEAL_BAND_WINDOW_UP] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    ASM_SIMP_TAC[];
    REPEAT GEN_TAC THEN ASM_SIMP_TAC[BEAL_NS_RR_INT;
      MATCH_MP BEAL_SPECTRAL_FIELD_CLAUSES (ASSUME `beal_spectral_field k`)]
      THEN
    CONV_TAC COMPLEX_RING;
    ASM_SMT_TAC[BEAL_BAND_LID_OF_MEM; BEAL_NS_DC_LOOSE_ARITH;
      BEAL_BAND_MEM_POS; BEAL_NS_RR_LOG_LE];
    ASM_SMT_TAC[BEAL_BAND_UP_OF_MEM; BEAL_NS_RR_UP_ARITH; BEAL_BAND_MEM_POS;
      BEAL_NS_RR_LOG_NONPOS];
    ASM_SMT_TAC[BEAL_BAND_UP_OF_MEM; BEAL_NS_RR_UP_ARITH; BEAL_BAND_MEM_POS;
      BEAL_NS_RR_LOG_NONPOS]]);;

type_invention_error := false;;
