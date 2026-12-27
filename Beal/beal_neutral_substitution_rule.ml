(* ========================================================================= *)
(* The two propositions of the neutral substitution: beal_ns_supply (the jet *)
(* readings that a scaled test supplies at a place: every scaled model that  *)
(* sees the test feeds the slot signals) and beal_ns_rule (the               *)
(* product-formula inequality in which the exact taps of a family of signals *)
(* are replaced locally by the taps of the flag, and at cold by discounted   *)
(* exact taps).                                                              *)
(*                                                                           *)
(*   beal_ns_supply (:B) (:I) k s A J Y tt kappa dl v                        *)
(*   beal_ns_rule (:B) (:I) k P s                                            *)
(*                                                                           *)
(* Encoding (that of Beal/beal_neutral_substitution_syntax.ml and of         *)
(* Beal/beal_window_price_system.ml).                                        *)
(* - With an input s:beal_input the field is inside the complex numbers:     *)
(*   k:complex ring. The type abbreviations beal_ns_signals, beal_wp_test,   *)
(*   beal_wp_system, beal_sm contain the type variable K and cannot annotate *)
(*   a variable at the type complex: the types of Y, tt, P are inferred or   *)
(*   written out; a scaled model is annotated                                *)
(*   (Z:(complex->B)#(I)net#(I->beal_lm)#(I->real)#(I->real)).               *)
(* - The phantom types (as beal_wp_test_price_at and beal_wp_system).        *)
(*   beal_ns_supply quantifies over the scaled models at the place v and the *)
(*   temperature kappa of one pair of types, the arena type B and the outer  *)
(*   index type I, which the constants take as the phantom arguments (:B)    *)
(*   (:I), first (the definitions have two set variables ub:B->bool,         *)
(*   ui:I->bool, which they do not use). beal_ns_rule contains               *)
(*   beal_ns_supply and has the same phantoms: in BEAL_NS_RULE               *)
(*   (Beal/beal_neutral_substitution.ml) they are those of the system P,     *)
(*   whose warm prices are simulated by the scaled models of these types;    *)
(*   BEAL_SB_SUPPLY (Beal/beal_spectral_bound_warm_comparisons.ml) proves    *)
(*   beal_ns_supply for every scaled model, hence at every pair of types.    *)
(* - beal_ns_supply. The band of the input scaled by kappa is                *)
(*   beal_band_scale (beal_spectral_input_band s) kappa; &0 < kappa is not   *)
(*   in the definition (the statements that use beal_ns_supply have it). The *)
(*   scaled model is Z with beal_sm_scaled_model k v kappa Z inside the      *)
(*   definition (under the quantifier). That the world W sees x in the       *)
(*   reading of the test is beal_pc_world_sees W                             *)
(*   (beal_wp_test_read k v kappa Z A ..) x: the reading of a test is        *)
(*   normalized (a finite sup: it contains beal_pc_read_bot), so it gives    *)
(*   that W is a world of the series of Z and that x has its values in the   *)
(*   carrier of A; neither is written. A signal is j IN J; an automorphism   *)
(*   is ta IN group_carrier (galois_group (subfield_generated k {},k) I).    *)
(*   The slot is the pair (ta,beal_band_scale ..)                            *)
(*   (Beal/beal_jet_bounds_jet_laws.ml). The fed value, the slot row of the  *)
(*   input applied to the signal, is written with the ring operations of k,  *)
(*   as all values in the integers of K under beal_sm_feeds,                 *)
(*   beal_pc_world_has_tap_mod and beal_sm_realizes_profile:                 *)
(*     \z w. ring_add k (ring_mul k (FST l) (FST(y j (x z w))))              *)
(*                      (ring_mul k (SND l) (SND(y j (x z w))))              *)
(*   with l = beal_spectral_input_l s (beal_spectral_input_slot s ta), the   *)
(*   row of the matrix of the input at the slot of ta (a pair; the form of   *)
(*   beal_ns_loose in Beal/beal_neutral_substitution_local_boxes.ml), and    *)
(*   y = beal_ns_signals_y Y.                                                *)
(* - beal_ns_rule. The quantifier is over the environments A with a finite   *)
(*   nonempty carrier and the finite sets J:idx->bool; the signals and the   *)
(*   test are Y, tt with beal_ns_signals k A J Y and beal_wp_test k A tt;    *)
(*   S and H are finite subsets of tr_arith_fin_place k; that beal_ns_supply *)
(*   holds at almost all v is the finiteness of the set of the finite places *)
(*   v where it fails; the weight of v is tr_arith_place_weight k (INR v);   *)
(*   the cold price of a test t is beal_wp_system_c P A t and the warm price *)
(*   at v and kappa is beal_wp_system_w P v kappa A t. All hypotheses are    *)
(*   collected in one antecedent. Neither predicate contains the validity of *)
(*   the input s or of the system P (they are hypotheses of BEAL_NS_RULE).   *)
(* Theorem: BEAL_NS_SUPPLY_FEEDS (beal_ns_supply applied: the form in which  *)
(* BEAL_NS_COOLED of Beal/beal_neutral_substitution_transmission.ml uses     *)
(* it). Both definitions unfold by rewriting.                                *)
(* Inputs: Beal/beal_neutral_substitution_syntax.ml (beal_ns_signals,        *)
(* beal_ns_signals_taps, beal_ns_signals_flag_taps, beal_ns_signals_large),  *)
(* Beal/beal_window_price_system.ml (systems; through it                     *)
(* Beal/beal_window_price_read.ml: the reading of a test in a scaled model), *)
(* Beal/beal_jet_bounds_jet_laws.ml (beal_sm_feeds, slots).                  *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_neutral_substitution_syntax.ml";;
needs "Beal/beal_window_price_system.ml";;
needs "Beal/beal_jet_bounds_jet_laws.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The supply: at the place v every scaled model of temperature kappa that   *)
(* sees the test (tt + the taps of Y at 0) scaled by a factor a in (0,1]     *)
(* feeds, for every signal j and every automorphism ta, the slot (ta, the    *)
(* band of the input scaled by kappa) through the height                     *)
(* a * (beal_ns_signals_t Y j + dl) with the slot row of the input applied   *)
(* to the signal. ub, ui are the phantoms (:B), (:I) of the scaled models.   *)
(* ------------------------------------------------------------------------- *)

let beal_ns_supply = new_definition
 `beal_ns_supply (ub:B->bool) (ui:I->bool) (k:complex ring) (s:beal_input)
                 (A:beal_env) (J:idx->bool)
                 (Y:beal_cut#(idx->idx->complex#complex)#(idx->real))
                 (tt:(complex)beal_wp_cmd#real->num)
                 (kappa:real) (dl:real) (v:complex->bool) <=>
    !a. &0 < a /\ a <= &1
        ==> !(Z:beal_sm_cx) W x.
               beal_sm_scaled_model k v kappa Z /\
               beal_pc_world_sees W
                 (beal_wp_test_read k v kappa Z A
                    (beal_wp_test_scale a
                       (beal_wp_test_add tt
                          (beal_ns_signals_taps k A J Y (&0))))) x
               ==> !j ta.
                      j IN J /\
                      ta IN group_carrier
                              (galois_group (subfield_generated k {},k) I)
                      ==> beal_sm_feeds k Z W (beal_ns_signals_cut Y)
                            (ta,beal_band_scale (beal_spectral_input_band s)
                                                kappa)
                            (a * (beal_ns_signals_t Y j + dl))
                            (\z w. ring_add k
                                     (ring_mul k
                                        (FST(beal_spectral_input_l s
                                               (beal_spectral_input_slot s ta)))
                                        (FST(beal_ns_signals_y Y j (x z w))))
                                     (ring_mul k
                                        (SND(beal_spectral_input_l s
                                               (beal_spectral_input_slot s ta)))
                                        (SND(beal_ns_signals_y Y j
                                               (x z w)))))`;;

(* beal_ns_supply applied to a factor, a scaled model, a world, a value, a   *)
(* signal and an automorphism (the unfolding)                                *)
let BEAL_NS_SUPPLY_FEEDS = prove
 (`!k s A J Y tt kappa dl v a
    (Z:beal_sm_cx) W x j ta.
        beal_ns_supply (:B) (:I) k s A J Y tt kappa dl v /\
        &0 < a /\ a <= &1 /\
        beal_sm_scaled_model k v kappa Z /\
        beal_pc_world_sees W
          (beal_wp_test_read k v kappa Z A
             (beal_wp_test_scale a
                (beal_wp_test_add tt (beal_ns_signals_taps k A J Y (&0))))) x /\
        j IN J /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I)
        ==> beal_sm_feeds k Z W (beal_ns_signals_cut Y)
              (ta,beal_band_scale (beal_spectral_input_band s) kappa)
              (a * (beal_ns_signals_t Y j + dl))
              (\z w. ring_add k
                       (ring_mul k
                          (FST(beal_spectral_input_l s
                                 (beal_spectral_input_slot s ta)))
                          (FST(beal_ns_signals_y Y j (x z w))))
                       (ring_mul k
                          (SND(beal_spectral_input_l s
                                 (beal_spectral_input_slot s ta)))
                          (SND(beal_ns_signals_y Y j (x z w)))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_ns_supply] THEN ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The rule: the product-formula inequality in which the exact taps on Y can *)
(* be replaced locally by the taps of the flag, and at cold by discounted    *)
(* exact taps. Such a substitution is available given matching jet readings. *)
(* ub, ui are the phantoms (:B), (:I) of the scaled models of                *)
(* beal_ns_supply.                                                           *)
(* ------------------------------------------------------------------------- *)

let beal_ns_rule = new_definition
 `beal_ns_rule (ub:B->bool) (ui:I->bool) (k:complex ring)
               (P:(beal_env->((complex)beal_wp_cmd#real->num)->real)#
                  ((complex->bool)->real->
                   beal_env->((complex)beal_wp_cmd#real->num)->real)#
                  (complex->bool))
               (s:beal_input) <=>
    !A J Y tt kappa dl S H.
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\
        beal_ns_signals k A J Y /\
        beal_wp_test k A tt /\
        beal_ns_signals_large k s J Y /\
        beal_wp_test_pure k tt /\
        &0 < kappa /\ &0 < dl /\
        FINITE {v | v IN tr_arith_fin_place k /\
                    ~beal_ns_supply ub ui k s A J Y tt kappa dl v} /\
        FINITE S /\ S SUBSET tr_arith_fin_place k /\
        FINITE H /\ H SUBSET tr_arith_fin_place k /\
        (!v. v IN tr_arith_fin_place k /\
             ~(beal_spectral_flag_w (beal_spectral_input_flag s v) = &0)
             ==> v IN S) /\
        DISJOINT S H
        ==> sum S (\v. tr_arith_place_weight k (INR v) *
                       (beal_wp_system_c P A
                          (beal_wp_test_add tt
                             (beal_ns_signals_taps k A J Y (&0))) -
                        beal_wp_system_w P v kappa A
                          (beal_wp_test_add tt
                             (beal_ns_signals_flag_taps k A J Y
                                (beal_spectral_input_flag s v))))) +
            sum H (\v. tr_arith_place_weight k (INR v) *
                       (beal_wp_system_c P A
                          (beal_wp_test_add tt
                             (beal_ns_signals_taps k A J Y (&0))) -
                        beal_wp_system_w P v kappa A
                          (beal_wp_test_add tt
                             (beal_ns_signals_taps k A J Y (&0))))) <=
            beal_wp_system_c P A
              (beal_wp_test_add tt
                 (beal_ns_signals_taps k A J Y
                    (beal_band_width (beal_spectral_input_band s)))) -
            beal_wp_system_c P A
              (beal_wp_test_add tt (beal_ns_signals_taps k A J Y (&0))) +
            kappa * beal_wp_test_fee k A tt`;;

type_invention_error := false;;
