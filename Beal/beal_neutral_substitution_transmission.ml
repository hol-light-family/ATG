(* ========================================================================= *)
(* What a world sees of the tests of the neutral substitution (the exact     *)
(* taps, their scalings, the taps of a flag, the test star of the readings   *)
(* on the auxiliary rows), and the local comparisons of prices that follow:  *)
(* the discounted star against the lowered taps at cold, the star against    *)
(* the flagged taps at a place of S, against the neutral taps at a place     *)
(* without denominators, and the cooled comparison at a denominator place.   *)
(*                                                                           *)
(*   beal_ns_signal Y x j          the signal j of the family at the value   *)
(*                                 x, as the PAIR of its two coordinates     *)
(*                                 (world values in the integers)            *)
(*   BEAL_NS_SIGNAL_CLAUSES        the two components, applied               *)
(*   BEAL_NS_SIGNAL_INTEGER        its values are integers of K              *)
(*   BEAL_NS_SEES_TAPS_TOPS        what a world sees of the exact taps of    *)
(*                                 the two coordinates of every signal with  *)
(*                                 arbitrary tops h j (the common form of    *)
(*                                 the next two)                             *)
(*   BEAL_NS_SEES_TAPS             of the exact taps lowered by d            *)
(*   BEAL_NS_SEES_TAPS_SCALE       of the exact taps scaled by r             *)
(*   BEAL_NS_SEES_FLAG             of the flagged taps: the two rows of the  *)
(*                                 flag applied to the signal                *)
(*   BEAL_NS_SEES_AUX_WIN          of one window of star: it is seen exactly *)
(*                                 when the row is realized on the conjugate *)
(*                                 of the signal                             *)
(*   BEAL_NS_SEES_AUX              of the windows of star with arbitrary     *)
(*                                 tops t j; the scaled model has the        *)
(*                                 temperature kappa0, the bands are scaled  *)
(*                                 by kappa                                  *)
(*   BEAL_NS_SEES_STAR             of the star                               *)
(*   BEAL_NS_EXTRACT               at temperature zero the star gives the    *)
(*                                 windows of the conjugates of the signals  *)
(*   BEAL_NS_DISCOUNT              the discounted star against the lowered   *)
(*                                 taps at cold                              *)
(*   BEAL_NS_FLAGGED               the star against the flagged taps at a    *)
(*                                 place of S                                *)
(*   BEAL_NS_PLAIN                 the star against the neutral taps at a    *)
(*                                 place without denominators                *)
(*   BEAL_NS_COOLED                the cooled comparison at a denominator    *)
(*                                 place                                     *)
(* Lemmas of the four comparisons: BEAL_NS_TR_SEES_NORMAL (a seen reading    *)
(* of a test gives the world, the typing of x and beal_pc_world_assigns),    *)
(* _TR_COMPARE (the common step: BEAL_WP_TEST_PRICE_AT_COST_LE,              *)
(* BEAL_WP_TEST_READ_ADD and BEAL_NS_SEES_AUX reduce the comparison of two   *)
(* prices to the realization of the rows), _TR_AUX_ROWS (typing and local    *)
(* conditions of the rows of an auxiliary family), _TR_SCALE_STAR (the star  *)
(* test scaled); the term beal_ns_tr_p (the system P at the type complex).   *)
(*                                                                           *)
(* The laws. BEAL_NS_DISCOUNT, _FLAGGED, _PLAIN, _COOLED use the profile     *)
(* laws of Beal/beal_profile_existence.ml, and BEAL_NS_COOLED also the jet   *)
(* laws of Beal/beal_jet_bounds_local_jets.ml (in the way that               *)
(* Beal/beal_profile_rules.ml and Beal/beal_jet_bounds_jet_laws.ml           *)
(* describe): the statements have the typing only (the system,               *)
(* galois_extension (subfield_generated k {},k) I), never                    *)
(* beal_sm_window_laws or beal_jb_jet_api as a hypothesis. In the proofs     *)
(* the window laws of the scaled models that simulate the prices are         *)
(* MATCH_MP BEAL_PROFILES_LAWS (their typing), in the common step            *)
(* BEAL_NS_TR_COMPARE; BEAL_NS_COOLED uses the jet laws through              *)
(* BEAL_NS_REALIZES_ROW_OF_LOOSE. BEAL_NS_EXTRACT is about one scaled model  *)
(* and has the window laws as the hypothesis beal_sm_window_laws.            *)
(*                                                                           *)
(* Encoding (that of Beal/beal_neutral_substitution_rule.ml and              *)
(* Beal/beal_neutral_substitution_row_realization.ml).                       *)
(* - beal_ns_signal and BEAL_NS_SEES_TAPS_TOPS, _SEES_TAPS,                  *)
(*   _SEES_TAPS_SCALE, _SEES_FLAG are for a field of any type (k:K ring);    *)
(*   the statements with an auxiliary family a (from BEAL_NS_SEES_AUX_WIN    *)
(*   on) are at the type complex (k:complex ring, beal_spectral_field k,     *)
(*   s:beal_input with beal_spectral_input k emb s, a:beal_ns_aux with       *)
(*   beal_ns_aux k s (beal_frob k) S d p m a, S a finite set of finite       *)
(*   places; a scaled model there is annotated                               *)
(*   (Z:(complex->B)#(I)net#(I->beal_lm)#(I->real)#(I->real)), and the types *)
(*   of Y, tt, P are inferred).                                              *)
(* - A world value x in the carrier of A is                                  *)
(*   x:beal_sm_iota->(B,beal_sm_iota)beal_pc_samples->idx with               *)
(*   beal_pc_val (\z. beal_cone_env_carrier A) x; beal_ns_signal Y x j is    *)
(*   the pair                                                                *)
(*     ((\z w. FST(beal_ns_signals_y Y j (x z w))),                          *)
(*      (\z w. SND(beal_ns_signals_y Y j (x z w))))                          *)
(*   of integral world values (BEAL_NS_SIGNAL_INTEGER), in the form that     *)
(*   beal_ns_realizes_row and the statements of                              *)
(*   Beal/beal_neutral_substitution_row_realization.ml take; its conjugate   *)
(*   by sg is written out as there.                                          *)
(* - The equivalences BEAL_NS_SEES_...: the left sides are normalized        *)
(*   (readings of tests), the right sides are void for J = {} or m = 0. So   *)
(*   the statements have, next to beal_pc_world_assigns, the world and the   *)
(*   typing of x as hypotheses.                                              *)
(* - A statement about all signals is for j IN J, with the conjunction of    *)
(*   the statements for the two coordinates; the right sides of              *)
(*   BEAL_NS_SEES_AUX and BEAL_NS_SEES_STAR are for i < m, j IN J, sg in     *)
(*   the Galois group, with the conjunction for the two rows                 *)
(*   FST(beal_ns_aux_chi a i), SND(beal_ns_aux_chi a i) of the basis (the    *)
(*   windows of star are indexed by n < 2 with the row                       *)
(*   (if n = 0 then FST .. else SND ..), see                                 *)
(*   Beal/beal_neutral_substitution_star.ml).                                *)
(* - The values of BEAL_NS_SEES_FLAG are written with the ring operations    *)
(*   of k and ring_of_int k, the form of BEAL_NS_REALIZES_ROW_OF_FLAG (the   *)
(*   signals of beal_ns_signals_flag_arg are written in ring_of_integers k:  *)
(*   the same terms after REWRITE_TAC[RING_OF_INTEGERS]).                    *)
(* - BEAL_NS_SEES_AUX: the scaled model has its own temperature kappa0, the  *)
(*   bands of the windows are scaled by kappa; the tops are an arbitrary     *)
(*   function t:idx->real of the signal index; the test is the fourfold sum  *)
(*   of beal_ns_signals_star with (t j) in place of the depth of the         *)
(*   signal.                                                                 *)
(* - A system is P with beal_wp_system (:B) (:I) k P; beal_ns_supply in      *)
(*   BEAL_NS_COOLED is at the phantom types of P.                            *)
(* - Typing hypotheses: the world and the typing of x in the equivalences    *)
(*   (above); v IN tr_arith_fin_place k; i < m.                              *)
(* - BEAL_NS_EXTRACT: the conclusion is the conjunction for the two          *)
(*   coordinates of the signal.                                              *)
(* - BEAL_NS_COOLED: r in [0,1] is &0 <= r /\ r <= &1.                       *)
(* Inputs: Beal/beal_neutral_substitution_rule.ml (beal_ns_supply,           *)
(* BEAL_NS_SUPPLY_FEEDS),                                                    *)
(* Beal/beal_neutral_substitution_denominator_cost.ml                        *)
(* (BEAL_NS_REALIZES_ROW_OF_LOOSE; through it                                *)
(* Beal/beal_neutral_substitution_row_realization.ml,                        *)
(* Beal/beal_neutral_substitution_cooling.ml,                                *)
(* Beal/beal_neutral_substitution_star.ml,                                   *)
(* Beal/beal_neutral_substitution_auxiliary.ml),                             *)
(* Beal/beal_window_price_local_laws.ml (through it                          *)
(* BEAL_WP_SYSTEM_RECESSION_SCALE, BEAL_WP_SYSTEM_C_SCALE_NONNEG, the        *)
(* transfer of prices BEAL_WP_SYSTEM_C_TRANSFER, _W_TRANSFER, and            *)
(* BEAL_WP_TAP_SEES_READ, BEAL_WP_WIN_SEES_READ of                           *)
(* Beal/beal_window_price_sees.ml), the profile laws and the jet laws.       *)
(* Used in Beal/beal_neutral_substitution_gap.ml (BEAL_NS_EXTRACT) and       *)
(* Beal/beal_neutral_substitution.ml (BEAL_NS_DISCOUNT, _FLAGGED, _PLAIN,    *)
(* _COOLED in the proof of BEAL_NS_RULE).                                    *)
(* Proof notes. The equivalences BEAL_NS_SEES_... and BEAL_NS_EXTRACT:       *)
(* BEAL_WP_TEST_READ_SUM at each finite index set, beal_pc_read_fsup,        *)
(* BEAL_WP_TEST_READ_TAP, _READ_WIN, BEAL_WP_TAP_SEES_READ,                  *)
(* BEAL_WP_WIN_SEES_READ, the typing statements BEAL_NS_SIGNALS_ARG,         *)
(* _FLAG_ARG, _AUX_WIN and BEAL_NS_REALIZES_PROFILE_OF_BASIS; the forms of   *)
(* beal_ns_signal, beal_ns_realizes_row and of the bases of an auxiliary     *)
(* family fit these by rewriting.                                            *)
(* BEAL_NS_DISCOUNT: BEAL_WP_TEST_DISCOUNT_ADD, BEAL_WP_TEST_PURE_DISCOUNT,  *)
(* BEAL_NS_SIGNALS_STAR_DISCOUNT, the transfer BEAL_WP_SYSTEM_C_TRANSFER,    *)
(* BEAL_NS_TR_COMPARE at the tops \j. t j - d and BEAL_NS_SEES_TAPS,         *)
(* BEAL_NS_REALIZES_ROW_OF_TAPS (kappa = 0 at cold). BEAL_NS_FLAGGED,        *)
(* BEAL_NS_PLAIN: BEAL_WP_SYSTEM_W_TRANSFER, BEAL_NS_TR_COMPARE with         *)
(* BEAL_NS_SEES_FLAG and BEAL_NS_REALIZES_ROW_OF_FLAG (BEAL_NS_TR_AUX_ROWS,  *)
(* BEAL_NS_LOCAL_FLAG), resp. BEAL_NS_SEES_TAPS and                          *)
(* BEAL_NS_REALIZES_ROW_OF_TAPS (BEAL_NS_LOCAL_INTEGRAL). BEAL_NS_COOLED:    *)
(* BEAL_WP_SYSTEM_RECESSION_SCALE, BEAL_WP_SYSTEM_C_SCALE_NONNEG,            *)
(* BEAL_WP_SYSTEM_DOM for the scaled pure test (BEAL_WP_TEST_ALL_SCALE,      *)
(* _ALL_ADD, BEAL_NS_SIGNALS_ONLY_TAPS), then BEAL_NS_TR_SCALE_STAR and      *)
(* BEAL_NS_TR_COMPARE at the tops \j. r * t j, BEAL_NS_SEES_TAPS_SCALE, and  *)
(* by cases BEAL_NS_REALIZES_ROW_OF_LOOSE with BEAL_NS_SUPPLY_FEEDS and      *)
(* BEAL_NS_LOCAL_LOOSE, or BEAL_NS_REALIZES_ROW_OF_TAPS with                 *)
(* BEAL_NS_LOCAL_INTEGRAL.                                                   *)
(* Arithmetic priority: real. Natural-number binders (i, m) are annotated.   *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_neutral_substitution_rule.ml";;
needs "Beal/beal_neutral_substitution_denominator_cost.ml";;
needs "Beal/beal_window_price_local_laws.ml";;
needs "Beal/beal_profile_existence.ml";;   (* the profile laws *)
needs "Beal/beal_jet_bounds_local_jets.ml";;   (* the jet laws *)
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The signal j of the family at the value x, as the pair of its two         *)
(* coordinates (world values in the integers).                               *)
(* ------------------------------------------------------------------------- *)

let beal_ns_signal = new_definition
 `beal_ns_signal (Y:beal_ns_signals)
                 (x:beal_sm_value)
                 (j:idx) =
    ((\z w. FST(beal_ns_signals_y Y j (x z w))),
     (\z w. SND(beal_ns_signals_y Y j (x z w))))`;;

(* The two components, applied *)
let BEAL_NS_SIGNAL_CLAUSES = prove
 (`!(Y:beal_ns_signals)
    (x:beal_sm_value) j z w.
        FST(beal_ns_signal Y x j) z w = FST(beal_ns_signals_y Y j (x z w)) /\
        SND(beal_ns_signal Y x j) z w = SND(beal_ns_signals_y Y j (x z w))`,
  REWRITE_TAC[beal_ns_signal]);;

(* The values of the signal are integers of K *)
let BEAL_NS_SIGNAL_INTEGER = prove
 (`!(k:K ring) A J Y
    (x:beal_sm_value) j.
        beal_ns_signals k A J Y /\ j IN J /\
        beal_pc_val (\z. beal_cone_env_carrier A) x
        ==> (!z w. FST(beal_ns_signal Y x j) z w IN
                   ring_carrier (ring_of_integers k)) /\
            (!z w. SND(beal_ns_signal Y x j) z w IN
                   ring_carrier (ring_of_integers k))`,
  REWRITE_TAC[beal_pc_val; BEAL_NS_SIGNAL_CLAUSES] THEN
  MESON_TAC[BEAL_NS_SIGNALS_Y_INTEGER]);;

(* ------------------------------------------------------------------------- *)
(* What a world sees of the tests (the temperature of the scaled model is    *)
(* kappa0 from BEAL_NS_SEES_AUX_WIN on).                                     *)
(* ------------------------------------------------------------------------- *)

(* The common form of BEAL_NS_SEES_TAPS and BEAL_NS_SEES_TAPS_SCALE: the     *)
(* exact taps of the two coordinates of every signal with arbitrary tops     *)
(* h j                                                                       *)
let BEAL_NS_SEES_TAPS_TOPS = prove
 (`!(k:K ring) v kappa (Z:beal_sm) A J Y W x (h:idx->real).
        beal_sm_scaled_model k v kappa Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ beal_ns_signals k A J Y /\
        beal_pc_world (beal_sm_series Z) W /\
        beal_pc_val (\z. beal_cone_env_carrier A) x /\
        beal_pc_world_assigns (beal_sm_series Z) W (\z. A) x
        ==> (beal_pc_world_sees W
               (beal_wp_test_read k v kappa Z A
                  (beal_wp_test_sum k A J
                     (\j. beal_wp_test_sum k A {i:num | i < 2}
                            (\i. beal_wp_test_tap
                                   (beal_ns_signals_arg A Y j i) (h j))))) x <=>
             !j. j IN J
                 ==> beal_pc_world_has_tap_mod (beal_sm_series Z) k W
                       (beal_ns_signals_cut Y) (h j) 0
                       (FST(beal_ns_signal Y x j)) /\
                     beal_pc_world_has_tap_mod (beal_sm_series Z) k W
                       (beal_ns_signals_cut Y) (h j) 0
                       (SND(beal_ns_signal Y x j)))`,
  REPEAT STRIP_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[beal_pc_val]) THEN
  ASM_SIMP_TAC[BEAL_WP_TEST_READ_SUM; BEAL_WP_TEST_SUM; BEAL_WP_TEST_TAP;
               BEAL_NS_SIGNALS_ARG; FINITE_NUMSEG_LT; beal_pc_world_sees;
               beal_pc_read_fsup; beal_pc_read_bot; IN_ELIM_THM;
               BEAL_WP_TEST_READ_TAP;
               REWRITE_RULE[beal_pc_world_sees] BEAL_WP_TAP_SEES_READ;
               BEAL_NS_SIGNALS_ARG_CLAUSES; RESTRICTION; beal_pc_val] THEN
  REWRITE_TAC[ARITH_RULE `i < 2 <=> i = 0 \/ i = 1`;
              TAUT `(a \/ b ==> c) <=> (a ==> c) /\ (b ==> c)`;
              FORALL_AND_THM; FORALL_UNWIND_THM2; ARITH_EQ; beal_ns_signal] THEN
  MESON_TAC[]);;

let BEAL_NS_SEES_TAPS = prove
 (`!(k:K ring) v kappa (Z:beal_sm) A J Y W x d.
        beal_sm_scaled_model k v kappa Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ beal_ns_signals k A J Y /\
        beal_pc_world (beal_sm_series Z) W /\
        beal_pc_val (\z. beal_cone_env_carrier A) x /\
        beal_pc_world_assigns (beal_sm_series Z) W (\z. A) x
        ==> (beal_pc_world_sees W
               (beal_wp_test_read k v kappa Z A
                  (beal_ns_signals_taps k A J Y d)) x <=>
             !j. j IN J
                 ==> beal_pc_world_has_tap_mod (beal_sm_series Z) k W
                       (beal_ns_signals_cut Y) (beal_ns_signals_t Y j - d) 0
                       (FST(beal_ns_signal Y x j)) /\
                     beal_pc_world_has_tap_mod (beal_sm_series Z) k W
                       (beal_ns_signals_cut Y) (beal_ns_signals_t Y j - d) 0
                       (SND(beal_ns_signal Y x j)))`,
  ASM_SIMP_TAC[beal_ns_signals_taps; BEAL_NS_SEES_TAPS_TOPS]);;

let BEAL_NS_SEES_TAPS_SCALE = prove
 (`!(k:K ring) v kappa (Z:beal_sm) A J Y W x r.
        beal_sm_scaled_model k v kappa Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ beal_ns_signals k A J Y /\
        beal_pc_world (beal_sm_series Z) W /\
        beal_pc_val (\z. beal_cone_env_carrier A) x /\
        beal_pc_world_assigns (beal_sm_series Z) W (\z. A) x
        ==> (beal_pc_world_sees W
               (beal_wp_test_read k v kappa Z A
                  (beal_wp_test_scale r
                     (beal_ns_signals_taps k A J Y (&0)))) x <=>
             !j. j IN J
                 ==> beal_pc_world_has_tap_mod (beal_sm_series Z) k W
                       (beal_ns_signals_cut Y) (r * beal_ns_signals_t Y j) 0
                       (FST(beal_ns_signal Y x j)) /\
                     beal_pc_world_has_tap_mod (beal_sm_series Z) k W
                       (beal_ns_signals_cut Y) (r * beal_ns_signals_t Y j) 0
                       (SND(beal_ns_signal Y x j)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `\j:idx. r * beal_ns_signals_t (Y:beal_ns_signals) j` o
    MATCH_MP BEAL_NS_SEES_TAPS_TOPS) THEN
  REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[beal_ns_signals_taps; REAL_SUB_RZERO] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[BEAL_WP_TEST_SCALE_SUM; BEAL_WP_TEST_SUM] THEN
  MATCH_MP_TAC BEAL_WP_TEST_SUM_EQ THEN X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[BEAL_WP_TEST_SCALE_SUM; BEAL_WP_TEST_TAP; FINITE_NUMSEG_LT;
    BEAL_NS_SIGNALS_ARG] THEN
  REWRITE_TAC[beal_wp_test_tap; BEAL_WP_TEST_SCALE_RUN]);;

(* The two rows of the flag applied to the signal *)
let BEAL_NS_SEES_FLAG = prove
 (`!(k:K ring) v kappa (Z:beal_sm) A J Y W x fl.
        beal_sm_scaled_model k v kappa Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ beal_ns_signals k A J Y /\
        beal_pc_world (beal_sm_series Z) W /\
        beal_pc_val (\z. beal_cone_env_carrier A) x /\
        beal_pc_world_assigns (beal_sm_series Z) W (\z. A) x
        ==> (beal_pc_world_sees W
               (beal_wp_test_read k v kappa Z A
                  (beal_ns_signals_flag_taps k A J Y fl)) x <=>
             !j. j IN J
                 ==> beal_pc_world_has_tap_mod (beal_sm_series Z) k W
                       (beal_ns_signals_cut Y)
                       (beal_ns_signals_t Y j + beal_spectral_flag_w fl / &2)
                       0
                       (\z w. ring_add k
                                (ring_mul k
                                   (ring_of_int k
                                      (FST(beal_spectral_flag_alpha fl)))
                                   (FST(beal_ns_signal Y x j) z w))
                                (ring_mul k
                                   (ring_of_int k
                                      (SND(beal_spectral_flag_alpha fl)))
                                   (SND(beal_ns_signal Y x j) z w))) /\
                     beal_pc_world_has_tap_mod (beal_sm_series Z) k W
                       (beal_ns_signals_cut Y)
                       (beal_ns_signals_t Y j +
                        --(beal_spectral_flag_w fl / &2))
                       0
                       (\z w. ring_add k
                                (ring_mul k
                                   (ring_of_int k
                                      (FST(beal_spectral_flag_beta fl)))
                                   (FST(beal_ns_signal Y x j) z w))
                                (ring_mul k
                                   (ring_of_int k
                                      (SND(beal_spectral_flag_beta fl)))
                                   (SND(beal_ns_signal Y x j) z w))))`,
  REPEAT STRIP_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[beal_pc_val]) THEN
  ASM_SIMP_TAC[beal_ns_signals_flag_taps; BEAL_WP_TEST_READ_SUM;
               BEAL_WP_TEST_SUM; BEAL_WP_TEST_TAP; BEAL_NS_SIGNALS_FLAG_ARG;
               FINITE_NUMSEG_LT; beal_pc_world_sees; beal_pc_read_fsup;
               beal_pc_read_bot; IN_ELIM_THM; BEAL_WP_TEST_READ_TAP;
               REWRITE_RULE[beal_pc_world_sees] BEAL_WP_TAP_SEES_READ;
               BEAL_NS_SIGNALS_FLAG_ARG_CLAUSES; RESTRICTION; RING_OF_INTEGERS;
               BEAL_NS_SIGNAL_CLAUSES; beal_pc_val] THEN
  REWRITE_TAC[ARITH_RULE `i < 2 <=> i = 0 \/ i = 1`;
              TAUT `(a \/ b ==> c) <=> (a ==> c) /\ (b ==> c)`;
              FORALL_AND_THM; FORALL_UNWIND_THM2; ARITH_EQ] THEN
  MESON_TAC[]);;

(* The reading of one window of star: it is seen exactly when the row        *)
(* (if n = 0 then FST(chi i) else SND(chi i)) is realized on the conjugate   *)
(* of the signal (a step of BEAL_NS_SEES_AUX)                                *)
let BEAL_NS_SEES_AUX_WIN = prove
 (`!k emb s S d p (m:num) a kappa v kappa0
    (Z:beal_sm_cx)
    A J Y W x (t:idx->real).
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        FINITE S /\ S SUBSET tr_arith_fin_place k /\
        beal_sm_scaled_model k v kappa0 Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ beal_ns_signals k A J Y /\
        beal_ns_aux k s (beal_frob k) S d p m a /\
        &0 <= d /\ &0 < kappa /\
        beal_pc_world (beal_sm_series Z) W /\
        beal_pc_val (\z. beal_cone_env_carrier A) x /\
        beal_pc_world_assigns (beal_sm_series Z) W (\z. A) x
        ==> !(i:num) (n:num) j sg.
               i < m /\ j IN J /\
               sg IN group_carrier (galois_group (subfield_generated k {},k) I)
               ==> (beal_wp_test_read k v kappa0 Z A
                      (beal_wp_test_win (beal_ns_signals_aux_win k A Y a d i n j sg)
                         (beal_band_scale (beal_ns_aux_d a i) kappa) (t j)) W x <=>
                    beal_ns_realizes_row k v kappa0 Z W
                       (beal_ns_signals_cut Y)
                       (beal_band_scale (beal_ns_aux_d a i) kappa) (t j)
                       (if n = 0 then FST(beal_ns_aux_chi a i)
                        else SND(beal_ns_aux_chi a i))
                       ((\z w. sg (FST(beal_ns_signal Y x j) z w)),
                        (\z w. sg (SND(beal_ns_signal Y x j) z w))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  ASM_SIMP_TAC[BEAL_WP_TEST_READ_WIN; BEAL_NS_SIGNALS_AUX_WIN;
               REWRITE_RULE[beal_pc_world_sees] BEAL_WP_WIN_SEES_READ] THEN
  REWRITE_TAC[beal_ns_realizes_row; beal_wp_win_slope; beal_ns_signals_aux_win;
              BEAL_NS_SIGNALS_ROW_WIN_CLAUSES] THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; BEAL_NS_SIGNAL_CLAUSES; RESTRICTION;
              RING_OF_INTEGERS] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[beal_pc_val]) THEN ASM_REWRITE_TAC[]);;

(* The windows of star with arbitrary tops t j; the scaled model has the     *)
(* temperature kappa0, the bands are scaled by kappa                         *)
let BEAL_NS_SEES_AUX = prove
 (`!k emb s S d p (m:num) a kappa v kappa0
    (Z:beal_sm_cx)
    A J Y W x (t:idx->real).
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        FINITE S /\ S SUBSET tr_arith_fin_place k /\
        beal_sm_scaled_model k v kappa0 Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ beal_ns_signals k A J Y /\
        beal_ns_aux k s (beal_frob k) S d p m a /\
        &0 <= d /\ &0 < kappa /\
        beal_pc_world (beal_sm_series Z) W /\
        beal_pc_val (\z. beal_cone_env_carrier A) x /\
        beal_pc_world_assigns (beal_sm_series Z) W (\z. A) x
        ==> (beal_pc_world_sees W
               (beal_wp_test_read k v kappa0 Z A
                  (beal_wp_test_sum k A {i:num | i < m}
                     (\i. beal_wp_test_sum k A {n:num | n < 2}
                            (\n. beal_wp_test_sum k A J
                                   (\j. beal_wp_test_sum k A
                                          (group_carrier
                                             (galois_group
                                                (subfield_generated k {},k)
                                                I))
                                          (\sg. beal_wp_test_win
                                                  (beal_ns_signals_aux_win
                                                     k A Y a d i n j sg)
                                                  (beal_band_scale
                                                     (beal_ns_aux_d a i)
                                                     kappa)
                                                  (t j))))))) x <=>
             !(i:num) j sg.
                 i < m /\ j IN J /\
                 sg IN group_carrier
                         (galois_group (subfield_generated k {},k) I)
                 ==> beal_ns_realizes_row k v kappa0 Z W
                       (beal_ns_signals_cut Y)
                       (beal_band_scale (beal_ns_aux_d a i) kappa) (t j)
                       (FST(beal_ns_aux_chi a i))
                       ((\z w. sg (FST(beal_ns_signal Y x j) z w)),
                        (\z w. sg (SND(beal_ns_signal Y x j) z w))) /\
                     beal_ns_realizes_row k v kappa0 Z W
                       (beal_ns_signals_cut Y)
                       (beal_band_scale (beal_ns_aux_d a i) kappa) (t j)
                       (SND(beal_ns_aux_chi a i))
                       ((\z w. sg (FST(beal_ns_signal Y x j) z w)),
                        (\z w. sg (SND(beal_ns_signal Y x j) z w))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `t:idx->real` o
    MATCH_MP BEAL_NS_SEES_AUX_WIN) THEN
  FIRST_X_ASSUM(fun th ->
    if is_conj(concl th) then STRIP_ASSUME_TAC th else NO_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_NS_FINITE_GALOIS) THEN
  ASM_SIMP_TAC[BEAL_WP_TEST_READ_SUM; BEAL_WP_TEST_SUM; FINITE_NUMSEG_LT;
               BEAL_WP_TEST_WIN; BEAL_NS_SIGNALS_AUX_WIN; beal_pc_world_sees;
               beal_pc_read_fsup; beal_pc_read_bot; IN_ELIM_THM] THEN
  REWRITE_TAC[ARITH_RULE `n < 2 <=> n = 0 \/ n = 1`;
              TAUT `(a \/ b ==> c) <=> (a ==> c) /\ (b ==> c)`;
              FORALL_AND_THM; FORALL_UNWIND_THM2; ARITH_EQ] THEN
  SMT_TAC[]);;

let BEAL_NS_SEES_STAR = prove
 (`!k emb s S d p (m:num) a kappa v kappa0
    (Z:beal_sm_cx)
    A J Y W x.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        FINITE S /\ S SUBSET tr_arith_fin_place k /\
        beal_sm_scaled_model k v kappa0 Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ beal_ns_signals k A J Y /\
        beal_ns_aux k s (beal_frob k) S d p m a /\
        &0 <= d /\ &0 < kappa /\
        beal_pc_world (beal_sm_series Z) W /\
        beal_pc_val (\z. beal_cone_env_carrier A) x /\
        beal_pc_world_assigns (beal_sm_series Z) W (\z. A) x
        ==> (beal_pc_world_sees W
               (beal_wp_test_read k v kappa0 Z A
                  (beal_ns_signals_star k A J Y a d m kappa)) x <=>
             !(i:num) j sg.
                 i < m /\ j IN J /\
                 sg IN group_carrier
                         (galois_group (subfield_generated k {},k) I)
                 ==> beal_ns_realizes_row k v kappa0 Z W
                       (beal_ns_signals_cut Y)
                       (beal_band_scale (beal_ns_aux_d a i) kappa)
                       (beal_ns_signals_t Y j)
                       (FST(beal_ns_aux_chi a i))
                       ((\z w. sg (FST(beal_ns_signal Y x j) z w)),
                        (\z w. sg (SND(beal_ns_signal Y x j) z w))) /\
                     beal_ns_realizes_row k v kappa0 Z W
                       (beal_ns_signals_cut Y)
                       (beal_band_scale (beal_ns_aux_d a i) kappa)
                       (beal_ns_signals_t Y j)
                       (SND(beal_ns_aux_chi a i))
                       ((\z w. sg (FST(beal_ns_signal Y x j) z w)),
                        (\z w. sg (SND(beal_ns_signal Y x j) z w))))`,
  ASM_SIMP_TAC[beal_ns_signals_star; BEAL_NS_SEES_AUX]);;

(* ------------------------------------------------------------------------- *)
(* At temperature zero the star gives the windows of the conjugates of the   *)
(* signals.                                                                  *)
(* ------------------------------------------------------------------------- *)

(* For a scaled model at temperature zero with the window laws *)
let BEAL_NS_EXTRACT = prove
 (`!k emb s S d p (m:num) a kappa v
    (Z:beal_sm_cx)
    A J Y W x (i:num) j sg.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        FINITE S /\ S SUBSET tr_arith_fin_place k /\
        beal_sm_scaled_model k v (&0) Z /\
        beal_sm_window_laws k v (&0) Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ beal_ns_signals k A J Y /\
        beal_ns_aux k s (beal_frob k) S d p m a /\
        &0 <= d /\ &0 < kappa /\
        beal_pc_world_sees W
          (beal_wp_test_read k v (&0) Z A
             (beal_ns_signals_star k A J Y a d m kappa)) x /\
        i < m /\ j IN J /\
        sg IN group_carrier (galois_group (subfield_generated k {},k) I)
        ==> beal_sm_realizes_profile k Z W (beal_ns_signals_cut Y)
              (beal_band_up (beal_band_scale (beal_ns_aux_d a i) kappa)
                            (&0) (beal_ns_signals_t Y j))
              (\z w. sg (FST(beal_ns_signal Y x j) z w)) /\
            beal_sm_realizes_profile k Z W (beal_ns_signals_cut Y)
              (beal_band_up (beal_band_scale (beal_ns_aux_d a i) kappa)
                            (&0) (beal_ns_signals_t Y j))
              (\z w. sg (SND(beal_ns_signal Y x j) z w))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_pc_world (beal_sm_series
      (Z:beal_sm_cx)) W /\
    beal_pc_val (\z:I#(B)beal_lm_iota. beal_cone_env_carrier A) x /\
    beal_pc_world_assigns (beal_sm_series Z) W (\z. A) x`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_pc_world_sees; beal_wp_test_read; beal_pc_read_fsup;
     beal_pc_read_bot];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_NS_SEES_STAR; BEAL_NS_REALIZES_PROFILE_OF_BASIS;
    BEAL_NS_AUX_ADMITS; BEAL_NS_AUX_BASIS; BEAL_NS_ADMITS_IN;
    BEAL_SPECTRAL_FIELD_CLAUSES; BEAL_NS_SIGNAL_INTEGER;
    GALOIS_GROUP_RING_OF_INTEGERS; FUN_IN_IMAGE]);;

(* ------------------------------------------------------------------------- *)
(* The comparisons of prices (for a system P and a test tt on A).            *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Lemmas of the four comparisons: what a seen reading of a test gives; the  *)
(* comparison of the prices of tt + (the windows of star with tops t j) and  *)
(* tt + t2 for a price at (v,kappa0), reduced to the realization of the      *)
(* rows (BEAL_WP_TEST_PRICE_AT_COST_LE, BEAL_WP_TEST_READ_ADD,               *)
(* BEAL_NS_SEES_AUX); the rows of an auxiliary family.                       *)
(* ------------------------------------------------------------------------- *)

let BEAL_NS_TR_SEES_NORMAL = prove
 (`!(k:K ring) v kappa (Z:beal_sm) A t W x.
        beal_sm_scaled_model k v kappa Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_test k A t /\
        beal_pc_world_sees W (beal_wp_test_read k v kappa Z A t) x
        ==> beal_pc_world (beal_sm_series Z) W /\
            beal_pc_val (\z. beal_cone_env_carrier A) x /\
            beal_pc_world_assigns (beal_sm_series Z) W (\z. A) x`,
  ASM_SMT_TAC[beal_pc_world_sees; BEAL_PC_READ_NORMAL; BEAL_WP_TEST_READ]);;

let BEAL_NS_TR_COMPARE = prove
 (`!k emb s S d p (m:num) a kappa
    (b:beal_env->((complex)beal_wp_cmd#real->num)->real) v kappa0 A J Y tt t2
    (t:idx->real).
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        FINITE S /\ S SUBSET tr_arith_fin_place k /\
        beal_wp_test_price_at (:B) (:I) k b v kappa0 /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ beal_ns_signals k A J Y /\
        beal_wp_test k A tt /\ beal_wp_test k A t2 /\
        beal_ns_aux k s (beal_frob k) S d p m a /\
        &0 <= d /\ &0 < kappa /\
        (!(Z:beal_sm_cx) W x
          (i:num) j sg.
            beal_sm_scaled_model k v kappa0 Z /\
            beal_sm_window_laws k v kappa0 Z /\
            beal_pc_world (beal_sm_series Z) W /\
            beal_pc_val (\z. beal_cone_env_carrier A) x /\
            beal_pc_world_assigns (beal_sm_series Z) W (\z. A) x /\
            beal_pc_world_sees W (beal_wp_test_read k v kappa0 Z A tt) x /\
            beal_pc_world_sees W (beal_wp_test_read k v kappa0 Z A t2) x /\
            i < m /\ j IN J /\
            sg IN group_carrier (galois_group (subfield_generated k {},k) I)
            ==> beal_ns_realizes_row k v kappa0 Z W (beal_ns_signals_cut Y)
                  (beal_band_scale (beal_ns_aux_d a i) kappa) (t j)
                  (FST(beal_ns_aux_chi a i))
                  ((\z w. sg (FST(beal_ns_signal Y x j) z w)),
                   (\z w. sg (SND(beal_ns_signal Y x j) z w))) /\
                beal_ns_realizes_row k v kappa0 Z W (beal_ns_signals_cut Y)
                  (beal_band_scale (beal_ns_aux_d a i) kappa) (t j)
                  (SND(beal_ns_aux_chi a i))
                  ((\z w. sg (FST(beal_ns_signal Y x j) z w)),
                   (\z w. sg (SND(beal_ns_signal Y x j) z w))))
        ==> b A (beal_wp_test_add tt
                  (beal_wp_test_sum k A {i:num | i < m}
                     (\i. beal_wp_test_sum k A {n:num | n < 2}
                            (\n. beal_wp_test_sum k A J
                                   (\j. beal_wp_test_sum k A
                                          (group_carrier
                                             (galois_group
                                                (subfield_generated k {},k)
                                                I))
                                          (\sg. beal_wp_test_win
                                                  (beal_ns_signals_aux_win
                                                     k A Y a d i n j sg)
                                                  (beal_band_scale
                                                     (beal_ns_aux_d a i)
                                                     kappa)
                                                  (t j))))))) <=
            b A (beal_wp_test_add tt t2)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_WP_TEST_PRICE_AT_COST_LE THEN
  MAP_EVERY EXISTS_TAC [`k:complex ring`; `v:complex->bool`; `kappa0:real`] THEN
  ASM_SIMP_TAC[BEAL_WP_TEST_ADD; BEAL_WP_TEST_SUM] THEN
  X_GEN_TAC `Z:beal_sm_cx` THEN
  DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PROFILES_LAWS) THEN
  REWRITE_TAC[BEAL_PC_READ_LE_IFF; BEAL_WP_TEST_READ_ADD;
              BEAL_PC_WORLD_SEES_SUP] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(INST
   [`kappa0:real`,`kappa:real`; `tt:(complex)beal_wp_cmd#real->num`,
    `t:(complex)beal_wp_cmd#real->num`]
   (SPEC_ALL(INST_TYPE [`:complex`,`:K`] BEAL_NS_TR_SEES_NORMAL))) THEN
  ASM_SIMP_TAC[BEAL_NS_SEES_AUX]);;

let BEAL_NS_TR_AUX_ROWS = prove
 (`!k s S d p m a (i:num).
        beal_ns_aux k s (beal_frob k) S d p m a /\ i < m
        ==> (FST(FST(beal_ns_aux_chi a i)) IN ring_carrier k /\
             SND(FST(beal_ns_aux_chi a i)) IN ring_carrier k /\
             !v. v IN tr_arith_fin_place k
                 ==> beal_ns_local k s (beal_frob k) S (beal_ns_aux_d a i) v
                       (FST(beal_ns_aux_chi a i))) /\
            (FST(SND(beal_ns_aux_chi a i)) IN ring_carrier k /\
             SND(SND(beal_ns_aux_chi a i)) IN ring_carrier k /\
             !v. v IN tr_arith_fin_place k
                 ==> beal_ns_local k s (beal_frob k) S (beal_ns_aux_d a i) v
                       (SND(beal_ns_aux_chi a i)))`,
  ASM_SMT_TAC[BEAL_NS_AUX_ADMITS; BEAL_NS_ADMITS_IN; BEAL_NS_ADMITS_FIN]);;

(* the system P at the type complex (its type is not an abbreviation there) *)
let beal_ns_tr_p =
 `P:(beal_env->((complex)beal_wp_cmd#real->num)->real)#
    ((complex->bool)->real->beal_env->((complex)beal_wp_cmd#real->num)->real)#
    (complex->bool)`;;

let BEAL_NS_DISCOUNT = prove
 (`!k emb s S d p (m:num) a kappa P A J Y tt.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        FINITE S /\ S SUBSET tr_arith_fin_place k /\
        beal_wp_system (:B) (:I) k P /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ beal_ns_signals k A J Y /\ beal_wp_test k A tt /\
        beal_ns_aux k s (beal_frob k) S d p m a /\
        &0 <= d /\ &0 < kappa /\
        beal_wp_test_pure k tt
        ==> beal_wp_system_c P A
              (beal_wp_test_discount kappa
                 (beal_wp_test_add tt
                    (beal_ns_signals_star k A J Y a d m kappa))) <=
            beal_wp_system_c P A
              (beal_wp_test_add tt (beal_ns_signals_taps k A J Y d))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_WP_TEST_DISCOUNT_ADD; BEAL_WP_TEST_MULTISET;
               MATCH_MP BEAL_WP_TEST_MULTISET (SPEC_ALL BEAL_NS_SIGNALS_STAR);
               BEAL_WP_TEST_PURE_DISCOUNT; BEAL_NS_SIGNALS_STAR_DISCOUNT] THEN
  W(fun (asl,w) -> MATCH_MP_TAC(INST
     [`&0`,`kappa0:real`; `beal_wp_system_v0 P:complex->bool`,`v:complex->bool`;
      rator(rator(lhand w)),
      `b:beal_env->((complex)beal_wp_cmd#real->num)->real`]
     (SPEC_ALL BEAL_NS_TR_COMPARE))) THEN
  ASM_REWRITE_TAC[BEAL_NS_SIGNALS_TAPS] THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_WP_SYSTEM_C_TRANSFER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(INST
   [`beal_wp_system_v0 P:complex->bool`,`v:complex->bool`; `&0`,`kappa:real`]
   (SPEC_ALL(INST_TYPE [`:complex`,`:K`] BEAL_NS_SEES_TAPS))) THEN
  ASM_SIMP_TAC[BEAL_NS_TR_AUX_ROWS; BEAL_NS_REALIZES_ROW_OF_TAPS]);;

let BEAL_NS_FLAGGED = prove
 (`!k emb s S d p (m:num) a kappa P A J Y tt v.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        FINITE S /\ S SUBSET tr_arith_fin_place k /\
        beal_wp_system (:B) (:I) k P /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ beal_ns_signals k A J Y /\ beal_wp_test k A tt /\
        beal_ns_aux k s (beal_frob k) S d p m a /\
        &0 <= d /\ &0 < kappa /\
        v IN S
        ==> beal_wp_system_w P v kappa A
              (beal_wp_test_add tt
                 (beal_ns_signals_star k A J Y a d m kappa)) <=
            beal_wp_system_w P v kappa A
              (beal_wp_test_add tt
                 (beal_ns_signals_flag_taps k A J Y
                    (beal_spectral_input_flag s v)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_ns_signals_star] THEN
  SUBGOAL_THEN `(v:complex->bool) IN tr_arith_fin_place k` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC BEAL_NS_TR_COMPARE THEN
  MAP_EVERY EXISTS_TAC
   [`emb:(complex->bool)->complex->real`; `s:beal_input`;
    `S:(complex->bool)->bool`; `p:num`; `v:complex->bool`; `kappa:real`] THEN
  ASM_REWRITE_TAC[BEAL_NS_SIGNALS_FLAG_TAPS] THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_WP_SYSTEM_W_TRANSFER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  MP_TAC(INST
   [`beal_spectral_input_flag s (v:complex->bool)`,`fl:beal_flag`]
   (SPEC_ALL(INST_TYPE [`:complex`,`:K`] BEAL_NS_SEES_FLAG))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `j:idx`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL(INST_TYPE [`:complex`,`:K`] BEAL_NS_SIGNAL_INTEGER)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THEN MATCH_MP_TAC BEAL_NS_REALIZES_ROW_OF_FLAG THEN
  ASM_SMT_TAC[BEAL_NS_LOCAL_FLAG; BEAL_NS_TR_AUX_ROWS]);;

let BEAL_NS_PLAIN = prove
 (`!k emb s S d p (m:num) a kappa P A J Y tt v.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        FINITE S /\ S SUBSET tr_arith_fin_place k /\
        beal_wp_system (:B) (:I) k P /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ beal_ns_signals k A J Y /\ beal_wp_test k A tt /\
        beal_ns_aux k s (beal_frob k) S d p m a /\
        &0 <= d /\ &0 < kappa /\
        v IN tr_arith_fin_place k /\ ~(v IN S) /\
        (!i:num. i < m
                 ==> ~(tr_arith_fin_place_res_prime k v IN
                       beal_ns_denominators (beal_spectral_input_band s)
                                            (beal_ns_aux_d a i)))
        ==> beal_wp_system_w P v kappa A
              (beal_wp_test_add tt
                 (beal_ns_signals_star k A J Y a d m kappa)) <=
            beal_wp_system_w P v kappa A
              (beal_wp_test_add tt (beal_ns_signals_taps k A J Y (&0)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_ns_signals_star] THEN
  MATCH_MP_TAC BEAL_NS_TR_COMPARE THEN
  MAP_EVERY EXISTS_TAC
   [`emb:(complex->bool)->complex->real`; `s:beal_input`;
    `S:(complex->bool)->bool`; `p:num`; `v:complex->bool`; `kappa:real`] THEN
  ASM_REWRITE_TAC[BEAL_NS_SIGNALS_TAPS] THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_WP_SYSTEM_W_TRANSFER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(INST [`&0`,`d:real`]
   (SPEC_ALL(INST_TYPE [`:complex`,`:K`] BEAL_NS_SEES_TAPS))) THEN
  ASM_REWRITE_TAC[REAL_SUB_RZERO] THEN DISCH_THEN(MP_TAC o SPEC `j:idx`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  CONJ_TAC THEN MATCH_MP_TAC BEAL_NS_REALIZES_ROW_OF_TAPS THEN
  ASM_SMT_TAC[BEAL_NS_LOCAL_INTEGRAL; BEAL_NS_TR_AUX_ROWS]);;

(* the star test scaled by r: the tops of its windows are scaled *)
let BEAL_NS_TR_SCALE_STAR = prove
 (`!k s ph S d p (m:num) A J Y a kappa r.
        beal_spectral_field k /\ FINITE J /\ beal_ns_signals k A J Y /\
        beal_ns_aux k s ph S d p m a /\ &0 <= d
        ==> beal_wp_test_scale r (beal_ns_signals_star k A J Y a d m kappa) =
            beal_wp_test_sum k A {i:num | i < m}
              (\i. beal_wp_test_sum k A {n:num | n < 2}
                     (\n. beal_wp_test_sum k A J
                            (\j. beal_wp_test_sum k A
                                   (group_carrier
                                      (galois_group
                                         (subfield_generated k {},k) I))
                                   (\sg. beal_wp_test_win
                                           (beal_ns_signals_aux_win
                                              k A Y a d i n j sg)
                                           (beal_band_scale
                                              (beal_ns_aux_d a i) kappa)
                                           (r * beal_ns_signals_t Y j)))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_NS_FINITE_GALOIS) THEN
  REWRITE_TAC[beal_ns_signals_star] THEN
  MAP_EVERY (fun v ->
    W(MP_TAC o PART_MATCH (lhand o rand) BEAL_WP_TEST_SCALE_SUM o
      lhand o snd) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; BEAL_WP_TEST_SUM] THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC BEAL_WP_TEST_SUM_EQ THEN X_GEN_TAC v THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC)
   [`i:num`; `n:num`] THEN
  ASM_SIMP_TAC[BEAL_WP_TEST_SCALE_SUM; BEAL_WP_TEST_SUM] THEN
  ASM_SMT_TAC[BEAL_WP_TEST_SUM_EQ; BEAL_NS_SIGNALS_AUX_WIN; BEAL_WP_TEST_SCALE_SUM;
    BEAL_WP_TEST_WIN; beal_wp_test_win; BEAL_WP_TEST_SCALE_RUN]);;

let BEAL_NS_COOLED = prove
 (`!k emb s S d p (m:num) a kappa P A J Y tt v dl r.
        beal_spectral_field k /\
        galois_extension (subfield_generated k {},k) I /\
        beal_spectral_input k emb s /\
        FINITE S /\ S SUBSET tr_arith_fin_place k /\
        beal_wp_system (:B) (:I) k P /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ beal_ns_signals k A J Y /\ beal_wp_test k A tt /\
        beal_ns_aux k s (beal_frob k) S d p m a /\
        &0 <= d /\ &0 < kappa /\
        v IN tr_arith_fin_place k /\ ~(v IN S) /\
        (!j. j IN J ==> &0 <= beal_ns_signals_t Y j) /\
        beal_wp_test_pure k tt /\
        &0 < dl /\ &0 <= r /\ r <= &1 /\
        (!i:num. i < m /\
                 tr_arith_fin_place_res_prime k v IN
                 beal_ns_denominators (beal_spectral_input_band s)
                                      (beal_ns_aux_d a i)
                 ==> (tr_arith_fin_place_abv k v
                        (ring_of_int k (number_field_discriminant k)) = &1 /\
                      beal_ns_supply (:B) (:I) k s A J Y tt kappa dl v) /\
                     r = beal_ns_cooling (beal_spectral_input_band s) dl
                           (tr_arith_fin_place_res_prime k v))
        ==> beal_wp_system_w P v kappa A
              (beal_wp_test_add tt
                 (beal_ns_signals_star k A J Y a d m kappa)) <=
            r * beal_wp_system_c P A
                  (beal_wp_test_add tt (beal_ns_signals_taps k A J Y (&0))) +
            (&1 - r) *
            beal_wp_system_c P A
              (beal_wp_test_add tt
                 (beal_ns_signals_star k A J Y a d m kappa))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_wp_test k A
      (beal_wp_test_add tt (beal_ns_signals_star k A J Y a d m kappa)) /\
    beal_wp_test k A
      (beal_wp_test_add tt (beal_ns_signals_taps k A J Y (&0))) /\
    beal_wp_multiset (tt:(complex)beal_wp_cmd#real->num) /\
    beal_wp_multiset (beal_ns_signals_star k A J Y a d m kappa) /\
    beal_wp_multiset (beal_ns_signals_taps (k:complex ring) A J Y (&0))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_WP_TEST_ADD; BEAL_NS_SIGNALS_STAR; BEAL_NS_SIGNALS_TAPS;
                  BEAL_WP_TEST_MULTISET];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:complex ring`; beal_ns_tr_p; `A:beal_env`; `v:complex->bool`;
    `kappa:real`; `r:real`;
    `beal_wp_test_add tt (beal_ns_signals_star k A J Y a d m kappa)`]
   BEAL_WP_SYSTEM_RECESSION_SCALE) THEN
  MP_TAC(ISPECL
   [`k:complex ring`; beal_ns_tr_p; `A:beal_env`; `r:real`;
    `beal_wp_test_add tt (beal_ns_signals_taps (k:complex ring) A J Y (&0))`]
   BEAL_WP_SYSTEM_C_SCALE_NONNEG) THEN
  MP_TAC(ISPECL
   [`k:complex ring`; beal_ns_tr_p; `A:beal_env`; `v:complex->bool`;
    `kappa:real`;
    `beal_wp_test_scale r
      (beal_wp_test_add tt
         (beal_ns_signals_taps (k:complex ring) A J Y (&0)))`]
   BEAL_WP_SYSTEM_DOM) THEN
  ASM_SIMP_TAC[BEAL_WP_TEST_SCALE] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[beal_wp_test_pure; BEAL_WP_TEST_ALL_SCALE; BEAL_WP_TEST_MULTISET;
     BEAL_WP_TEST_ALL_ADD; BEAL_WP_TEST_TAPS_PURE; BEAL_NS_SIGNALS_ONLY_TAPS];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `ws1 <= ws0
    ==> ws0 <= cs0 ==> cs0 = r * c0 ==> w1 <= ws1 + (&1 - r) * c1
    ==> w1 <= r * c0 + (&1 - r) * c1`) THEN
  ASM_SIMP_TAC[BEAL_WP_TEST_SCALE_ADD; BEAL_NS_TR_SCALE_STAR] THEN
  W(fun (asl,w) -> MATCH_MP_TAC(INST
     [`kappa:real`,`kappa0:real`; rator(rator(lhand w)),
      `b:beal_env->((complex)beal_wp_cmd#real->num)->real`]
     (SPEC_ALL BEAL_NS_TR_COMPARE))) THEN
  ASM_SIMP_TAC[BEAL_WP_TEST_SCALE; BEAL_NS_SIGNALS_TAPS] THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_WP_SYSTEM_W_TRANSFER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL(INST_TYPE [`:complex`,`:K`] BEAL_NS_SEES_TAPS_SCALE)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `j:idx`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC
   `tr_arith_fin_place_res_prime (k:complex ring) v IN
    beal_ns_denominators (beal_spectral_input_band s)
                         (beal_ns_aux_d a (i:num))`
  THENL
   [ALL_TAC;
    CONJ_TAC THEN MATCH_MP_TAC BEAL_NS_REALIZES_ROW_OF_TAPS THEN
    ASM_SMT_TAC[BEAL_NS_LOCAL_INTEGRAL; BEAL_NS_TR_AUX_ROWS]] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_SIMP_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (ASSUME_TAC o SYM)) THEN
  SUBGOAL_THEN `&0 < r` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_NS_COOLING_POS; BEAL_SM_RES_PRIME];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_world_sees W
      (beal_wp_test_read k v kappa
         (Z:beal_sm_cx) A
         (beal_wp_test_scale r
            (beal_wp_test_add tt
               (beal_ns_signals_taps (k:complex ring) A J Y (&0))))) x`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_WP_TEST_SCALE_ADD; BEAL_WP_TEST_READ_ADD;
     BEAL_PC_WORLD_SEES_SUP];
    ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC BEAL_NS_REALIZES_ROW_OF_LOOSE THEN
  MAP_EVERY EXISTS_TAC
   [`emb:(complex->bool)->complex->real`; `s:beal_input`; `dl:real`] THEN
  ASM_SIMP_TAC[BEAL_NS_SIGNAL_CLAUSES; BEAL_NS_SUPPLY_FEEDS;
    BEAL_NS_TR_AUX_ROWS] THEN
  ASM_SMT_TAC[BEAL_NS_LOCAL_LOOSE; BEAL_NS_TR_AUX_ROWS]);;

type_invention_error := false;;
