(* ========================================================================= *)
(* Completing the digits, for a general number field K. General version of   *)
(* RH/rh_resonance_integration_digits.ml. The pulse price estimates of a     *)
(* realization are combined with low propagation (one low signal per lane,   *)
(* the full input value, whose residue is the second vector label; the       *)
(* total charge is the toll of copying that label) or with the extraction    *)
(* of the seed geometry from the last fork: low full digits and high raw     *)
(* seeds (before the further splitting of                                    *)
(* RH/erh_resonance_seed_localize.ml).                                       *)
(*                                                                           *)
(* This file has the lemmas; the theorem ERH_RESONANCE_DIGITS stands in      *)
(* RH/erh_resonance_pulse.ml (it cites ERH_RESONANCE_REALIZATION_PRICED,     *)
(* which stands there).                                                      *)
(*                                                                           *)
(* Encoding (RH/erh_resonance_contract.ml, RH/erh_resonance_seed_defs.ml,    *)
(* RH/erh_resonance_integration_realization.ml,                              *)
(* RH/erh_resonance_construct_spec.ml,                                       *)
(* RH/erh_resonance_propagate_low_spec.ml).                                  *)
(* - The number field is kh:A ring, a digit prime Q:(A)erh_digit_prime_data  *)
(*   with erh_digit_prime kh Q (explicit, as the conditions on the cold      *)
(*   prices: H over kh, Jq over the integers modulo q); q >= 10^6 is         *)
(*   1000000 <= erh_digit_prime_q Q. sa, H, Jq are universally quantified.   *)
(* - ERH_RESONANCE_DIGITS has no hypotheses for the results it rests on:     *)
(*   they are cited as theorems. ERH_RESONANCE_REALIZATION_PRICED cites      *)
(*   pulse saturation, RH_RESONANCE_PULSE_SATURATION                         *)
(*   (RH/rh_resonance_secant_proof.ml), and the mirror bound,                *)
(*   RH_REFLECTION_MIRROR_MIRROR_BOUND. ERH_RESONANCE_REALIZE cites the      *)
(*   construction, ERH_RESONANCE_CONSTRUCT, and ERH_RESONANCE_DIGITS uses    *)
(*   ERH_RESONANCE_REALIZE at (:A) (:int) (the number fields on the type A   *)
(*   of kh; the births must control the cold price H over kh:A ring and the  *)
(*   cold price Jq over the integers modulo q). Where the two parts of low   *)
(*   propagation, tag and peel, are used, the proof of                       *)
(*   ERH_RESONANCE_DIGITS_FULL_DIGIT cites the theorems                      *)
(*   ERH_RESONANCE_LOW_TAG and ERH_RESONANCE_LOW_PEEL                        *)
(*   (RH/erh_resonance_propagate_low.ml, which this file also needs), at the *)
(*   types K, B of the tag tests of the full digits.                         *)
(* - In erh_resonance_can_low_digit the index set of the low signals is a    *)
(*   set J:idx->bool; the low signals (one per lane l < n) are indexed by    *)
(*   idx codes of the lanes in the proof.                                    *)
(* - Lemmas: ERH_RESONANCE_DIGITS_FULL_DIGIT (a priced realization gives a   *)
(*   full digit, erh_full_digit, at a low digit) and _RAW_SEED (a raw seed,  *)
(*   erh_resonance_is_raw_seed, at a digit that is not low); for them        *)
(*   ERH_RESONANCE_DIGITS_LABELS, the lemmas on the low signals of the lanes *)
(*   _LOW, _LOWS_VIEW, _LOWS_CHARGE, _LOWS_OK, and the reindexing lemmas     *)
(*   _REINDEX_VIEW, _REINDEX_CHARGE, _REINDEX_OK, _REINDEX_GOOD, _REINDEX    *)
(*   (from the lanes to idx codes). The helpers                              *)
(*   RH_RESONANCE_DIGITS_WORD_EQ, _BUDGET_ARITH, _POW_BOUNDS of              *)
(*   RH/rh_resonance_integration_digits.ml do not mention K and are used     *)
(*   as they are (_SELECT in the proof of ERH_RESONANCE_DIGITS).             *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/erh_resonance_integration_realization.ml";;
needs "RH/erh_resonance_propagate_low_spec.ml";;
needs "RH/erh_resonance_contract.ml";;
needs "RH/rh_primes_band_ops.ml";;
needs "RH/erh_comparison_low_budget.ml";;
needs "RH/erh_comparison_charge.ml";;
needs "RH/rh_activation_transfer_momentum.ml";;
needs "RH/erh_resonance_seed_extract.ml";;
needs "RH/rh_resonance_integration_digits.ml";;
needs "RH/erh_resonance_propagate_low.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ERH_RESONANCE_DIGITS_LABELS = prove
 (`!(kh:A ring) Q (p:num#real) n Tv f setup g (kty:K->bool) (lty:L->bool).
        erh_resonance_realization kh Q p n Tv f setup g kty lty
        ==> rh_birth_state Tv /\
            (!e. e IN rh_view_carrier Tv ==> f e IN rh_resonance_labels (erh_digit_prime_q (Q:(A)erh_digit_prime_data)) n)`,
  ASM_SMT_TAC[erh_resonance_realization; rh_birth_born; RH_RESONANCE_REALIZATION_BORN_MAPS;
    RH_RESONANCE_INITIAL_START_CARRIER]);;

let ERH_RESONANCE_DIGITS_RAW_SEED = prove
 (`!(kh:A ring) Q sa s (p:num#real) j Fp n Tv f setup g
    (H:plane_price)
    (Jq:plane_price_int) (kty:K->bool) (bty:B->bool).
        erh_digit_prime kh Q /\ rh_resonance_params (erh_digit_prime_q (Q:(A)erh_digit_prime_data)) p /\
        rh_primes_scale (erh_digit_prime_q (Q:(A)erh_digit_prime_data)) sa s /\
        j IN rh_digit s /\ erh_resonance_tuned kh Q s p j /\
        ~rh_digit_low s j /\
        rh_aperture_profile (rh_profile_fun Fp) /\
        erh_resonance_realization kh Q p n Tv f setup g (:A) (:int) /\
        erh_resonance_realization_priced kh Q p n Tv f setup g H Jq s j
        ==> erh_resonance_is_raw_seed kh Q H Jq rh_resonance_exponent s j Fp
              Tv n (erh_resonance_realization_o kh p setup g) kty bty`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `number_field (kh:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ERH_DIGIT_PRIME_NUMBER_FIELD]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ERH_RESONANCE_DIGITS_LABELS) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [erh_resonance_realization_priced])
  THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC `{}:real^2->bool`)
    (MP_TAC o SPECL [`{}:real^2->bool`; `Fp:rh_profile`])) THEN
  ASM_SIMP_TAC[FINITE_EMPTY; RH_RESONANCE_REALIZATION_STAR_EMPTY;
               RH_RESONANCE_INITIAL_TOLL_EMPTY; REAL_MUL_RZERO;
               REAL_ADD_RID] THEN
  REPEAT DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [erh_resonance_realization]) THEN
  ASM_REWRITE_TAC[erh_resonance_is_raw_seed; erh_resonance_is_seed_at] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[erh_resonance_realization_o; erh_resonance_realization_out; rh_resonance_lead;
      ERH_WIDTH_LE_MONO; erh_resonance_narrow; ERH_RESONANCE_TUNED_RAW_WIDTH];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM erh_resonance_seed_bank_raw; erh_resonance_realization_o;
              erh_resonance_realization_out] THEN
  MATCH_MP_TAC ERH_RESONANCE_FORK_FINAL_SEED THEN
  ASM_SMT_TAC[ERH_RESONANCE_TUNED_RAW_BANK_WIDTH; ERH_RESONANCE_TUNED_K_HIGH;
    ERH_RESONANCE_TUNED_RAW_SIZE]);;

let ERH_RESONANCE_DIGITS_LOW = prove
 (`!(kh:A ring) Q sa s (p:num#real) n l.
        erh_digit_prime kh Q /\ rh_primes_scale (erh_digit_prime_q (Q:(A)erh_digit_prime_data)) sa s /\
        rh_resonance_params (erh_digit_prime_q (Q:(A)erh_digit_prime_data)) p /\ l < n
        ==> erh_low kh Q (rh_resonance_labels (erh_digit_prime_q (Q:(A)erh_digit_prime_data)) n) (erh_low_mk (\e. SND (erh_resonance_initial_input (kh:A ring) Q n l e))
            (erh_resonance_initial_height kh Q) (rh_resonance_params_kin p)
            (rh_primes_band_div (rh_primes_scale_l s)
               (&(rh_resonance_params_k p)))
            (&1 / &(rh_primes_scale_b s) / &(rh_resonance_params_k p))
            (&10 * &(rh_resonance_params_k p)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_RESONANCE_PARAMS_K_POS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRIMES_SCALE_B_POS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_primes_scale]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_primes_regular_l])
  THEN
  ASM_SIMP_TAC[erh_low; erh_low_x; erh_low_h; erh_low_cell; erh_low_big_s; erh_low_s; erh_low_v;
    RH_RESONANCE_PARAMS_CELLS; RH_PRIMES_BAND_DIV; ERH_RESONANCE_INITIAL_HEIGHT_POS; REAL_LT_IMP_LE;
    ERH_RESONANCE_INITIAL_WIDTH_SND; RH_PRIMES_BAND_FUNDAMENTAL_DIV; REAL_LT_DIV; REAL_LT_MUL;
    REAL_OF_NUM_LT; ARITH] THEN
  ASM_SMT_TAC[RH_PRIMES_BAND_MEM_CARRIER_DIV; IN_REAL_INTERVAL; REAL_LE_LDIV_EQ]);;

let ERH_RESONANCE_DIGITS_LOWS_VIEW = prove
 (`!(kh:A ring) Q (p:num#real) s n (Tv:(real^2)view) (f:idx->idx).
        erh_digit_prime kh Q /\
        (!e. e IN rh_view_carrier Tv ==> f e IN rh_resonance_labels (erh_digit_prime_q (Q:(A)erh_digit_prime_data)) n)
        ==> erh_view_with_lows Q Tv {l | l < n} (\l. erh_low_comap (erh_low_mk (\e. SND (erh_resonance_initial_input (kh:A ring) Q n l e))
            (erh_resonance_initial_height kh Q) (rh_resonance_params_kin p)
            (rh_primes_band_div (rh_primes_scale_l s)
               (&(rh_resonance_params_k p)))
            (&1 / &(rh_primes_scale_b s) / &(rh_resonance_params_k p))
            (&10 * &(rh_resonance_params_k p))) (f:idx->idx)) =
            rh_resonance_realization_star (erh_digit_prime_q (Q:(A)erh_digit_prime_data)) n Tv f
              {(&10 * &(rh_resonance_params_k p)) % rh_axis}`,
  REPEAT STRIP_TAC THEN SIMP_TAC[RH_VIEW_EXT; ERH_VIEW_REL_WITH_LOWS; FINITE_NUMSEG_LT;
    rh_resonance_realization_star; RH_VIEW_REL_SUP; RH_VIEW_REL_COMAP; rh_resonance_initial_extra;
    RH_VIEW_REL_COPIES; FINITE_SING] THEN
  REWRITE_TAC[ERH_LOW_DEST_COMAP; ERH_LOW_RES_COMAP; erh_low_dest; erh_low_res;
              erh_low_x; erh_low_v; IN_SING; IN_ELIM_THM] THEN
  ASM_SMT_TAC[RH_VIEW_REL_IN; ERH_RESONANCE_INITIAL_RES_SND; RH_RESONANCE_DIGITS_WORD_EQ;
    rh_resonance_labels; TR_BASIC_IXPROD_FST_SND]);;

let ERH_RESONANCE_DIGITS_LOWS_CHARGE = prove
 (`!(kh:A ring) Q sa s (p:num#real) n (f:idx->idx).
        erh_digit_prime kh Q /\ rh_primes_scale (erh_digit_prime_q (Q:(A)erh_digit_prime_data)) sa s /\
        rh_resonance_params (erh_digit_prime_q (Q:(A)erh_digit_prime_data)) p
        ==> erh_charge Q {l | l < n} (\l. erh_low_comap (erh_low_mk (\e. SND (erh_resonance_initial_input (kh:A ring) Q n l e))
            (erh_resonance_initial_height kh Q) (rh_resonance_params_kin p)
            (rh_primes_band_div (rh_primes_scale_l s)
               (&(rh_resonance_params_k p)))
            (&1 / &(rh_primes_scale_b s) / &(rh_resonance_params_k p))
            (&10 * &(rh_resonance_params_k p))) (f:idx->idx)) =
            &n * rh_resonance_initial_toll (erh_digit_prime_q (Q:(A)erh_digit_prime_data)) p
                   {(&10 * &(rh_resonance_params_k p)) % rh_axis}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[erh_charge; ERH_LOW_CHARGE_COMAP] THEN
  TRANS_TAC EQ_TRANS
   `sum {l | l < n} (\l:num. rh_resonance_initial_toll (erh_digit_prime_q (Q:(A)erh_digit_prime_data)) p
      {(&10 * &(rh_resonance_params_k p)) % rh_axis})` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `l:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MP_TAC(SPEC_ALL ERH_RESONANCE_DIGITS_LOW) THEN
    ASM_SMT_TAC[ERH_LOW_CHARGE_EQ; rh_resonance_initial_toll; erh_low_dest; erh_low_cell; erh_low_v;
      rh_cell_seg];
    SIMP_TAC[SUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT]]);;

let ERH_RESONANCE_DIGITS_LOWS_OK = prove
 (`!(kh:A ring) Q sa s (p:num#real) j n.
        erh_digit_prime kh Q /\ rh_primes_scale (erh_digit_prime_q (Q:(A)erh_digit_prime_data)) sa s /\
        rh_resonance_params (erh_digit_prime_q (Q:(A)erh_digit_prime_data)) p /\
        erh_resonance_tuned kh Q s p j /\ rh_digit_low s j
        ==> erh_low_ok (rh_resonance_initial_start (erh_digit_prime_q (Q:(A)erh_digit_prime_data)) p n) n {l | l < n}
              (\l. (erh_low_mk (\e. SND (erh_resonance_initial_input (kh:A ring) Q n l e))
            (erh_resonance_initial_height kh Q) (rh_resonance_params_kin p)
            (rh_primes_band_div (rh_primes_scale_l s)
               (&(rh_resonance_params_k p)))
            (&1 / &(rh_primes_scale_b s) / &(rh_resonance_params_k p))
            (&10 * &(rh_resonance_params_k p))))
              (&(rh_primes_scale_m s) * &(rh_primes_scale_b s) pow 10)
              (&(rh_primes_scale_m s) pow rh_resonance_exponent)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `rh_resonance_params_k p = rh_primes_scale_m s` ASSUME_TAC THENL
   [ASM_MESON_TAC[ERH_RESONANCE_TUNED_K_LOW; ERH_DIGIT_PRIME_NUMBER_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `&2 <= &(rh_primes_scale_m s) /\ &2 <= &(rh_primes_scale_b s) /\
                &(rh_primes_scale_b s) <= &(rh_primes_scale_m s)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_PRIMES_SCALE_B_LE_M; rh_primes_scale];
    ALL_TAC] THEN
  REWRITE_TAC[erh_low_ok; erh_low_x; erh_low_cell; erh_low_big_s;
              erh_low_s; erh_low_v; FINITE_NUMSEG_LT; IN_ELIM_THM;
              CARD_NUMSEG_LT] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[ERH_RESONANCE_INITIAL_HELD_INPUT; rh_resonance_held; RH_VIEW_HOLDS_ON_MAP];
    MP_TAC(ISPEC `{l:num | l < n}` SUM_BOUND) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    MP_TAC(SPEC_ALL ERH_RESONANCE_DIGITS_LOW) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP ERH_LOW_BUDGET_LE) THEN
    REWRITE_TAC[erh_low_h; erh_low_s] THEN
    ASM_SMT_TAC[RH_RESONANCE_DIGITS_BUDGET_ARITH; ERH_RESONANCE_INITIAL_HEIGHT_POS;
      erh_resonance_tuned];
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_POS; RH_RESONANCE_DIGITS_POW_BOUNDS];
    ASM_SIMP_TAC[RH_RESONANCE_DIGITS_POW_BOUNDS];
    X_GEN_TAC `l:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[real_div; REAL_MUL_LID; REAL_INV_MUL;
      REAL_INV_INV] THEN
    TRANS_TAC REAL_LE_TRANS `&(rh_primes_scale_m s) * &(rh_primes_scale_m s)`
    THEN ASM_SMT_TAC[REAL_LE_RMUL; RH_RESONANCE_DIGITS_POW_BOUNDS];
    ASM_SMT_TAC[rh_primes_scale; rh_primes_regular_l; RH_PRIMES_BAND_CARD_DIV; REAL_OF_NUM_POW;
      RH_RESONANCE_DIGITS_POW_BOUNDS]]);;

let ERH_RESONANCE_DIGITS_FULL_DIGIT = prove
 (`!(kh:A ring) Q sa s (p:num#real) j Fp n Tv f setup g
    (H:plane_price)
    (Jq:plane_price_int) (kty:K->bool) (bty:B->bool).
        erh_digit_prime kh Q /\ rh_resonance_params (erh_digit_prime_q (Q:(A)erh_digit_prime_data)) p /\
        rh_primes_scale (erh_digit_prime_q (Q:(A)erh_digit_prime_data)) sa s /\
        j IN rh_digit s /\ erh_resonance_tuned kh Q s p j /\
        rh_digit_low s j /\
        rh_aperture_profile (rh_profile_fun Fp) /\
        erh_resonance_realization kh Q p n Tv f setup g (:A) (:int) /\
        erh_resonance_realization_priced kh Q p n Tv f setup g H Jq s j
        ==> erh_full_digit kh Q H Jq rh_resonance_exponent s j Fp Tv
              {l | l < n} (\l. erh_low_comap (erh_low_mk (\e. SND (erh_resonance_initial_input (kh:A ring) Q n l e))
            (erh_resonance_initial_height kh Q) (rh_resonance_params_kin p)
            (rh_primes_band_div (rh_primes_scale_l s)
               (&(rh_resonance_params_k p)))
            (&1 / &(rh_primes_scale_b s) / &(rh_resonance_params_k p))
            (&10 * &(rh_resonance_params_k p))) (f:idx->idx)) n
              (erh_resonance_realization_o kh p setup g)
              (\l e. ring_mul kh
                       (erh_digit_prime_quot_pow kh Q j 1
                          (rh_resonance_params_k p))
                       (rh_resonance_full
                          (erh_resonance_realization_out kh p setup g) l e))
              kty bty`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `number_field (kh:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ERH_DIGIT_PRIME_NUMBER_FIELD]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ERH_RESONANCE_DIGITS_LABELS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ERH_RESONANCE_REALIZATION_PULSE o
    CONJ (ASSUME `number_field (kh:A ring)`)) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [erh_resonance_realization_priced])
  THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (MP_TAC o SPEC `{(&10 * &(rh_resonance_params_k p)) % rh_axis}`)
    (MP_TAC o SPECL [`{(&10 * &(rh_resonance_params_k p)) % rh_axis}`;
      `Fp:rh_profile`])) THEN
  ASM_REWRITE_TAC[FINITE_SING] THEN REPEAT DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [erh_resonance_realization]) THEN
  SUBGOAL_THEN
   `!l. l < n ==> erh_low kh Q (rh_view_carrier (Tv:(real^2)view))
                    (erh_low_comap (erh_low_mk (\e. SND (erh_resonance_initial_input (kh:A ring) Q n l e))
            (erh_resonance_initial_height kh Q) (rh_resonance_params_kin p)
            (rh_primes_band_div (rh_primes_scale_l s)
               (&(rh_resonance_params_k p)))
            (&1 / &(rh_primes_scale_b s) / &(rh_resonance_params_k p))
            (&10 * &(rh_resonance_params_k p))) f)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC ERH_LOW_COMAP THEN
    EXISTS_TAC `rh_resonance_labels (erh_digit_prime_q (Q:(A)erh_digit_prime_data)) n` THEN
    ASM_SIMP_TAC[ERH_RESONANCE_DIGITS_LOW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `erh_digit_prime_quot_pow (kh:A ring) Q j 1 (rh_resonance_params_k p) IN
    ring_carrier(ring_of_integers kh)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ERH_DIGIT_PRIME_WIDTH_QUOT_POW; erh_width_le];
    ALL_TAC] THEN
  ASM_SIMP_TAC[erh_full_digit; ERH_RESONANCE_DIGITS_LOWS_VIEW;
    ERH_RESONANCE_DIGITS_LOWS_CHARGE] THEN
  REPEAT CONJ_TAC THENL
   [(* low *)
    MATCH_MP_TAC ERH_LOW_OK_PULL THEN
    EXISTS_TAC `rh_resonance_initial_start
      (erh_digit_prime_q (Q:(A)erh_digit_prime_data)) p n` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[ERH_RESONANCE_DIGITS_LOWS_OK];
      TRANS_TAC RH_VIEW_LE_TRANS `rh_view_comap (rh_view_carrier (Tv:(real^2)view)) (rh_view_center
        (rh_resonance_initial_start (erh_digit_prime_q (Q:(A)erh_digit_prime_data)) p n)) f` THEN
      ASM_SMT_TAC[RH_VIEW_COMAP_MONO; RH_VIEW_LE_CENTER; rh_birth_born; rh_birth_hom]];
    (* height *)
    ASM_SMT_TAC[RH_RESONANCE_FULL_APPLY; ERH_RESONANCE_TUNED_LOW_WIDTH; erh_resonance_narrow;
      erh_resonance_realization_out];
    (* typing of the output *)
    ASM_SMT_TAC[erh_resonance_realization_o; erh_resonance_realization_out; rh_resonance_lead;
      erh_resonance_narrow; erh_width_le];
    (* tag *)
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC ERH_RESONANCE_LOW_TAG THEN
    MAP_EVERY EXISTS_TAC
     [`Q:(A)erh_digit_prime_data`; `sa:num#real`; `p:num#real`;
      `Tv:(real^2)view`; `n:num`; `setup:(A#A)rh_resonance_setup`;
      `(\l. erh_low_comap (erh_low_mk
          (\e. SND (erh_resonance_initial_input (kh:A ring) Q n l e))
            (erh_resonance_initial_height kh Q) (rh_resonance_params_kin p)
            (rh_primes_band_div (rh_primes_scale_l s)
               (&(rh_resonance_params_k p)))
            (&1 / &(rh_primes_scale_b s) / &(rh_resonance_params_k p))
            (&10 * &(rh_resonance_params_k p))) (f:idx->idx))`;
      `k:K ring`; `A:B ring`; `alg:K->B`; `l:real`] THEN
    ASM_SMT_TAC[ERH_RESONANCE_TUNED_K_LOW; ERH_RESONANCE_TUNED_B_LOW; ERH_LOW_X_COMAP; erh_low_x;
      RH_RESONANCE_FULL_APPLY; ERH_LOW_V_COMAP; erh_low_v; ERH_LOW_BIG_S_COMAP; erh_low_big_s;
      RH_RESONANCE_PARAMS_K_POS; RH_PRIMES_BAND_MEM_CARRIER_DIV; RH_MOMENTUM_OF_S];
    (* peel *)
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC RH_VIEW_KNOWS_WEAKEN THEN
    EXISTS_TAC `\P:real^2. max (P$1) (&0)` THEN CONJ_TAC THENL
     [ALL_TAC; ASM_SMT_TAC[rh_aperture_profile]] THEN
    REWRITE_TAC[erh_resonance_realization_o] THEN
    MP_TAC(SPEC_ALL ERH_RESONANCE_DIGITS_LOWS_VIEW) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC ERH_RESONANCE_LOW_PEEL THEN
    MAP_EVERY EXISTS_TAC [`p:num#real`; `setup:(A#A)rh_resonance_setup`] THEN
    ASM_REWRITE_TAC[ERH_LOW_V_COMAP; erh_low_v] THEN CONJ_TAC THENL
     [X_GEN_TAC `l:num` THEN DISCH_TAC THEN
      EXISTS_TAC `erh_digit_prime_rep_one (Q:(A)erh_digit_prime_data)` THEN
      ASM_SIMP_TAC[erh_low_res; ERH_LOW_X_COMAP; erh_low_x; RH_RESONANCE_FULL_APPLY;
        RH_RESONANCE_LEAD_APPLY; ERH_RESONANCE_INITIAL_RESIDUAL];
      REWRITE_TAC[erh_digit_prime_alpha] THEN
      MATCH_MP_TAC ERH_DIGIT_PRIME_QUOT_POW_MUL THEN
      ASM_REWRITE_TAC[MULT_CLAUSES] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[rh_digit; IN_ELIM_THM]) THEN
      ASM_SMT_TAC[ERH_RESONANCE_TUNED_K_LOW]]]);;

let ERH_RESONANCE_DIGITS_REINDEX_VIEW = prove
 (`!(Q:(A)erh_digit_prime_data) (V:(real^2)view) (J:I->bool)
    (lows:I->(A)erh_low) (f:I->idx) lows'.
        FINITE J /\ (!i. i IN J ==> lows' (f i) = lows i)
        ==> erh_view_with_lows Q V (IMAGE f J) lows' =
            erh_view_with_lows Q V J lows`,
  ASM_SIMP_TAC[RH_VIEW_EXT; ERH_VIEW_REL_WITH_LOWS; FINITE_IMAGE; IMP_CONJ; FORALL_IN_IMAGE]);;

let ERH_RESONANCE_DIGITS_REINDEX_CHARGE = prove
 (`!(Q:(A)erh_digit_prime_data) (J:I->bool) (lows:I->(A)erh_low)
    (f:I->idx) lows'.
        (!x y. x IN J /\ y IN J /\ f x = f y ==> x = y) /\
        (!i. i IN J ==> lows' (f i) = lows i)
        ==> erh_charge Q (IMAGE f J) lows' = erh_charge Q J lows`,
  ASM_SMT_TAC[erh_charge; SUM_IMAGE; SUM_EQ; o_THM]);;

let ERH_RESONANCE_DIGITS_REINDEX_OK = prove
 (`!(V:(real^2)view) n (J:I->bool) (lows:I->(A)erh_low) (f:I->idx) lows'
    M B.
        (!x y. x IN J /\ y IN J /\ f x = f y ==> x = y) /\
        (!i. i IN J ==> lows' (f i) = lows i) /\
        erh_low_ok V n J lows M B
        ==> erh_low_ok V n (IMAGE f J) lows' M B`,
  REPEAT GEN_TAC THEN REWRITE_TAC[erh_low_ok] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN CONJ_TAC THENL
   [W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand) SUM_IMAGE (lhand w))) THEN
    ASM_SMT_TAC[SUM_EQ; o_THM];
    ASM_SMT_TAC[CARD_IMAGE_INJ]]);;

let ERH_RESONANCE_DIGITS_REINDEX_GOOD = prove
 (`!s (k:K ring) (spec:num->B->momentum->bool) (red:A->K) ph l
    (V:(real^2)view) (J:I->bool) (lows:I->(A)erh_low) (f:I->idx) lows'.
        (!i. i IN J ==> lows' (f i) = lows i)
        ==> (erh_tag_test_good s k spec red ph l V (IMAGE f J) lows' <=>
             erh_tag_test_good s k spec red ph l V J lows)`,
  ASM_SIMP_TAC[erh_tag_test_good; IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE]);;

let ERH_RESONANCE_DIGITS_REINDEX = prove
 (`!(kh:A ring) Q H Jq C s j Fp (V:(real^2)view) (J:I->bool)
    (lows:I->(A)erh_low) n ob z (kty:K->bool) (bty:B->bool) (f:I->idx) lows'.
        (!x y. x IN J /\ y IN J /\ f x = f y ==> x = y) /\
        (!i. i IN J ==> lows' (f i) = lows i) /\
        erh_full_digit kh Q H Jq C s j Fp V J lows n ob z kty bty
        ==> erh_full_digit kh Q H Jq C s j Fp V (IMAGE f J) lows' n ob z
              kty bty`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[erh_full_digit] THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (J:I->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[erh_low_ok]; ALL_TAC] THEN
  SUBGOAL_THEN
   `erh_charge (Q:(A)erh_digit_prime_data) (IMAGE (f:I->idx) J) lows' =
    erh_charge Q J lows`
  SUBST1_TAC THENL
   [MATCH_MP_TAC ERH_RESONANCE_DIGITS_REINDEX_CHARGE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ERH_RESONANCE_DIGITS_REINDEX_VIEW;
               ERH_RESONANCE_DIGITS_REINDEX_GOOD] THEN
  ASM_SMT_TAC[ERH_RESONANCE_DIGITS_REINDEX_OK]);;
