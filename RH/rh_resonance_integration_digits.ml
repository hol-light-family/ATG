(* ========================================================================= *)
(* Completing the digits. The pulse price estimates of a realization are     *)
(* combined with low propagation (one low signal per lane, the full input    *)
(* value, whose residue is the second vector label; the total charge is the  *)
(* toll of copying that label) or with the extraction of the seed geometry   *)
(* from the last fork: low full digits and high raw seeds (before the        *)
(* further splitting of RH/rh_resonance_seed_localize.ml).                   *)
(*                                                                           *)
(* This file has the lemmas; the theorem RH_RESONANCE_DIGITS stands in       *)
(* RH/rh_resonance_pulse.ml (it cites RH_RESONANCE_REALIZATION_PRICED,       *)
(* which stands there).                                                      *)
(*                                                                           *)
(* Encoding (K = Q; RH/rh_resonance_contract.ml,                             *)
(* RH/rh_resonance_seed_defs.ml,                                             *)
(* RH/rh_resonance_integration_realization.ml,                               *)
(* RH/rh_resonance_construct_spec.ml,                                        *)
(* RH/rh_resonance_propagate_low_spec.ml,                                    *)
(* RH/rh_reflection_mirror_spec.ml).                                         *)
(* - RH_RESONANCE_DIGITS has no hypotheses for the results it rests on:      *)
(*   they are cited as theorems. RH_RESONANCE_REALIZATION_PRICED cites       *)
(*   pulse saturation, RH_RESONANCE_PULSE_SATURATION                         *)
(*   (RH/rh_resonance_secant_proof.ml), and the mirror bound,                *)
(*   RH_REFLECTION_MIRROR_MIRROR_BOUND. RH_RESONANCE_REALIZE cites the       *)
(*   construction, RH_RESONANCE_CONSTRUCT                                    *)
(*   (RH/rh_resonance_construct_pulse.ml), and RH_RESONANCE_DIGITS uses      *)
(*   RH_RESONANCE_REALIZE at (:A) (:int) (the births must control the cold   *)
(*   price H over the model kh:A ring of Q and the cold price Jq over the    *)
(*   integers modulo q). Where the two parts of low propagation, tag and     *)
(*   peel, are used, the proof of RH_RESONANCE_DIGITS_FULL_DIGIT cites the   *)
(*   theorems RH_RESONANCE_LOW_TAG and RH_RESONANCE_LOW_PEEL                 *)
(*   (RH/rh_resonance_propagate_low.ml, which this file also needs) at the   *)
(*   types K, B of the tag tests of the full digits.                         *)
(* - The digit prime q has rh_digit_prime q (explicit, as the conditions on  *)
(*   the cold prices: H over kh, Jq over the integers modulo q); q >= 10^6   *)
(*   is 1000000 <= q. sa, H, Jq are universally quantified.                  *)
(* - In rh_resonance_can_low_digit the index set of the low signals is a     *)
(*   set J:idx->bool; the low signals (one per lane l < n) are indexed by    *)
(*   idx codes of the lanes in the proof.                                    *)
(* - Lemmas: RH_RESONANCE_DIGITS_FULL_DIGIT (a priced realization gives a    *)
(*   full digit, rh_full_digit, at a low digit) and _RAW_SEED (a raw seed,   *)
(*   rh_resonance_is_raw_seed, at a digit that is not low); for them         *)
(*   RH_RESONANCE_DIGITS_LABELS, the lemmas on the low signals of the lanes  *)
(*   _LOW, _LOWS_VIEW, _LOWS_CHARGE, _LOWS_OK, the reindexing lemmas         *)
(*   _REINDEX_VIEW, _REINDEX_CHARGE, _REINDEX_OK, _REINDEX_GOOD, _REINDEX    *)
(*   (from the lanes to idx codes), and the helpers                          *)
(*   RH_RESONANCE_DIGITS_WORD_EQ, _BUDGET_ARITH, _POW_BOUNDS, _SELECT.       *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_resonance_integration_realization.ml";;
needs "RH/rh_resonance_propagate_low_spec.ml";;
needs "RH/rh_resonance_contract.ml";;
needs "RH/rh_primes_band_ops.ml";;
needs "RH/rh_comparison_low_budget.ml";;
needs "RH/rh_comparison_charge.ml";;
needs "RH/rh_activation_transfer_momentum.ml";;
needs "RH/rh_resonance_seed_extract.ml";;
needs "RH/rh_resonance_propagate_low.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_RESONANCE_DIGITS_LABELS = prove
 (`!q (p:num#real) n Tv f setup g (kty:K->bool) (lty:L->bool).
        rh_resonance_realization q p n Tv f setup g kty lty
        ==> rh_birth_state Tv /\
            (!e. e IN rh_view_carrier Tv ==> f e IN rh_resonance_labels q n)`,
  ASM_SMT_TAC[rh_resonance_realization; rh_birth_born;
    RH_RESONANCE_REALIZATION_BORN_MAPS; RH_RESONANCE_INITIAL_START_CARRIER]);;

let RH_RESONANCE_DIGITS_RAW_SEED = prove
 (`!q sa s (p:num#real) j Fp n Tv f setup g (kh:A ring)
    (H:plane_price)
    (Jq:plane_price_int) (kty:K->bool) (bty:B->bool).
        rh_digit_prime q /\ rh_resonance_params q p /\ rh_primes_scale q sa s /\
        j IN rh_digit s /\ rh_resonance_tuned q s p j /\ ~rh_digit_low s j /\
        rh_aperture_profile (rh_profile_fun Fp) /\
        rh_resonance_realization q p n Tv f setup g (:A) (:int) /\
        rh_resonance_realization_priced q p n Tv f setup g kh H Jq s j
        ==> rh_resonance_is_raw_seed q kh H Jq rh_resonance_exponent s j Fp Tv n
              (rh_resonance_realization_o p setup g) kty bty`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_DIGITS_LABELS) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [rh_resonance_realization_priced])
    THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC `{}:real^2->bool`)
    (MP_TAC o SPECL [`{}:real^2->bool`; `Fp:rh_profile`])) THEN
  ASM_SIMP_TAC[FINITE_EMPTY; RH_RESONANCE_REALIZATION_STAR_EMPTY;
               RH_RESONANCE_INITIAL_TOLL_EMPTY; REAL_MUL_RZERO; REAL_ADD_RID]
                 THEN
  REPEAT DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_resonance_realization])
    THEN
  ASM_REWRITE_TAC[rh_resonance_is_raw_seed; rh_resonance_is_seed_at] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[rh_resonance_realization_o; rh_resonance_realization_out;
                rh_resonance_lead] THEN
    ASM_SMT_TAC[RH_WIDTH_LE_MONO; rh_resonance_narrow;
      RH_RESONANCE_TUNED_RAW_WIDTH];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM rh_resonance_seed_bank_raw; rh_resonance_realization_o;
              rh_resonance_realization_out] THEN
  MATCH_MP_TAC RH_RESONANCE_FORK_FINAL_SEED THEN
  ASM_SMT_TAC[RH_RESONANCE_TUNED_RAW_BANK_WIDTH; RH_RESONANCE_TUNED_K_HIGH;
    RH_RESONANCE_TUNED_RAW_SIZE]);;

let RH_RESONANCE_DIGITS_WORD_EQ = prove
 (`!q n w w'.
        w IN rh_reflection_mirror_words q n /\
        w' IN rh_reflection_mirror_words q n
        ==> ((!i. i < n ==> rh_reflection_mirror_word_of n w i =
                            rh_reflection_mirror_word_of n w' i) <=> w = w')`,
  ASM_SMT_TAC[RH_REFLECTION_MIRROR_WORDS; RH_REFLECTION_MIRROR_WORD_CODE_INJ]);;

let RH_RESONANCE_DIGITS_LOW = prove
 (`!q sa s (p:num#real) n l.
        rh_digit_prime q /\ rh_primes_scale q sa s /\ rh_resonance_params q p
        ==> rh_low q (rh_resonance_labels q n) (rh_low_mk (\e. SND
          (rh_resonance_initial_input q n l e))
            (rh_resonance_initial_height q) (rh_resonance_params_kin p)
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
  ASM_SIMP_TAC[rh_low; rh_low_x; rh_low_h; rh_low_cell; rh_low_big_s; rh_low_s;
    rh_low_v; RH_RESONANCE_PARAMS_CELLS; RH_PRIMES_BAND_DIV;
    RH_RESONANCE_INITIAL_HEIGHT_POS; REAL_LT_IMP_LE;
    RH_RESONANCE_INITIAL_WIDTH_SND; RH_PRIMES_BAND_FUNDAMENTAL_DIV; REAL_LT_DIV;
    REAL_LT_MUL; REAL_OF_NUM_LT; ARITH] THEN
  ASM_SMT_TAC[RH_PRIMES_BAND_MEM_CARRIER_DIV; IN_REAL_INTERVAL;
    REAL_LE_LDIV_EQ]);;

let RH_RESONANCE_DIGITS_LOWS_VIEW = prove
 (`!q (p:num#real) s n (Tv:(real^2)view) (f:idx->idx).
        rh_digit_prime q /\
        (!e. e IN rh_view_carrier Tv ==> f e IN rh_resonance_labels q n)
        ==> rh_view_with_lows q Tv {l | l < n} (\l. rh_low_comap (rh_low_mk (\e.
          SND (rh_resonance_initial_input q n l e))
            (rh_resonance_initial_height q) (rh_resonance_params_kin p)
            (rh_primes_band_div (rh_primes_scale_l s)
               (&(rh_resonance_params_k p)))
            (&1 / &(rh_primes_scale_b s) / &(rh_resonance_params_k p))
            (&10 * &(rh_resonance_params_k p))) (f:idx->idx)) =
            rh_resonance_realization_star q n Tv f {(&10 *
              &(rh_resonance_params_k p)) % rh_axis}`,
  REPEAT STRIP_TAC THEN SIMP_TAC[RH_VIEW_EXT; RH_VIEW_REL_WITH_LOWS;
    FINITE_NUMSEG_LT; rh_resonance_realization_star; RH_VIEW_REL_SUP;
    RH_VIEW_REL_COMAP; rh_resonance_initial_extra; RH_VIEW_REL_COPIES;
    FINITE_SING] THEN
  REWRITE_TAC[RH_LOW_DEST_COMAP; RH_LOW_RES_COMAP; rh_low_dest; rh_low_res;
              rh_low_x; rh_low_v;
                IN_SING; IN_ELIM_THM] THEN
  ASM_SMT_TAC[RH_VIEW_REL_IN; RH_RESONANCE_INITIAL_RES_SND; rh_resonance_labels;
    RH_RESONANCE_DIGITS_WORD_EQ; TR_BASIC_IXPROD_FST_SND]);;

let RH_RESONANCE_DIGITS_LOWS_CHARGE = prove
 (`!q sa s (p:num#real) n (f:idx->idx).
        rh_digit_prime q /\ rh_primes_scale q sa s /\ rh_resonance_params q p
        ==> rh_charge q {l | l < n} (\l. rh_low_comap (rh_low_mk (\e. SND
          (rh_resonance_initial_input q n l e))
            (rh_resonance_initial_height q) (rh_resonance_params_kin p)
            (rh_primes_band_div (rh_primes_scale_l s)
               (&(rh_resonance_params_k p)))
            (&1 / &(rh_primes_scale_b s) / &(rh_resonance_params_k p))
            (&10 * &(rh_resonance_params_k p))) (f:idx->idx)) =
            &n * rh_resonance_initial_toll q p {(&10 * &(rh_resonance_params_k
              p)) % rh_axis}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_charge; RH_LOW_CHARGE_COMAP] THEN
  TRANS_TAC EQ_TRANS
   `sum {l | l < n} (\l:num. rh_resonance_initial_toll q p {(&10 *
     &(rh_resonance_params_k p)) % rh_axis})` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `l:num` THEN
    REWRITE_TAC[] THEN
    MP_TAC(SPEC_ALL RH_RESONANCE_DIGITS_LOW) THEN
    ASM_SMT_TAC[RH_LOW_CHARGE_EQ; rh_resonance_initial_toll; rh_low_dest;
      rh_low_cell; rh_low_v;
      rh_cell_seg];
    SIMP_TAC[SUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT]]);;

let RH_RESONANCE_DIGITS_BUDGET_ARITH = prove
 (`!B M h. &2 <= B /\ &0 <= h /\ h <= B /\ &0 <= M
           ==> (&1 + h) / (&1 / B / M) * &2 <= M * B pow 10`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `M = &0` THENL
   [ASM_REWRITE_TAC[real_div; REAL_INV_0; REAL_MUL_RZERO; REAL_MUL_LZERO;
                    REAL_LE_REFL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[real_div; REAL_MUL_LID; REAL_INV_MUL; REAL_INV_INV] THEN
  SUBGOAL_THEN `(&1 + h) * B * &2 <= B pow 10` MP_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `(B * B) * B * B` THEN CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_LE_MUL2];
      SUBGOAL_THEN `(B * B) * B * B = B pow 4` SUBST1_TAC THENL
       [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_POW_MONO THEN CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC; ARITH_TAC]];
    ASM_SMT_TAC[REAL_LE_LMUL]]);;

let RH_RESONANCE_DIGITS_POW_BOUNDS = prove
 (`!M. &2 <= M
       ==> &1 <= M pow rh_resonance_exponent /\
           &10 * M <= M pow rh_resonance_exponent /\
           M * M <= M pow rh_resonance_exponent /\
           M pow 100 <= M pow rh_resonance_exponent`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[rh_resonance_exponent] THEN
  SUBGOAL_THEN `&1 <= M` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_POW_LE_1; REAL_POW_MONO; ARITH] THEN CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `M pow 5` THEN
    ASM_SIMP_TAC[REAL_POW_MONO; ARITH] THEN
    SUBGOAL_THEN `M pow 5 = M * M pow 4` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_POW_ADD; ARITH_RULE `5 = 1 + 4`; REAL_POW_1];
      ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SMT_TAC[REAL_POW_LE2];
    TRANS_TAC REAL_LE_TRANS `M pow 2` THEN
    ASM_SIMP_TAC[REAL_POW_MONO; ARITH; REAL_POW_2; REAL_LE_REFL]]);;

let RH_RESONANCE_DIGITS_LOWS_OK = prove
 (`!q sa s (p:num#real) j n.
        rh_digit_prime q /\ rh_primes_scale q sa s /\ rh_resonance_params q p /\
        rh_resonance_tuned q s p j /\ rh_digit_low s j
        ==> rh_low_ok (rh_resonance_initial_start q p n) n {l | l < n}
              (\l. (rh_low_mk (\e. SND (rh_resonance_initial_input q n l e))
            (rh_resonance_initial_height q) (rh_resonance_params_kin p)
            (rh_primes_band_div (rh_primes_scale_l s)
               (&(rh_resonance_params_k p)))
            (&1 / &(rh_primes_scale_b s) / &(rh_resonance_params_k p))
            (&10 * &(rh_resonance_params_k p))))
              (&(rh_primes_scale_m s) * &(rh_primes_scale_b s) pow 10)
              (&(rh_primes_scale_m s) pow rh_resonance_exponent)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `rh_resonance_params_k p = rh_primes_scale_m s` ASSUME_TAC THENL
   [ASM_MESON_TAC[RH_RESONANCE_TUNED_K_LOW]; ALL_TAC] THEN
  SUBGOAL_THEN `&2 <= &(rh_primes_scale_m s) /\ &2 <= &(rh_primes_scale_b s) /\
                &(rh_primes_scale_b s) <= &(rh_primes_scale_m s)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_PRIMES_SCALE_B_LE_M; rh_primes_scale];
    ALL_TAC] THEN
  MP_TAC(SPEC `&(rh_primes_scale_m s)` RH_RESONANCE_DIGITS_POW_BOUNDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  REWRITE_TAC[rh_low_ok; rh_low_x; rh_low_cell; rh_low_big_s;
    rh_low_s; rh_low_v; FINITE_NUMSEG_LT; IN_ELIM_THM;
              CARD_NUMSEG_LT] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(SPEC_ALL RH_RESONANCE_INITIAL_HELD_INPUT) THEN
    ASM_SMT_TAC[rh_resonance_held; RH_VIEW_HOLDS_ON_MAP];
    MP_TAC(ISPEC `{l:num | l < n}` SUM_BOUND) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `l:num` THEN
    MP_TAC(SPEC_ALL RH_RESONANCE_DIGITS_LOW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RH_LOW_BUDGET_LE) THEN
    REWRITE_TAC[rh_low_h; rh_low_s] THEN
    ASM_SMT_TAC[RH_RESONANCE_DIGITS_BUDGET_ARITH;
      RH_RESONANCE_INITIAL_HEIGHT_POS; rh_resonance_tuned];
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_POS];
    ASM_REWRITE_TAC[];
    X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[real_div; REAL_MUL_LID; REAL_INV_MUL; REAL_INV_INV] THEN
    TRANS_TAC REAL_LE_TRANS `&(rh_primes_scale_m s) * &(rh_primes_scale_m s)`
      THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
    ASM_SMT_TAC[rh_primes_scale; rh_primes_regular_l; RH_PRIMES_BAND_CARD_DIV;
      REAL_OF_NUM_POW]]);;

let RH_RESONANCE_DIGITS_FULL_DIGIT = prove
 (`!q sa s (p:num#real) j Fp n Tv f setup g (kh:A ring)
    (H:plane_price)
    (Jq:plane_price_int) (kty:K->bool) (bty:B->bool).
        rh_digit_prime q /\ rh_resonance_params q p /\ rh_primes_scale q sa s /\
        j IN rh_digit s /\ rh_resonance_tuned q s p j /\ rh_digit_low s j /\
        rh_aperture_profile (rh_profile_fun Fp) /\
        rh_resonance_realization q p n Tv f setup g (:A) (:int) /\
        rh_resonance_realization_priced q p n Tv f setup g kh H Jq s j
        ==> rh_full_digit q kh H Jq rh_resonance_exponent s j Fp Tv
              {l | l < n} (\l. rh_low_comap (rh_low_mk (\e. SND
                (rh_resonance_initial_input q n l e))
            (rh_resonance_initial_height q) (rh_resonance_params_kin p)
            (rh_primes_band_div (rh_primes_scale_l s)
               (&(rh_resonance_params_k p)))
            (&1 / &(rh_primes_scale_b s) / &(rh_resonance_params_k p))
            (&10 * &(rh_resonance_params_k p))) (f:idx->idx)) n
              (rh_resonance_realization_o p setup g) (\l e.
                rh_digit_prime_quot_pow q j 1 (rh_resonance_params_k p) *
                 rh_resonance_full (rh_resonance_realization_out p setup g) l e)
                   kty bty`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_DIGITS_LABELS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_RESONANCE_REALIZATION_PULSE) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [rh_resonance_realization_priced])
    THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (MP_TAC o SPEC `{(&10 * &(rh_resonance_params_k p)) % rh_axis}`)
    (MP_TAC o SPECL [`{(&10 * &(rh_resonance_params_k p)) % rh_axis}`;
      `Fp:rh_profile`])) THEN
  ASM_REWRITE_TAC[FINITE_SING] THEN REPEAT DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_resonance_realization])
    THEN
  SUBGOAL_THEN
   `!l. l < n ==> rh_low q (rh_view_carrier (Tv:(real^2)view)) (rh_low_comap
     (rh_low_mk (\e. SND (rh_resonance_initial_input q n l e))
            (rh_resonance_initial_height q) (rh_resonance_params_kin p)
            (rh_primes_band_div (rh_primes_scale_l s)
               (&(rh_resonance_params_k p)))
            (&1 / &(rh_primes_scale_b s) / &(rh_resonance_params_k p))
            (&10 * &(rh_resonance_params_k p))) f)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_LOW_COMAP THEN
    EXISTS_TAC `rh_resonance_labels q n` THEN
    ASM_SIMP_TAC[RH_RESONANCE_DIGITS_LOW];
    ALL_TAC] THEN
  ASM_SIMP_TAC[rh_full_digit; RH_RESONANCE_DIGITS_LOWS_VIEW;
    RH_RESONANCE_DIGITS_LOWS_CHARGE]
    THEN
  REPEAT CONJ_TAC THENL
   [(* low *)
    MATCH_MP_TAC RH_LOW_OK_PULL THEN
    EXISTS_TAC `rh_resonance_initial_start q p n` THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RH_RESONANCE_DIGITS_LOWS_OK];
      MATCH_MP_TAC RH_VIEW_LE_TRANS THEN
      ASM_SMT_TAC[RH_VIEW_COMAP_MONO; RH_VIEW_LE_CENTER; rh_birth_born;
        rh_birth_hom]];
    (* height *)
    ASM_SMT_TAC[RH_RESONANCE_FULL_APPLY; RH_RESONANCE_TUNED_LOW_WIDTH;
      rh_resonance_narrow; rh_resonance_realization_out];
    (* tag *)
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC RH_RESONANCE_LOW_TAG THEN
    MAP_EVERY EXISTS_TAC
      [`q:num`; `sa:num#real`; `p:num#real`; `Tv:(real^2)view`; `n:num`;
       `setup:(int#int)rh_resonance_setup`; `(\l. rh_low_comap (rh_low_mk
         (\e. SND (rh_resonance_initial_input q n l e))
            (rh_resonance_initial_height q) (rh_resonance_params_kin p)
            (rh_primes_band_div (rh_primes_scale_l s)
               (&(rh_resonance_params_k p)))
            (&1 / &(rh_primes_scale_b s) / &(rh_resonance_params_k p))
            (&10 * &(rh_resonance_params_k p))) (f:idx->idx))`;
       `k:K ring`; `A:B ring`; `alg:K->B`; `l:real`] THEN
    ASM_SMT_TAC[RH_RESONANCE_TUNED_K_LOW; RH_RESONANCE_TUNED_B_LOW;
      RH_LOW_X_COMAP; rh_low_x; RH_RESONANCE_FULL_APPLY; RH_LOW_V_COMAP;
      rh_low_v; RH_LOW_BIG_S_COMAP; rh_low_big_s; RH_RESONANCE_PARAMS_K_POS;
      RH_PRIMES_BAND_MEM_CARRIER_DIV; RH_MOMENTUM_OF_S];
    (* peel *)
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC RH_VIEW_KNOWS_WEAKEN THEN
    EXISTS_TAC `\P:real^2. max (P$1) (&0)` THEN CONJ_TAC THENL
     [ALL_TAC; ASM_SMT_TAC[rh_aperture_profile]] THEN
    REWRITE_TAC[rh_resonance_realization_o] THEN
    MP_TAC(SPEC_ALL RH_RESONANCE_DIGITS_LOWS_VIEW) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RH_RESONANCE_LOW_PEEL THEN
    MAP_EVERY EXISTS_TAC
     [`p:num#real`; `setup:(int#int)rh_resonance_setup`] THEN
    ASM_REWRITE_TAC[RH_LOW_V_COMAP; rh_low_v] THEN CONJ_TAC THENL
     [X_GEN_TAC `l:num` THEN DISCH_TAC THEN
      EXISTS_TAC `rh_digit_prime_rep_one q` THEN
      REWRITE_TAC[rh_low_res; RH_LOW_X_COMAP; rh_low_x;
        RH_RESONANCE_FULL_APPLY; RH_RESONANCE_LEAD_APPLY] THEN
      ASM_SMT_TAC[RH_RESONANCE_INITIAL_RESIDUAL];
      REWRITE_TAC[rh_digit_prime_alpha] THEN
      MATCH_MP_TAC RH_DIGIT_PRIME_QUOT_POW_MUL THEN
      RULE_ASSUM_TAC(REWRITE_RULE[rh_digit; IN_ELIM_THM]) THEN
      ASM_SMT_TAC[RH_RESONANCE_TUNED_K_LOW]]]);;

let RH_RESONANCE_DIGITS_REINDEX_VIEW = prove
 (`!q (V:(real^2)view) (J:I->bool) (lows:I->rh_low) (f:I->idx) lows'.
        FINITE J /\ (!i. i IN J ==> lows' (f i) = lows i)
        ==> rh_view_with_lows q V (IMAGE f J) lows' =
            rh_view_with_lows q V J lows`,
  ASM_SIMP_TAC[RH_VIEW_EXT; RH_VIEW_REL_WITH_LOWS; FINITE_IMAGE; IMP_CONJ;
    FORALL_IN_IMAGE]);;

let RH_RESONANCE_DIGITS_REINDEX_CHARGE = prove
 (`!q (J:I->bool) (lows:I->rh_low) (f:I->idx) lows'.
        (!x y. x IN J /\ y IN J /\ f x = f y ==> x = y) /\
        (!i. i IN J ==> lows' (f i) = lows i)
        ==> rh_charge q (IMAGE f J) lows' = rh_charge q J lows`,
  ASM_SMT_TAC[rh_charge; SUM_IMAGE; SUM_EQ; o_THM]);;

let RH_RESONANCE_DIGITS_REINDEX_OK = prove
 (`!(V:(real^2)view) n (J:I->bool) (lows:I->rh_low) (f:I->idx) lows' M B.
        (!x y. x IN J /\ y IN J /\ f x = f y ==> x = y) /\
        (!i. i IN J ==> lows' (f i) = lows i) /\
        rh_low_ok V n J lows M B
        ==> rh_low_ok V n (IMAGE f J) lows' M B`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_low_ok] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN CONJ_TAC THENL
   [W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand) SUM_IMAGE (lhand w))) THEN
    ASM_SMT_TAC[SUM_EQ; o_THM];
    ASM_SMT_TAC[CARD_IMAGE_INJ]]);;

let RH_RESONANCE_DIGITS_REINDEX_GOOD = prove
 (`!s (k:K ring) (spec:num->B->momentum->bool) red ph l (V:(real^2)view)
    (J:I->bool) (lows:I->rh_low) (f:I->idx) lows'.
        (!i. i IN J ==> lows' (f i) = lows i)
        ==> (rh_tag_test_good s k spec red ph l V (IMAGE f J) lows' <=>
             rh_tag_test_good s k spec red ph l V J lows)`,
  ASM_SIMP_TAC[rh_tag_test_good; IMP_CONJ; RIGHT_FORALL_IMP_THM;
    FORALL_IN_IMAGE]);;

let RH_RESONANCE_DIGITS_REINDEX = prove
 (`!q (kh:A ring) H Jq C s j Fp (V:(real^2)view) (J:I->bool) (lows:I->rh_low)
    n ob z (kty:K->bool) (bty:B->bool) (f:I->idx) lows'.
        (!x y. x IN J /\ y IN J /\ f x = f y ==> x = y) /\
        (!i. i IN J ==> lows' (f i) = lows i) /\
        rh_full_digit q kh H Jq C s j Fp V J lows n ob z kty bty
        ==> rh_full_digit q kh H Jq C s j Fp V (IMAGE f J) lows' n ob z kty
          bty`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[rh_full_digit] THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (J:I->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_low_ok]; ALL_TAC] THEN
  SUBGOAL_THEN `rh_charge q (IMAGE (f:I->idx) J) lows' = rh_charge q J lows`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RH_RESONANCE_DIGITS_REINDEX_CHARGE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_RESONANCE_DIGITS_REINDEX_VIEW;
               RH_RESONANCE_DIGITS_REINDEX_GOOD] THEN
  ASM_SMT_TAC[RH_RESONANCE_DIGITS_REINDEX_OK]);;

let RH_RESONANCE_DIGITS_SELECT = prove
 (`!i. (@l. Ixn i = Ixn l) = i`,
  ASM_SMT_TAC[]);;
