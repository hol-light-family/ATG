(* ========================================================================= *)
(* THE GLOBAL ESTIMATE: for all large rates a regular snapshot is ready and  *)
(* balanced (the fees, the margin, the solvency from the Mertens estimate    *)
(* over the resonance range of primes), and therefore a source of            *)
(* comparison records together with a calibration gives the spectral bound   *)
(* of the input:                                                             *)
(*     BEAL_SB_BOUND: beal_sb_source k s C /\ beal_cal_calibrated k s C      *)
(*                    ==> beal_spectral_input_bound k s.                     *)
(* Beal/beal_spectral_bound_inequality.ml applies it to the cold price of a  *)
(* pricing system (beal_sb_source by BEAL_SB_SOURCE_OF_LAWS of               *)
(* Beal/beal_spectral_bound_warm_comparisons.ml, beal_cal_calibrated by      *)
(* BEAL_CAL_CALIBRATE of Beal/beal_calibration_calibrate.ml) and obtains     *)
(* beal_spectral_inequality.                                                 *)
(*                                                                           *)
(* The statements BEAL_SB_EVENTUALLY_... hold for all large rates.           *)
(*   BEAL_SB_EVENTUALLY_READY      a regular snapshot is ready               *)
(*   BEAL_SB_EVENTUALLY_MARGIN     its margin is small                       *)
(*   beal_sb_range_of g            the logarithmic resonance range of        *)
(*                                 primes                                    *)
(*   BEAL_SB_EVENTUALLY_DISJOINT   the range avoids the small places         *)
(*   BEAL_SB_EVENTUALLY_CLEAR      the prime estimate, as                    *)
(*                                 beal_sb_echo_clear                        *)
(*   BEAL_SB_EVENTUALLY_SOLVENT    the solvency                              *)
(*   BEAL_SB_EVENTUALLY_BALANCED   a regular snapshot is balanced            *)
(*   BEAL_SB_BOUND                 the spectral bound                        *)
(*                                                                           *)
(* Encoding (that of Beal/beal_spectral_bound_total_cost.ml and              *)
(* Beal/beal_calibration_fee.ml).                                            *)
(* - For all large rates g is ?g0. !g. beal_rate_le g0 g ==> .. (the form    *)
(*   of Beal/beal_rate.ml: BEAL_RATE_EVENTUALLY_AND, BEAL_RATE_BIG_R,        *)
(*   BEAL_RATE_BIG_N, BEAL_RATE_BOTH, BEAL_RATE_SMALL; it is eventually ..   *)
(*   beal_rate_at_top by BEAL_RATE_EVENTUALLY_AT_TOP). Under it the          *)
(*   quantifier over the states is !q A st e with FINITE A (and ~(A = {})    *)
(*   in BEAL_SB_EVENTUALLY_MARGIN, _EVENTUALLY_SOLVENT,                      *)
(*   _EVENTUALLY_BALANCED) and beal_cal_state k s q A st, as in              *)
(*   BEAL_CAL_STATE_EVENTUALLY_FEE.                                          *)
(* - The powers of the rate are beal_rate_r g (&500000),                     *)
(*   beal_rate_r g (-- &150000); a membership in a closed interval is two    *)
(*   inequalities.                                                           *)
(* - The prime estimate is not a hypothesis: it is the theorem               *)
(*   BEAL_PE_RESULT of Beal/beal_prime_estimate_main.ml, and                 *)
(*   BEAL_SB_EVENTUALLY_CLEAR cites its consequence                          *)
(*   BEAL_PE_RESULT_CLEAR_RATE of that file. That the field is a Galois      *)
(*   extension of the rationals is                                           *)
(*   galois_extension (subfield_generated k {},k) I. beal_sb_source k s C    *)
(*   and beal_cal_calibrated k s C quantify over the finite sets of idx in   *)
(*   the same form.                                                          *)
(* - BEAL_SB_EVENTUALLY_READY, _EVENTUALLY_DISJOINT, _EVENTUALLY_BALANCED    *)
(*   have the validity beal_sb_scene k s z of the scene as a hypothesis.     *)
(* - BEAL_SB_EVENTUALLY_CLEAR is BEAL_PE_RESULT_CLEAR_RATE in the terms      *)
(*   beal_sb_echo_clear, beal_sb_echo_primes of                              *)
(*   Beal/beal_spectral_bound_prime_errors.ml.                               *)
(* Inputs: Beal/beal_spectral_bound_comparison.ml (beal_sb_source,           *)
(* beal_sb_ready), Beal/beal_spectral_bound_total_cost.ml                    *)
(* (beal_sb_balanced, beal_sb_settled, BEAL_SB_SETTLED_BOUND,                *)
(* beal_sb_margin, beal_sb_backlog), Beal/beal_calibration_fee.ml            *)
(* (BEAL_CAL_STATE_EVENTUALLY_OLD_FEE, _EVENTUALLY_FEE),                     *)
(* Beal/beal_rate_tactic.ml (the acceptance tests BEAL_RATES_USE_GE_...:     *)
(* every goal on rates of this file is a proved statement there),            *)
(* Beal/beal_prime_estimate_main.ml (BEAL_PE_RESULT_CLEAR_RATE).             *)
(* Proofs. Each goal on rates is closed by its acceptance test               *)
(* BEAL_RATES_USE_GE_... of Beal/beal_rate_tactic.ml (proved there by        *)
(* BEAL_RATES_TAC). Statements for all large rates are joined by the helper  *)
(* rule beal_sb_rate_conj (the n-fold BEAL_RATE_EVENTUALLY_AND).             *)
(* BEAL_SB_EVENTUALLY_READY: BEAL_RATE_BIG_R at beal_sb_scene_u z,           *)
(* beal_sb_scene_low z, &2 / beal_band_lo (..); BEAL_RATES_USE_GE_27,        *)
(* _GE_31, _GE_32, _GE_34, _GE_35 with BEAL_CAL_STATE_REGULAR_D_BOUNDS,      *)
(* _REGULAR_TOP, _REGULAR_Q_LO, _REGULAR_LEN. BEAL_SB_EVENTUALLY_MARGIN:     *)
(* BEAL_RATE_BIG_N at the number of letters and at the degree;               *)
(* BEAL_RATES_USE_GE_44_A, _GE_44_B. BEAL_SB_EVENTUALLY_DISJOINT: a bound    *)
(* of log of the residue primes of the small places                          *)
(* (UPPER_BOUND_FINITE_SET_REAL), BEAL_RATE_BIG_R, BEAL_RATES_USE_GE_56.     *)
(* BEAL_SB_EVENTUALLY_SOLVENT: BEAL_SB_ECHO_CLEAR_SUM_DEPTH                  *)
(* (BEAL_RATES_USE_GE_73), _GE_77, BEAL_CAL_STATE_REGULAR_SUM_REBATE         *)
(* (BEAL_RATES_USE_GE_78_A, _GE_78_B).                                       *)
(* BEAL_SB_EVENTUALLY_BALANCED: BEAL_CAL_STATE_EVENTUALLY_OLD_FEE            *)
(* (BEAL_RATES_USE_GE_94), _EVENTUALLY_FEE (_GE_95), _GE_96,                 *)
(* P = beal_sb_range_of g. BEAL_SB_BOUND: BEAL_SB_BOUND_IFF; REALLIM_LBOUND  *)
(* along beal_rate_at_top with BEAL_RATE_TENDSTO_ZERO at -500; the           *)
(* calibration at the scene that beal_sb_source k s C gives; a rate g above  *)
(* the four thresholds; BEAL_RATES_USE_GE_116; BEAL_SB_SETTLED_BOUND.        *)
(* Arithmetic priority: real. Natural-number binders (q, m) annotated.       *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_spectral_bound_comparison.ml";;
needs "Beal/beal_spectral_bound_total_cost.ml";;
needs "Beal/beal_calibration_fee.ml";;
needs "Beal/beal_rate_tactic.ml";;
needs "Beal/beal_prime_estimate_main.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* For all large rates a regular snapshot is ready, its margin is small, and *)
(* the resonance range of primes avoids the small places.                    *)
(* ------------------------------------------------------------------------- *)

let BEAL_SB_EVENTUALLY_READY = prove
 (`!k emb s z.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_sb_scene k s z
        ==> ?g0. !g. beal_rate_le g0 g
              ==> !(q:num) A st e.
                    FINITE A /\ beal_cal_state k s q A st /\
                    beal_cal_state_regular k s q A st g e
                    ==> !m:num.
                          0 < m /\ beal_sb_scene_m z divides m
                          ==> beal_sb_ready s q A z st m
                                (beal_rate_r g (&500000))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\g. beal_sb_scene_u z <= beal_rate_r g (&1)`;
    `\g. beal_sb_scene_low z <= beal_rate_r g (&1) /\
         &2 / beal_band_lo (beal_spectral_input_band s) <=
         beal_rate_r g (&1)`] BEAL_RATE_EVENTUALLY_AND) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_RATE_BIG_R];
    ALL_TAC] THEN
  ASM_SMT_TAC[beal_sb_ready;
    BEAL_CAL_STATE_REGULAR_D_BOUNDS; BEAL_CAL_STATE_REGULAR_TOP;
    BEAL_CAL_STATE_REGULAR_Q_LO; BEAL_CAL_STATE_REGULAR_LEN;
    BEAL_RATES_USE_GE_27; BEAL_RATES_USE_GE_31; BEAL_RATES_USE_GE_32;
    BEAL_RATES_USE_GE_34]);;

let BEAL_SB_EVENTUALLY_MARGIN = prove
 (`!k emb s.
        beal_spectral_field k /\ beal_spectral_input k emb s
        ==> ?g0. !g. beal_rate_le g0 g
              ==> !(q:num) A st e.
                    FINITE A /\ ~(A = {}) /\ beal_cal_state k s q A st /\
                    beal_cal_state_regular k s q A st g e
                    ==> &0 <= beal_sb_margin k s A st g /\
                        beal_sb_margin k s A st g <=
                        beal_rate_r g (-- &150000)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\g. CARD (beal_cal_letter (beal_spectral_input_m s)) <= beal_rate_n g 1`;
    `\g. extension_degree (subfield_generated (k:complex ring) {},k) I <=
         beal_rate_n g 1`] BEAL_RATE_EVENTUALLY_AND) THEN
  ASM_SMT_TAC[BEAL_RATE_BIG_N; beal_sb_margin;
    BEAL_CAL_STATE_REGULAR_TOP; BEAL_CAL_STATE_REGULAR_ETA;
    BEAL_CAL_STATE_REGULAR_H_LE; BEAL_RATES_USE_GE_44_A; BEAL_RATES_USE_GE_44_B;
    BEAL_CAL_STATE_H_NONNEG]);;

(* The logarithmic resonance range *)
let beal_sb_range_of = new_definition
 `beal_sb_range_of (g:beal_rate) =
    beal_sb_echo_primes (beal_rate_r g (&48000)) (beal_rate_r g (&71000))`;;

let BEAL_SB_EVENTUALLY_DISJOINT = prove
 (`!k emb s z.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_sb_scene k s z
        ==> ?g0. !g. beal_rate_le g0 g
              ==> DISJOINT (beal_sb_scene_small z)
                           (beal_wsum_over_primes k (beal_sb_range_of g))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SB_SCENE_SMALL_FINITE) THEN
  FIRST_ASSUM(MP_TAC o SPEC
   `\v:complex->bool.
       log(&(tr_arith_fin_place_res_prime (k:complex ring) v))` o
   MATCH_MP UPPER_BOUND_FINITE_SET_REAL) THEN
  REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN
  MP_TAC(SPEC `b:real` BEAL_RATE_BIG_R) THEN
  MATCH_MP_TAC MONO_EXISTS THEN ASM_SMT_TAC[DISJOINT;
    BEAL_WSUM_MEM_OVER_PRIMES;
    beal_sb_range_of; BEAL_SB_ECHO_MEM_PRIMES; BEAL_RATES_USE_GE_56]);;

let BEAL_SB_EVENTUALLY_CLEAR = prove
 (`?g0. !g. beal_rate_le g0 g
          ==> beal_sb_echo_clear (beal_rate_r g (&48000))
                                 (beal_rate_r g (-- &1000000))`,
  MP_TAC BEAL_PE_RESULT_CLEAR_RATE THEN
  REWRITE_TAC[beal_sb_echo_clear; BEAL_SB_ECHO_PRIMES]);;

(* Helper rule (not a statement): from |- E1 /\ .. /\ En, each Ei of the     *)
(* form ?g0. !g. beal_rate_le g0 g ==> Pi g, the theorem                     *)
(* |- ?g0. !g. beal_rate_le g0 g ==> P1 g /\ .. /\ Pn g                      *)
let rec beal_sb_rate_conj th =
  if is_conj (concl th) then
    CONV_RULE (DEPTH_CONV BETA_CONV)
     (MATCH_MP BEAL_RATE_EVENTUALLY_AND
       (CONJ (CONJUNCT1 th) (beal_sb_rate_conj (CONJUNCT2 th))))
  else th;;

let BEAL_SB_EVENTUALLY_SOLVENT = prove
 (`!k emb s.
        beal_spectral_field k /\ beal_spectral_input k emb s
        ==> ?g0. !g. beal_rate_le g0 g
              ==> !(q:num) A st e.
                    FINITE A /\ ~(A = {}) /\ beal_cal_state k s q A st /\
                    beal_rate_r g (-- &1) <= e /\
                    beal_cal_state_regular k s q A st g e
                    ==> beal_sb_backlog s A st - e <=
                        sum (beal_sb_range_of g)
                            (\p. beal_cal_state_rebate s A st p -
                                 beal_sb_margin k s A st g *
                                 beal_sb_echo_depth
                                   (beal_spectral_input_band s) p)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `beal_band_len (beal_spectral_input_band s)`
    BEAL_RATE_BIG_R) THEN
  MAP_EVERY (fun t -> MP_TAC(SPEC t BEAL_RATE_BOTH))
   [`beal_band_width (beal_spectral_input_band s)`;
    `beal_band_hi (beal_spectral_input_band s)`;
    `beal_band_lo (beal_spectral_input_band s)`] THEN
  REWRITE_TAC[BEAL_BAND_WIDTH_POS; BEAL_BAND_HI_POS; BEAL_BAND_POS] THEN
  MP_TAC(SPEC_ALL BEAL_SB_EVENTUALLY_MARGIN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC BEAL_SB_EVENTUALLY_CLEAR THEN
  REWRITE_TAC[IMP_IMP; GSYM CONJ_ASSOC] THEN
  DISCH_THEN(MP_TAC o beal_sb_rate_conj) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `g0:beal_rate` THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `g:beal_rate` THEN
  DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`q:num`; `A:idx->bool`; `st:beal_cal_state`; `e:real`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`g:beal_rate`; `beal_band_width (beal_spectral_input_band s)`;
    `beal_cal_state_h A st`; `beal_sb_margin k s A st g`;
    `sum (beal_sb_echo_primes (beal_rate_r g (&48000))
                              (beal_rate_r g (&71000)))
         (\p. beal_sb_echo_depth (beal_spectral_input_band s) p)`;
    `beal_band_lo (beal_spectral_input_band s)`; `e:real`]
   BEAL_RATES_USE_GE_77) THEN
  ASM_SIMP_TAC[BEAL_CAL_STATE_REGULAR_H_LE; BEAL_SB_ECHO_CLEAR_SUM_DEPTH;
    BEAL_RATES_USE_GE_73] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:complex ring`; `emb:(complex->bool)->complex->real`; `s:beal_input`;
    `q:num`; `A:idx->bool`; `st:beal_cal_state`; `g:beal_rate`; `e:real`;
    `beal_rate_r g (&48000)`; `beal_rate_r g (&71000)`;
    `beal_rate_r g (-- &1000000)`] BEAL_CAL_STATE_REGULAR_SUM_REBATE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_RATES_USE_GE_78_A; BEAL_RATES_USE_GE_78_B];
    ALL_TAC] THEN
  SIMP_TAC[beal_sb_range_of; beal_sb_backlog; SUM_SUB;
    BEAL_SB_ECHO_PRIMES_FINITE; SUM_LMUL] THEN
  ASM_REAL_ARITH_TAC);;

let BEAL_SB_EVENTUALLY_BALANCED = prove
 (`!k emb s z.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        galois_extension (subfield_generated k {},k) I /\
        beal_sb_scene k s z
        ==> ?g0. !g. beal_rate_le g0 g
              ==> !(q:num) A st e.
                    FINITE A /\ ~(A = {}) /\ beal_cal_state k s q A st /\
                    beal_rate_r g (-- &1) <= e /\ e <= &1 /\
                    beal_cal_state_regular k s q A st g e
                    ==> beal_sb_balanced k s q A z st g e`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SB_SCENE_SMALL_FINITE) THEN
  SUBGOAL_THEN
   `?g0. !g. beal_rate_le g0 g
             ==> !v. v IN beal_sb_scene_small z
                     ==> abs(beal_sb_scene_change k s z v) <=
                         beal_rate_r g (&1)`
  MP_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC
     `\v:complex->bool. abs(beal_sb_scene_change k s z v)` o
     MATCH_MP UPPER_BOUND_FINITE_SET_REAL) THEN
    ASM_SMT_TAC[BEAL_RATE_BIG_R];
    ALL_TAC] THEN
  MP_TAC(SPEC `beal_sb_scene_low z` BEAL_RATE_BOTH) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[BEAL_SB_SCENE_LOW_POS]; ALL_TAC] THEN
  MAP_EVERY (fun th ->
    MP_TAC(SPEC_ALL th) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC])
   [BEAL_SB_EVENTUALLY_DISJOINT; BEAL_SB_EVENTUALLY_SOLVENT;
    BEAL_SB_EVENTUALLY_MARGIN; BEAL_CAL_STATE_EVENTUALLY_FEE;
    BEAL_CAL_STATE_EVENTUALLY_OLD_FEE] THEN
  REWRITE_TAC[IMP_IMP; GSYM CONJ_ASSOC] THEN
  DISCH_THEN(MP_TAC o beal_sb_rate_conj) THEN
  MATCH_MP_TAC MONO_EXISTS THEN ASM_SMT_TAC[BEAL_CAL_STATE_REGULAR_TOP;
    beal_sb_balanced; BEAL_RATES_USE_GE_94; BEAL_RATES_USE_GE_95;
    BEAL_RATES_USE_GE_96;
    beal_sb_range_of; BEAL_SB_ECHO_PRIMES_FINITE; BEAL_SB_ECHO_PRIMES_PRIME]);;

(* ------------------------------------------------------------------------- *)
(* The spectral bound from a source of comparison records and a calibration. *)
(* ------------------------------------------------------------------------- *)

let BEAL_SB_BOUND = prove
 (`!k emb s C.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        galois_extension (subfield_generated k {},k) I /\
        beal_sb_source k s C /\
        beal_cal_calibrated k s C
        ==> beal_spectral_input_bound k s`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  ASM_SIMP_TAC[BEAL_SB_BOUND_IFF] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `z:beal_sb_scene` STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [beal_sb_source]) THEN
  MATCH_MP_TAC(REAL_ARITH `!p. a <= b + p * &0 ==> a <= b`) THEN
  EXISTS_TAC `beal_sb_scene_penalty k s z` THEN
  MATCH_MP_TAC(ISPEC `beal_rate_at_top` REALLIM_LBOUND) THEN
  EXISTS_TAC `\r. beal_sb_target_r k s +
                  beal_sb_scene_penalty k s z * beal_rate_r r (-- &500)` THEN
  REWRITE_TAC[BEAL_RATE_AT_TOP_NONTRIVIAL] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REALLIM_ADD THEN ASM_SMT_TAC[REALLIM_CONST; REALLIM_LMUL;
     BEAL_RATE_TENDSTO_ZERO];
    ALL_TAC] THEN
  REWRITE_TAC[BEAL_RATE_EVENTUALLY_AT_TOP] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`beal_sb_scene_u z`; `beal_sb_scene_t z`] o
    GEN_REWRITE_RULE I [beal_cal_calibrated]) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_SB_SCENE_WIDTH_LT; BEAL_SB_SCENE_T_LT;
                  BEAL_SB_SCENE_FLAG_LT; BEAL_SB_SCENE_FLAG_ADD_LT];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`beal_sb_scene_small z`; `beal_sb_scene_m z`]) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_SB_SCENE_SMALL_FINITE; BEAL_SB_SCENE_SMALL_SUBSET;
                  BEAL_SB_SCENE_M_POS];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `r0:beal_rate` THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `r:beal_rate` THEN
  DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_SB_EVENTUALLY_BALANCED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_SB_EVENTUALLY_READY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPEC `beal_rate_r r (-- &500)` BEAL_RATE_SMALL) THEN
  REWRITE_TAC[BEAL_RATE_R_POS] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_exists o concl)) THEN
  REWRITE_TAC[IMP_IMP; GSYM CONJ_ASSOC] THEN
  DISCH_THEN(MP_TAC o beal_sb_rate_conj) THEN
  DISCH_THEN(X_CHOOSE_THEN `g:beal_rate` (MP_TAC o SPEC `g:beal_rate`)) THEN
  REWRITE_TAC[BEAL_RATE_LE_REFL] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `q:num` (X_CHOOSE_THEN `A:idx->bool`
     (X_CHOOSE_THEN `st:beal_cal_state` (X_CHOOSE_THEN `m:num`
        STRIP_ASSUME_TAC))))
   STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_STATE_GOOD_REGULAR) THEN
  SUBGOAL_THEN `beal_sb_ready s q A z st m (beal_rate_r g (&500000))`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?W. beal_sb_record k s q A z st m (beal_rate_r g (&500000)) C W`
   (X_CHOOSE_TAC
     `W:(complex->bool)->beal_env->((complex)beal_wp_cmd#real->num)->real`)
  THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `beal_sb_balanced k s q A z st g (beal_rate_r r (-- &500))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_RATES_USE_GE_116];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_SB_SETTLED_BOUND; beal_sb_settled]);;

type_invention_error := false;;
