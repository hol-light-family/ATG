(* ========================================================================= *)
(* The pulse theorem (low digits and high seeds), for every number field K.  *)
(* General version of RH/rh_resonance_pulse.ml (K = Q). The integer          *)
(* circuit construction (from the splitting theorem), the price lower bound  *)
(* (probe propagation, depth transfer and the probe rules) and their         *)
(* integration (with the mirror bound and low propagation) give low full     *)
(* digits and raw high seeds; one more geometric split localizes the seeds.  *)
(*                                                                           *)
(*   ERH_RESONANCE_REALIZATION_PRICED   the price estimates of a realization *)
(*   ERH_RESONANCE_DIGITS     low full digits and raw high seeds             *)
(*   ERH_RESONANCE_PULSE      the pulse theorem                              *)
(*                                                                           *)
(* Encoding: as in RH/erh_resonance_contract.ml. ERH_RESONANCE_PULSE         *)
(* states the pulse theorem itself (no constant names the proposition),      *)
(* under the binders (aty:A->bool) (kty:K->bool) (bty:B->bool). The          *)
(* statement does not name aty (the number fields are the rings kh:A ring);  *)
(* kty and bty stand for the types K, B of the fields and spectral algebras  *)
(* of the tag tests, as in erh_resonance_can_low_digit. The theorem holds    *)
(* for all types A, K and B. The splitting theorem is ERH_FAN_SPLITTING      *)
(* (RH/erh_reflection_fan_theorem.ml). The ingredients that do not depend    *)
(* on K are those of RH/rh_resonance_pulse.ml: the price lower bound is      *)
(* RH_RESONANCE_PULSE_SATURATION (proved in                                  *)
(* RH/rh_resonance_secant_proof.ml from RH_RESONANCE_DEPTH_TRANSFER,         *)
(* RH_RESONANCE_PROBE_PROPAGATION and RH_PROBES_RULEBOOK), and the mirror    *)
(* bound is RH_REFLECTION_MIRROR_MIRROR_BOUND.                               *)
(* ERH_RESONANCE_REALIZATION_PRICED and ERH_RESONANCE_DIGITS stand in this   *)
(* file, in front of the pulse theorem: the first cites the mirror bound     *)
(* RH_REFLECTION_MIRROR_MIRROR_BOUND (RH/rh_reflection_mirror_bound.ml,      *)
(* which the files of the integration do not load), the second cites the     *)
(* first. Their statements are described in the headers of                   *)
(* RH/erh_resonance_integration_realization.ml and                           *)
(* RH/erh_resonance_integration_digits.ml, where their lemmas are.           *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/erh_resonance_contract.ml";;
needs "RH/erh_resonance_integration_digits.ml";;
needs "RH/erh_resonance_construct_pulse.ml";;
needs "RH/erh_resonance_propagate_low.ml";;
needs "RH/rh_resonance_propagate_probe.ml";;
needs "RH/rh_resonance_tangent_transfer.ml";;
needs "RH/rh_resonance_secant_proof.ml";;
needs "RH/erh_resonance_seed_localize.ml";;
needs "RH/erh_reflection_fan_theorem.ml";;
needs "RH/rh_reflection_mirror_main.ml";;
needs "RH/rh_reflection_probes_main.ml";;
needs "RH/rh_read_cost_bounds.ml";;
needs "RH/rh_pressure_mask_theorem.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The price estimates of a realization and the digits.                      *)
(* ------------------------------------------------------------------------- *)

let ERH_RESONANCE_REALIZATION_PRICED = prove
 (`!(kh:A ring) Q sa s (p:num#real) j
    (H:plane_price)
    (Jq:plane_price_int).
        erh_digit_prime kh Q /\ rh_resonance_params (erh_digit_prime_q Q) p /\
        rh_primes_scale (erh_digit_prime_q Q) sa s /\ j IN rh_digit s /\
        erh_resonance_tuned kh Q s p j /\
        rh_cold_price kh H /\
        rh_cold_price (integer_mod_ring (erh_digit_prime_q Q)) Jq
        ==> ?N. !n. N <= n
                    ==> !Tv f setup g.
                          erh_resonance_realization kh Q p n Tv f setup g
                            (:A) (:int)
                          ==> erh_resonance_realization_priced kh Q p n Tv f
                                setup g H Jq s j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `prime (erh_digit_prime_q (Q:(A)erh_digit_prime_data)) /\ number_field (kh:A ring)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ERH_DIGIT_PRIME_PRIME_Q; ERH_DIGIT_PRIME_NUMBER_FIELD];
    ALL_TAC] THEN
  STRIP_ASSUME_TAC(MATCH_MP RH_COLD_PRICE_PRICE (ASSUME `rh_cold_price (integer_mod_ring
    (erh_digit_prime_q (Q:(A)erh_digit_prime_data))) (Jq:plane_price_int)`))
    THEN
  MP_TAC(SPECL [`(erh_digit_prime_q (Q:(A)erh_digit_prime_data))`; `Jq:plane_price_int`;
    `rh_resonance_params_t (p:num#real)`;
    `rh_resonance_params_k0sites (p:num#real)`;
    `rh_resonance_params_kinsites (p:num#real)`;
    `rh_resonance_params_ssites (p:num#real)`]
    RH_REFLECTION_MIRROR_MIRROR_BOUND) THEN
  ASM_SIMP_TAC[RH_RESONANCE_PARAMS_MIRROR_DATA] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN
  DISCH_TAC THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [erh_resonance_realization]) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[RH_RESONANCE_INITIAL_START_CARRIER] o
    MATCH_MP RH_RESONANCE_REALIZATION_BORN_MAPS) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_birth_born]) THEN
  SUBGOAL_THEN
   `&n / rh_resonance_params_b p pow 120 <=
    &n * (&rh_resonance_exponent / rh_digit_big_r s j)`
  ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `&n * inv(rh_resonance_params_b p)` THEN CONJ_TAC THENL
     [REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      REWRITE_TAC[REAL_POS] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
      ASM_SIMP_TAC[RH_RESONANCE_PARAMS_B_POS] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_POW_1] THEN
      ASM_SMT_TAC[REAL_POW_MONO; RH_RESONANCE_GEOMETRY_TACTIC_BOUNDS];
      ASM_SMT_TAC[REAL_LE_LMUL; ERH_RESONANCE_TUNED_ACCURACY]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!D. FINITE D
        ==> rh_view_carrier (rh_resonance_initial_extra (erh_digit_prime_q (Q:(A)erh_digit_prime_data)) n D) =
            rh_view_carrier (rh_resonance_initial_start (erh_digit_prime_q (Q:(A)erh_digit_prime_data)) (p:num#real) n) /\
            rh_view_carrier (rh_view_sup (rh_resonance_initial_extra (erh_digit_prime_q (Q:(A)erh_digit_prime_data)) n D)
                                         (rh_resonance_initial_reveal (erh_digit_prime_q (Q:(A)erh_digit_prime_data)) n)) =
            rh_view_carrier (rh_resonance_initial_start (erh_digit_prime_q (Q:(A)erh_digit_prime_data)) p n)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_RESONANCE_INITIAL_START_CARRIER; rh_resonance_initial_extra;
      rh_resonance_initial_reveal; RH_VIEW_REL_SUP; RH_VIEW_REL_COPIES; RH_VIEW_REL_COPY;
      INTER_IDEMPOT];
    ALL_TAC] THEN
  REWRITE_TAC[erh_resonance_realization_priced] THEN CONJ_TAC THENL
   [X_GEN_TAC `D:real^2->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`rh_resonance_initial_start (erh_digit_prime_q (Q:(A)erh_digit_prime_data)) (p:num#real) n`;
                   `Tv:(real^2)view`; `f:idx->idx`; `b:real`;
                   `&n / rh_resonance_params_b p pow 120`; `(:A)`; `(:int)`]
                  RH_BIRTH_NOMINAL_INTERVAL) THEN
    ASM_REWRITE_TAC[rh_birth_increment] THEN
    DISCH_THEN(MP_TAC o SPECL [`kh:A ring`; `H:plane_price`] o CONJUNCT1) THEN
    ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN
    MP_TAC(ISPECL [`rh_resonance_initial_start (erh_digit_prime_q (Q:(A)erh_digit_prime_data)) (p:num#real) n`;
                   `Tv:(real^2)view`; `rh_resonance_initial_extra (erh_digit_prime_q (Q:(A)erh_digit_prime_data)) n D`;
                   `f:idx->idx`; `b:real`;
                   `&n / rh_resonance_params_b p pow 120`; `(:A)`; `(:int)`]
                  RH_BIRTH_NOMINAL_INTERVAL_MORE) THEN
    ASM_SIMP_TAC[rh_birth_increment] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`integer_mod_ring (erh_digit_prime_q (Q:(A)erh_digit_prime_data))`; `Jq:plane_price_int`] o
     CONJUNCT2) THEN
    ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN
    MP_TAC(ISPECL [`(erh_digit_prime_q (Q:(A)erh_digit_prime_data))`; `p:num#real`; `n:num`; `D:real^2->bool`;
                   `kh:A ring`; `H:plane_price`;
                   `integer_mod_ring (erh_digit_prime_q (Q:(A)erh_digit_prime_data))`;
                   `Jq:plane_price_int`] RH_RESONANCE_REALIZATION_COST_EXTRA) THEN
    ASM_REWRITE_TAC[rh_resonance_realization_star] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP ERH_RESONANCE_REALIZATION_REDUCED_PULSE o
    CONJ (ASSUME `erh_digit_prime (kh:A ring) Q`) o
    CONJ (ASSUME `FINITE (D:real^2->bool)`)) THEN
  MP_TAC(ISPECL [`(erh_digit_prime_q (Q:(A)erh_digit_prime_data))`; `p:num#real`; `n:num`; `Tv:(real^2)view`;
                 `f:idx->idx`; `D:real^2->bool`]
                RH_RESONANCE_REALIZATION_STAR_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`(erh_digit_prime_q (Q:(A)erh_digit_prime_data))`; `p:num#real`; `rh_digit_tau s j`; `n:num`;
    `rh_resonance_realization_star (erh_digit_prime_q (Q:(A)erh_digit_prime_data)) n Tv f D`;
    `erh_resonance_realization_reduced (Q:(A)erh_digit_prime_data) setup`;
    `rh_resonance_sig_map (erh_digit_prime_res (Q:(A)erh_digit_prime_data))
       (erh_resonance_realization_o (kh:A ring) p setup g)`; `Jq:plane_price_int`; `Fp:rh_profile`]
    RH_RESONANCE_PULSE_SATURATION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `erh_resonance_tuned (kh:A ring) Q s p j` THEN
      SIMP_TAC[erh_resonance_tuned];
      ASM_SIMP_TAC[ERH_RESONANCE_TUNED_TAU];
      ASM_SIMP_TAC[RH_DIGIT_TAU_LE_ONE];
      ASM_SMT_TAC[rh_birth_state];
      ASM_SMT_TAC[rh_birth_state];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[rh_resonance_setup_mirror_budget] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP ERH_RESONANCE_REALIZATION_COPY_B
      (CONJ (ASSUME `erh_digit_prime (kh:A ring) Q`) th)]) THEN
    SUBGOAL_THEN
     `rh_view_sup (rh_resonance_realization_star (erh_digit_prime_q (Q:(A)erh_digit_prime_data)) n Tv f D)
        (rh_view_comap (rh_view_carrier Tv)
           (rh_resonance_initial_reveal (erh_digit_prime_q (Q:(A)erh_digit_prime_data)) n) f) =
      rh_view_sup Tv
        (rh_view_comap (rh_view_carrier Tv)
           (rh_view_sup (rh_resonance_initial_extra (erh_digit_prime_q (Q:(A)erh_digit_prime_data)) n D)
                        (rh_resonance_initial_reveal (erh_digit_prime_q (Q:(A)erh_digit_prime_data)) n)) f)`
    SUBST1_TAC THENL
     [REWRITE_TAC[rh_resonance_realization_star; RH_VIEW_COMAP_SUP;
                  RH_RESONANCE_REALIZATION_SUP_ASSOC];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`rh_resonance_initial_start (erh_digit_prime_q (Q:(A)erh_digit_prime_data)) (p:num#real) n`;
                   `Tv:(real^2)view`;
                   `rh_view_sup (rh_resonance_initial_extra (erh_digit_prime_q (Q:(A)erh_digit_prime_data)) n D)
                                (rh_resonance_initial_reveal (erh_digit_prime_q (Q:(A)erh_digit_prime_data)) n)`;
                   `f:idx->idx`; `b:real`;
                   `&n / rh_resonance_params_b p pow 120`; `(:A)`; `(:int)`]
                  RH_BIRTH_NOMINAL_INTERVAL_MORE) THEN
    ASM_SIMP_TAC[rh_birth_increment] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`integer_mod_ring (erh_digit_prime_q (Q:(A)erh_digit_prime_data))`; `Jq:plane_price_int`] o
     CONJUNCT2) THEN
    ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN
    MP_TAC(ISPECL [`rh_resonance_initial_start (erh_digit_prime_q (Q:(A)erh_digit_prime_data)) (p:num#real) n`;
                   `Tv:(real^2)view`; `rh_resonance_initial_extra (erh_digit_prime_q (Q:(A)erh_digit_prime_data)) n D`;
                   `f:idx->idx`; `b:real`;
                   `&n / rh_resonance_params_b p pow 120`; `(:A)`; `(:int)`]
                  RH_BIRTH_NOMINAL_INTERVAL_MORE) THEN
    ASM_SIMP_TAC[rh_birth_increment] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`integer_mod_ring (erh_digit_prime_q (Q:(A)erh_digit_prime_data))`; `Jq:plane_price_int`] o
     CONJUNCT2) THEN
    ASM_REWRITE_TAC[IN_REAL_INTERVAL; GSYM rh_resonance_realization_star] THEN
    ASM_SMT_TAC[RH_RESONANCE_REALIZATION_COST_REVEAL; RH_RESONANCE_REALIZATION_SUP_ASSOC;
      RH_RESONANCE_REALIZATION_MIRROR_ERROR; rh_resonance_cone_integral];
    ALL_TAC] THEN
  REWRITE_TAC[erh_saturation; rh_resonance_sig_map] THEN
  MATCH_MP_TAC(REAL_ARITH `a <= b ==> b <= c ==> a <= c`) THEN
  ASM_SMT_TAC[REAL_LE_LMUL; ERH_RESONANCE_TUNED_ACCURACY]);;

let ERH_RESONANCE_DIGITS = prove
 (`!(kh:A ring) Q sa (H:plane_price)
    (Jq:plane_price_int) (kty:K->bool) (bty:B->bool).
        erh_digit_prime kh Q /\ 1000000 <= erh_digit_prime_q Q /\
        rh_cold_price kh H /\
        rh_cold_price (integer_mod_ring (erh_digit_prime_q Q)) Jq
        ==> erh_resonance_can_low_digit kh Q sa H Jq kty bty /\
            erh_resonance_can_raw_seed kh Q sa H Jq kty bty`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`kh:A ring`; `Q:(A)erh_digit_prime_data`; `sa:num#real`;
                 `(:A)`; `(:int)`] ERH_RESONANCE_REALIZE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[erh_resonance_can_low_digit; erh_resonance_can_raw_seed;
              erh_resonance_can_seed_at] THEN
  CONJ_TAC THEN EXISTS_TAC `rh_resonance_exponent` THEN
  FIRST_X_ASSUM(fun th -> MATCH_MP_TAC
    (MATCH_MP (REWRITE_RULE[IMP_CONJ] RH_PRIMES_SCALE_LARGE_MONO) th)) THEN
  X_GEN_TAC `s:rh_scale` THEN REWRITE_TAC[] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num#real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL ERH_RESONANCE_REALIZATION_PRICED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `N:num` THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `Tv:(real^2)view` (X_CHOOSE_THEN `f:idx->idx`
    (X_CHOOSE_THEN `setup:(A#A)rh_resonance_setup`
      (X_CHOOSE_TAC
        `g:(A#A)rh_resonance_branch#(A#A)rh_resonance_branch`))) o
    SPEC `n:num`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`Tv:(real^2)view`; `f:idx->idx`;
    `setup:(A#A)rh_resonance_setup`;
    `g:(A#A)rh_resonance_branch#(A#A)rh_resonance_branch`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ERH_RESONANCE_DIGITS_LABELS) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[rh_birth_state]) THENL
   [MAP_EVERY EXISTS_TAC
     [`Tv:(real^2)view`; `IMAGE Ixn {l:num | l < n}`;
      `(\a:idx. (\l. erh_low_comap (erh_low_mk (\e. SND (erh_resonance_initial_input (kh:A ring) Q n l e))
            (erh_resonance_initial_height kh Q) (rh_resonance_params_kin p)
            (rh_primes_band_div (rh_primes_scale_l s)
               (&(rh_resonance_params_k p)))
            (&1 / &(rh_primes_scale_b s) / &(rh_resonance_params_k p))
            (&10 * &(rh_resonance_params_k p))) (f:idx->idx)) (@l. a = Ixn l))`;
      `erh_resonance_realization_o (kh:A ring) p setup g`;
      `(\l e. ring_mul (kh:A ring)
                (erh_digit_prime_quot_pow kh (Q:(A)erh_digit_prime_data) j 1
                   (rh_resonance_params_k p))
                (rh_resonance_full
                   (erh_resonance_realization_out kh p
                      (setup:(A#A)rh_resonance_setup)
                      (g:(A#A)rh_resonance_branch#(A#A)rh_resonance_branch))
                   l e))`] THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT; FORALL_IN_IMAGE; IN_ELIM_THM;
      RH_RESONANCE_DIGITS_SELECT] THEN
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC ERH_LOW_COMAP THEN
      EXISTS_TAC `rh_resonance_labels (erh_digit_prime_q (Q:(A)erh_digit_prime_data)) n` THEN
      ASM_SIMP_TAC[ERH_RESONANCE_DIGITS_LOW];
      ALL_TAC] THEN
    MATCH_MP_TAC ERH_RESONANCE_DIGITS_REINDEX THEN
    EXISTS_TAC `(\l. erh_low_comap (erh_low_mk (\e. SND (erh_resonance_initial_input (kh:A ring) Q n l e))
            (erh_resonance_initial_height kh Q) (rh_resonance_params_kin p)
            (rh_primes_band_div (rh_primes_scale_l s)
               (&(rh_resonance_params_k p)))
            (&1 / &(rh_primes_scale_b s) / &(rh_resonance_params_k p))
            (&10 * &(rh_resonance_params_k p))) (f:idx->idx))` THEN
    ASM_SIMP_TAC[TR_BASIC_IDX_INJ; RH_RESONANCE_DIGITS_SELECT;
      ERH_RESONANCE_DIGITS_FULL_DIGIT];
    MAP_EVERY EXISTS_TAC
     [`Tv:(real^2)view`; `erh_resonance_realization_o (kh:A ring) p setup g`]
    THEN
    ASM_SIMP_TAC[GSYM erh_resonance_is_raw_seed; ERH_RESONANCE_DIGITS_RAW_SEED]]);;

(* ------------------------------------------------------------------------- *)
(* The pulse theorem.                                                        *)
(* ------------------------------------------------------------------------- *)

let ERH_RESONANCE_PULSE = prove
 (`!(aty:A->bool) (kty:K->bool) (bty:B->bool).
    !(kh:A ring) (Q:(A)erh_digit_prime_data).
      erh_digit_prime kh Q /\ 1000000 <= erh_digit_prime_q Q
      ==> !sa (H:plane_price)
             (Jq:plane_price_int).
            rh_primes_scale_params sa /\
            rh_cold_price kh H /\
            rh_cold_price (integer_mod_ring (erh_digit_prime_q Q)) Jq
            ==> erh_resonance_can_low_digit kh Q sa H Jq kty bty /\
                erh_resonance_can_seed kh Q sa H Jq kty bty`,
  ASM_SMT_TAC[ERH_RESONANCE_DIGITS; ERH_RESONANCE_CAN_RAW_SEED_TO_CAN_SEED]);;
