(* ========================================================================= *)
(* The pulse theorem (low digits and high seeds), for K = Q. The integer     *)
(* circuit construction (from the splitting theorem), the price lower bound  *)
(* (probe propagation, depth transfer and the probe rules) and their         *)
(* integration (with the mirror bound and low propagation) give low full     *)
(* digits and raw high seeds; one more geometric split localizes the seeds.  *)
(*                                                                           *)
(*   RH_RESONANCE_REALIZATION_PRICED   the price estimates of a realization  *)
(*   RH_RESONANCE_DIGITS     low full digits and raw high seeds              *)
(*   RH_RESONANCE_PULSE      the pulse theorem                               *)
(*                                                                           *)
(* Encoding: as in RH/rh_resonance_contract.ml. RH_RESONANCE_PULSE states    *)
(* the pulse theorem itself (no constant names the proposition), under the   *)
(* binders (kh:A ring) (kty:K->bool) (bty:B->bool): if kh is a model of Q    *)
(* (number_field kh and extension degree 1 over its prime field), then for   *)
(* every digit prime q with 1000000 <= q, valid scale parameters sa and      *)
(* cold prices H over kh and Jq over the integers mod q there are full       *)
(* digit circuits at the low digits (rh_resonance_can_low_digit) and         *)
(* localized seeds at the high digits (rh_resonance_can_seed), at the        *)
(* phantom sets kty, bty. The proof does not use the antecedent on kh;       *)
(* the theorem holds for all kh, K and B. The price lower bound is           *)
(* RH_RESONANCE_PULSE_SATURATION (RH/rh_resonance_secant_proof.ml; its       *)
(* proof cites the rulebook RH_PROBES_RULEBOOK of                            *)
(* RH/rh_reflection_probes_main.ml).                                         *)
(* RH_RESONANCE_REALIZATION_PRICED and RH_RESONANCE_DIGITS stand in this     *)
(* file, in front of the pulse theorem: the first cites the mirror bound     *)
(* RH_REFLECTION_MIRROR_MIRROR_BOUND (RH/rh_reflection_mirror_bound.ml,      *)
(* which the files of the integration do not load), the second cites the     *)
(* first. Their statements are described in the headers of                   *)
(* RH/rh_resonance_integration_realization.ml and                            *)
(* RH/rh_resonance_integration_digits.ml, where their lemmas are.            *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_resonance_contract.ml";;
needs "RH/rh_resonance_integration_digits.ml";;
needs "RH/rh_resonance_construct_pulse.ml";;
needs "RH/rh_resonance_propagate_low.ml";;
needs "RH/rh_resonance_propagate_probe.ml";;
needs "RH/rh_resonance_tangent_transfer.ml";;
needs "RH/rh_resonance_secant_proof.ml";;
needs "RH/rh_resonance_seed_localize.ml";;
needs "RH/rh_reflection_fan_theorem.ml";;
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

let RH_RESONANCE_REALIZATION_PRICED = prove
 (`!q sa s (p:num#real) j (kh:A ring)
    (H:plane_price)
    (Jq:plane_price_int).
        rh_digit_prime q /\ rh_resonance_params q p /\
        rh_primes_scale q sa s /\ j IN rh_digit s /\
        rh_resonance_tuned q s p j /\
        rh_cold_price kh H /\ rh_cold_price (integer_mod_ring q) Jq
        ==> ?N. !n. N <= n
                    ==> !Tv f setup g.
                          rh_resonance_realization q p n Tv f setup g
                            (:A) (:int)
                          ==> rh_resonance_realization_priced q p n Tv f
                                setup g kh H Jq s j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `prime q` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_digit_prime]; ALL_TAC] THEN
  STRIP_ASSUME_TAC(MATCH_MP RH_COLD_PRICE_PRICE (ASSUME `rh_cold_price
    (integer_mod_ring q) (Jq:plane_price_int)`)) THEN
  MP_TAC(SPECL [`q:num`; `Jq:plane_price_int`;
    `rh_resonance_params_t (p:num#real)`; `rh_resonance_params_k0sites (p:num#real)`;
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
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_resonance_realization]) THEN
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
      ASM_SMT_TAC[REAL_LE_LMUL; RH_RESONANCE_TUNED_ACCURACY]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!D. FINITE D
        ==> rh_view_carrier (rh_resonance_initial_extra q n D) =
            rh_view_carrier (rh_resonance_initial_start q (p:num#real) n) /\
            rh_view_carrier (rh_view_sup (rh_resonance_initial_extra q n D)
                                         (rh_resonance_initial_reveal q n)) =
            rh_view_carrier (rh_resonance_initial_start q p n)`
  ASSUME_TAC THENL
   [SIMP_TAC[RH_RESONANCE_INITIAL_START_CARRIER; rh_resonance_initial_extra;
      rh_resonance_initial_reveal; RH_VIEW_REL_SUP; RH_VIEW_REL_COPIES;
      RH_VIEW_REL_COPY; INTER_IDEMPOT];
    ALL_TAC] THEN
  REWRITE_TAC[rh_resonance_realization_priced] THEN CONJ_TAC THENL
   [X_GEN_TAC `D:real^2->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`rh_resonance_initial_start q (p:num#real) n`;
                   `Tv:(real^2)view`; `f:idx->idx`; `b:real`;
                   `&n / rh_resonance_params_b p pow 120`; `(:A)`; `(:int)`]
                  RH_BIRTH_NOMINAL_INTERVAL) THEN
    ASM_REWRITE_TAC[rh_birth_increment] THEN
    DISCH_THEN(MP_TAC o SPECL [`kh:A ring`; `H:plane_price`] o CONJUNCT1) THEN
    ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN
    MP_TAC(ISPECL [`rh_resonance_initial_start q (p:num#real) n`;
                   `Tv:(real^2)view`; `rh_resonance_initial_extra q n D`;
                   `f:idx->idx`; `b:real`;
                   `&n / rh_resonance_params_b p pow 120`; `(:A)`; `(:int)`]
                  RH_BIRTH_NOMINAL_INTERVAL_MORE) THEN
    ASM_SIMP_TAC[rh_birth_increment] THEN
    DISCH_THEN(MP_TAC o SPECL [`integer_mod_ring q`; `Jq:plane_price_int`] o
     CONJUNCT2) THEN
    ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN
    MP_TAC(ISPECL [`q:num`; `p:num#real`; `n:num`; `D:real^2->bool`;
                   `kh:A ring`; `H:plane_price`; `integer_mod_ring q`;
                   `Jq:plane_price_int`]
                  RH_RESONANCE_REALIZATION_COST_EXTRA) THEN
    ASM_REWRITE_TAC[rh_resonance_realization_star] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP RH_RESONANCE_REALIZATION_REDUCED_PULSE o
    CONJ (ASSUME `rh_digit_prime q`) o
    CONJ (ASSUME `FINITE (D:real^2->bool)`)) THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_REALIZATION_STAR_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`q:num`; `p:num#real`; `rh_digit_tau s j`; `n:num`;
    `rh_resonance_realization_star q n Tv f D`;
    `rh_resonance_realization_reduced q setup`;
    `rh_resonance_sig_map (rh_digit_prime_res q)
       (rh_resonance_realization_o p setup g)`;
    `Jq:plane_price_int`; `Fp:rh_profile`] RH_RESONANCE_PULSE_SATURATION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[rh_resonance_tuned];
      ASM_SIMP_TAC[RH_RESONANCE_TUNED_TAU];
      ASM_SIMP_TAC[RH_DIGIT_TAU_LE_ONE];
      ASM_SMT_TAC[rh_birth_state];
      ASM_SMT_TAC[rh_birth_state];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[rh_resonance_setup_mirror_budget] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RH_RESONANCE_REALIZATION_COPY_B
      (CONJ (ASSUME `rh_digit_prime q`) th)]) THEN
    SUBGOAL_THEN
     `rh_view_sup (rh_resonance_realization_star q n Tv f D)
        (rh_view_comap (rh_view_carrier Tv) (rh_resonance_initial_reveal q n) f) =
      rh_view_sup Tv
        (rh_view_comap (rh_view_carrier Tv)
           (rh_view_sup (rh_resonance_initial_extra q n D)
                        (rh_resonance_initial_reveal q n)) f)`
    SUBST1_TAC THENL
     [REWRITE_TAC[rh_resonance_realization_star; RH_VIEW_COMAP_SUP;
                  RH_RESONANCE_REALIZATION_SUP_ASSOC];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`rh_resonance_initial_start q (p:num#real) n`;
                   `Tv:(real^2)view`;
                   `rh_view_sup (rh_resonance_initial_extra q n D)
                                (rh_resonance_initial_reveal q n)`;
                   `f:idx->idx`; `b:real`;
                   `&n / rh_resonance_params_b p pow 120`; `(:A)`; `(:int)`]
                  RH_BIRTH_NOMINAL_INTERVAL_MORE) THEN
    ASM_SIMP_TAC[rh_birth_increment] THEN
    DISCH_THEN(MP_TAC o SPECL [`integer_mod_ring q`; `Jq:plane_price_int`] o
     CONJUNCT2) THEN
    ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN
    MP_TAC(ISPECL [`rh_resonance_initial_start q (p:num#real) n`;
                   `Tv:(real^2)view`; `rh_resonance_initial_extra q n D`;
                   `f:idx->idx`; `b:real`;
                   `&n / rh_resonance_params_b p pow 120`; `(:A)`; `(:int)`]
                  RH_BIRTH_NOMINAL_INTERVAL_MORE) THEN
    ASM_SIMP_TAC[rh_birth_increment] THEN
    DISCH_THEN(MP_TAC o SPECL [`integer_mod_ring q`; `Jq:plane_price_int`] o
     CONJUNCT2) THEN
    ASM_REWRITE_TAC[IN_REAL_INTERVAL; GSYM rh_resonance_realization_star] THEN
    ASM_SMT_TAC[RH_RESONANCE_REALIZATION_COST_REVEAL;
      RH_RESONANCE_REALIZATION_SUP_ASSOC; RH_RESONANCE_REALIZATION_MIRROR_ERROR;
      rh_resonance_cone_integral];
    ALL_TAC] THEN
  REWRITE_TAC[rh_saturation; rh_resonance_sig_map] THEN
  MATCH_MP_TAC(REAL_ARITH `a <= b ==> b <= c ==> a <= c`) THEN
  ASM_SMT_TAC[REAL_LE_LMUL; RH_RESONANCE_TUNED_ACCURACY]);;

let RH_RESONANCE_DIGITS = prove
 (`!q sa (kh:A ring) (H:plane_price)
    (Jq:plane_price_int) (kty:K->bool) (bty:B->bool).
        rh_digit_prime q /\ 1000000 <= q /\
        rh_cold_price kh H /\ rh_cold_price (integer_mod_ring q) Jq
        ==> rh_resonance_can_low_digit q sa kh H Jq kty bty /\
            rh_resonance_can_raw_seed q sa kh H Jq kty bty`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`q:num`; `sa:num#real`; `(:A)`; `(:int)`]
    RH_RESONANCE_REALIZE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[rh_resonance_can_low_digit; rh_resonance_can_raw_seed;
              rh_resonance_can_seed_at] THEN
  CONJ_TAC THEN EXISTS_TAC `rh_resonance_exponent` THEN
  FIRST_X_ASSUM(fun th -> MATCH_MP_TAC
    (MATCH_MP (REWRITE_RULE[IMP_CONJ] RH_PRIMES_SCALE_LARGE_MONO) th)) THEN
  X_GEN_TAC `s:rh_scale` THEN REWRITE_TAC[] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num#real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_REALIZATION_PRICED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `N:num` THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `Tv:(real^2)view` (X_CHOOSE_THEN `f:idx->idx`
    (X_CHOOSE_THEN `setup:(int#int)rh_resonance_setup`
      (X_CHOOSE_TAC
        `g:(int#int)rh_resonance_branch#(int#int)rh_resonance_branch`))) o
    SPEC `n:num`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`Tv:(real^2)view`; `f:idx->idx`;
    `setup:(int#int)rh_resonance_setup`;
    `g:(int#int)rh_resonance_branch#(int#int)rh_resonance_branch`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_DIGITS_LABELS) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[rh_birth_state]) THENL
   [MAP_EVERY EXISTS_TAC
     [`Tv:(real^2)view`; `IMAGE Ixn {l:num | l < n}`; `(\a:idx. (\l.
       rh_low_comap (rh_low_mk (\e. SND (rh_resonance_initial_input q n l e))
            (rh_resonance_initial_height q) (rh_resonance_params_kin p)
            (rh_primes_band_div (rh_primes_scale_l s)
               (&(rh_resonance_params_k p)))
            (&1 / &(rh_primes_scale_b s) / &(rh_resonance_params_k p))
            (&10 * &(rh_resonance_params_k p))) (f:idx->idx)) (@l. a = Ixn l))`;
      `rh_resonance_realization_o p setup g`; `(\l e. rh_digit_prime_quot_pow q
        j 1 (rh_resonance_params_k p) *
                 rh_resonance_full (rh_resonance_realization_out p setup g) l
                   e)`] THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT; FORALL_IN_IMAGE; IN_ELIM_THM;
      RH_RESONANCE_DIGITS_SELECT] THEN
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_LOW_COMAP THEN
      EXISTS_TAC `rh_resonance_labels q n` THEN
      ASM_SIMP_TAC[RH_RESONANCE_DIGITS_LOW]; ALL_TAC] THEN
    MATCH_MP_TAC RH_RESONANCE_DIGITS_REINDEX THEN
    EXISTS_TAC `(\l. rh_low_comap (rh_low_mk (\e. SND
      (rh_resonance_initial_input q n l e))
            (rh_resonance_initial_height q) (rh_resonance_params_kin p)
            (rh_primes_band_div (rh_primes_scale_l s)
               (&(rh_resonance_params_k p)))
            (&1 / &(rh_primes_scale_b s) / &(rh_resonance_params_k p))
            (&10 * &(rh_resonance_params_k p))) (f:idx->idx))` THEN
    ASM_SIMP_TAC[TR_BASIC_IDX_INJ; RH_RESONANCE_DIGITS_SELECT;
      RH_RESONANCE_DIGITS_FULL_DIGIT];
    MAP_EVERY EXISTS_TAC
     [`Tv:(real^2)view`; `rh_resonance_realization_o p setup g`] THEN
    ASM_SMT_TAC[rh_resonance_is_raw_seed; RH_RESONANCE_DIGITS_RAW_SEED]]);;

(* ------------------------------------------------------------------------- *)
(* The pulse theorem.                                                        *)
(* ------------------------------------------------------------------------- *)

let RH_RESONANCE_PULSE = prove
 (`!(kh:A ring) (kty:K->bool) (bty:B->bool).
    number_field kh /\ extension_degree (subfield_generated kh {},kh) I = 1
    ==> !q. rh_digit_prime q /\ 1000000 <= q
        ==> !sa (H:plane_price)
               (Jq:plane_price_int).
              rh_primes_scale_params sa /\
              rh_cold_price kh H /\
              rh_cold_price (integer_mod_ring q) Jq
              ==> rh_resonance_can_low_digit q sa kh H Jq kty bty /\
                  rh_resonance_can_seed q sa kh H Jq kty bty`,
  ASM_SMT_TAC[RH_RESONANCE_DIGITS; RH_RESONANCE_CAN_RAW_SEED_TO_CAN_SEED]);;
