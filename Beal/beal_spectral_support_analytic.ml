(* ========================================================================= *)
(* Support file: the two forms in which the analytic part (the proof of the  *)
(* spectral inequality) uses the vocabulary of Beal/beal_spectral.ml and     *)
(* that need further files. The bridge does not need this file.              *)
(*                                                                           *)
(* (1) BEAL_SPECTRAL_FLAG_PSI_LOG_HAAR. beal_spectral_flag_psi fl bi as the  *)
(*     integral of the density over the band against the logarithmic         *)
(*     measure:                                                              *)
(*       beal_meas_integral_on beal_prof_log_haar (beal_band_set bi) g,      *)
(*     the logarithmic measure being the density beal_prof_log_haar of       *)
(*     Beal/beal_profile_log_haar.ml and the band the half-open set          *)
(*     beal_band_set bi. The statement says that the density is integrable   *)
(*     (for the integrand as a lambda term) and that psi, defined in         *)
(*     Beal/beal_spectral.ml as a real_integral over the closed interval,    *)
(*     is that integral.                                                     *)
(* (2) BEAL_SPECTRAL_FLAG_FITS_DER_SLOPE_CP. For a flag that fits, the value *)
(*     at its slope of a jet with values in the completion has norm at most  *)
(*     exp(--(beal_spectral_flag_d fl)): the form that the proof of the      *)
(*     inequality applies (the one use of the jet part of                    *)
(*     beal_spectral_flag_fits in that proof). The completion at the place   *)
(*     v is pbeal_cp (emb v), the completion of the algebraic numbers for    *)
(*     the absolute value emb v (Beal/pbeal_m4_defs.ml), with the norm       *)
(*     pbeal_cnorm (emb v) and the embedding pbeal_cemb (emb v); ee is any   *)
(*     map from the algebraic numbers to it with the two rules of a jet      *)
(*     (for instance the derivation of the prism composed with               *)
(*     pbeal_cemb (emb v)). From BEAL_JBOUND_CP                              *)
(*     (Beal/beal_cyclic_jets_cp.ml).                                        *)
(*                                                                           *)
(* Inputs: Beal/beal_spectral_basic.ml; Beal/beal_profile_log_haar.ml with   *)
(* Beal/beal_lib_meas.ml; Beal/beal_cyclic_jets_cp.ml (the bridge).          *)
(* Used in Beal/beal_jet_bounds_folding.ml (1) and                           *)
(* Beal/beal_jet_bounds_clear.ml (2).                                        *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_spectral_basic.ml";;
needs "Beal/beal_profile_log_haar.ml";;
needs "Beal/beal_cyclic_jets_cp.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* psi as the integral of the density over the band against the logarithmic  *)
(* measure, with the integrability of the density                            *)
let BEAL_SPECTRAL_FLAG_PSI_LOG_HAAR = prove
 (`!fl bi.
        beal_meas_integrable_on beal_prof_log_haar (beal_band_set bi)
          (\u. min (beal_spectral_flag_w fl)
                   (min (&2 * beal_spectral_flag_c fl / u -
                         beal_spectral_flag_w fl)
                        (beal_spectral_flag_d fl / u))) /\
        beal_spectral_flag_psi fl bi =
        beal_meas_integral_on beal_prof_log_haar (beal_band_set bi)
          (\u. min (beal_spectral_flag_w fl)
                   (min (&2 * beal_spectral_flag_c fl / u -
                         beal_spectral_flag_w fl)
                        (beal_spectral_flag_d fl / u)))`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC_ALL BEAL_BAND_POS) THEN
  MP_TAC(SPEC_ALL BEAL_BAND_LT) THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `real_negligible
     ({r | beal_band_lo bi <= r /\ r < beal_band_hi bi} DIFF
      real_interval[beal_band_lo bi,beal_band_hi bi] UNION
      real_interval[beal_band_lo bi,beal_band_hi bi] DIFF
      {r | beal_band_lo bi <= r /\ r < beal_band_hi bi})`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_NEGLIGIBLE_SUBSET THEN
    EXISTS_TAC `{beal_band_hi bi}` THEN
    REWRITE_TAC[REAL_NEGLIGIBLE_SING; SUBSET; IN_UNION; IN_DIFF;
                IN_ELIM_THM; IN_REAL_INTERVAL; IN_SING] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!r. r IN real_interval[beal_band_lo bi,beal_band_hi bi]
        ==> min (beal_spectral_flag_w fl)
                (min (&2 * beal_spectral_flag_c fl / r -
                      beal_spectral_flag_w fl)
                     (beal_spectral_flag_d fl / r)) / r =
            min (beal_spectral_flag_w fl)
                (min (&2 * beal_spectral_flag_c fl / r -
                      beal_spectral_flag_w fl)
                     (beal_spectral_flag_d fl / r)) *
            (if &0 < r then inv r else &0)`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[beal_meas_integral_on] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[beal_meas_integrable_on; beal_prof_log_haar; beal_band_set;
                absolutely_real_integrable_on] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP REAL_INTEGRABLE_SPIKE_SET_EQ th]) THEN
    MP_TAC(SPEC_ALL BEAL_SPECTRAL_FLAG_PSI_CONTINUOUS) THEN
    DISCH_THEN(MP_TAC o MATCH_MP ABSOLUTELY_REAL_INTEGRABLE_CONTINUOUS) THEN
    REWRITE_TAC[absolutely_real_integrable_on] THEN
    MATCH_MP_TAC MONO_AND THEN CONJ_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] REAL_INTEGRABLE_EQ) THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[beal_prof_log_haar; beal_band_set; beal_spectral_flag_psi] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP REAL_INTEGRAL_SPIKE_SET th]) THEN
    MATCH_MP_TAC REAL_INTEGRAL_EQ THEN ASM_SIMP_TAC[]]);;

(* The bound at the slope of a flag that fits, for a jet with values in the  *)
(* completion                                                                *)
let BEAL_SPECTRAL_FLAG_FITS_DER_SLOPE_CP = prove
 (`!k emb fl v z (ee:complex->cp).
        beal_spectral_place_emb k emb /\ v IN tr_arith_fin_place k /\
        beal_spectral_flag_fits k emb fl v z /\
        (!t. t IN ring_carrier algebraic_numbers
             ==> ee t IN ring_carrier(pbeal_cp (emb v))) /\
        (!t u. t IN ring_carrier algebraic_numbers /\
               u IN ring_carrier algebraic_numbers
               ==> pbeal_cnorm (emb v)
                     (ring_sub (pbeal_cp (emb v))
                        (ring_sub (pbeal_cp (emb v)) (ee(t + u)) (ee t))
                        (ee u))
                   <= max (emb v t) (emb v u)) /\
        (!t u. t IN ring_carrier algebraic_numbers /\
               u IN ring_carrier algebraic_numbers
               ==> pbeal_cnorm (emb v)
                     (ring_sub (pbeal_cp (emb v))
                        (ring_sub (pbeal_cp (emb v)) (ee(t * u))
                           (ring_mul (pbeal_cp (emb v))
                              (pbeal_cemb (emb v) t) (ee u)))
                        (ring_mul (pbeal_cp (emb v))
                           (pbeal_cemb (emb v) u) (ee t)))
                   <= emb v t * emb v u)
        ==> pbeal_cnorm (emb v) (ee(beal_spectral_flag_slope fl z)) <=
            exp(--(beal_spectral_flag_d fl))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_spectral_flag_fits] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_SPECTRAL_PLACE_EMB_PABS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`tr_arith_fin_place_res_prime (k:complex ring) v`;
    `(emb:(complex->bool)->complex->real) v`; `ee:complex->cp`;
    `beal_spectral_flag_slope fl z`;
    `beal_spectral_flag_c fl /
     log(&(tr_arith_fin_place_res_prime (k:complex ring) v))`;
    `beal_spectral_flag_d fl /
     log(&(tr_arith_fin_place_res_prime (k:complex ring) v))`]
   BEAL_JBOUND_CP) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [beal_pabs]) THEN
  DISCH_THEN(MP_TAC o MATCH_MP PRIME_GE_2) THEN
  SPEC_TAC(`tr_arith_fin_place_res_prime (k:complex ring) v`,`p:num`) THEN
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&1 < &p` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &p /\ &0 < log(&p)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LOG_POS_LT] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[rpow; REAL_FIELD `&0 < l ==> --(e / l) * l = --e`]);;

type_invention_error := false;;
