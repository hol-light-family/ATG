(* ========================================================================= *)
(* Echoes of markers at the rational primes: depth, profile and amount at a  *)
(* prime p, the comparison of the profile with the rectangular profiles of   *)
(* the old and the new leaf band, and the lower bound of the sum of the      *)
(* amounts over a set of primes.                                             *)
(*                                                                           *)
(*   beal_sb_echo_depth D p          the common marker depth required for    *)
(*                                   resonance at p                          *)
(*   beal_sb_echo_profile D kappa E p r                                      *)
(*                                   the profile saved for a matched old     *)
(*                                   marker on the band E, from a current    *)
(*                                   marker on the band kappa D              *)
(*   beal_sb_echo_amount D kappa E p the amount saved: the integral of the   *)
(*                                   profile against beal_prof_log_haar      *)
(* Theorems (p a prime; from BEAL_SB_ECHO_PROFILE_NONNEG on, &0 < kappa):    *)
(*   BEAL_ANGLE_MEM_LEAF_OF_DOUBLE   the leaf band of an angle contains the  *)
(*                                   halves of the band                      *)
(*   BEAL_SB_ECHO_P_POS, _LOGP_POS   &p and log (&p) are positive            *)
(*   BEAL_SB_ECHO_DEPTH_POS, _DEPTH_LE                                       *)
(*                                   the depth is positive and at most       *)
(*                                   &2 / beal_band_lo D                     *)
(*   BEAL_SB_ECHO_PROFILE_NONNEG, _LE_DEPTH                                  *)
(*                                   the profile is between 0 and the depth  *)
(*   BEAL_SB_ECHO_LE_OLD, _LE_NEW    the profile compared with the           *)
(*                                   rectangular profiles of the old and of  *)
(*                                   the new leaf band                       *)
(*   BEAL_SB_ECHO_LOW                r times the profile at r is at most     *)
(*                                   kappa * log (&p)                        *)
(*   BEAL_SB_ECHO_WINDOW             the profile is a window at floor 0      *)
(*   BEAL_SB_ECHO_RESCALE            the profile at kappa * &p / &2 * u      *)
(*   BEAL_SB_ECHO_SUM_AMOUNT         the lower bound of the sum of the       *)
(*                                   amounts over a set of primes            *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - A prime is p:num with the hypothesis prime p (the practice of           *)
(*   Beal/beal_prime_estimate_error_term.ml); as a real it is &p. A finite   *)
(*   set of primes is a set s:num->bool with FINITE s and                    *)
(*   !p. p IN s ==> prime p; its part where q holds is {p | p IN s /\ q p}.  *)
(* - Bands are the type beal_band; r in the band D is r IN beal_band_set D;  *)
(*   a rectangular profile on a leaf band is beal_band_up                    *)
(*   (beal_angle_leaf a E) (&0) d (Beal/beal_profile_band.ml); the band      *)
(*   kappa D is beal_band_scale D kappa, with the hypothesis &0 < kappa.     *)
(* - Measures are densities: the integral of f against beal_prof_log_haar    *)
(*   over the line is beal_meas_integral_on beal_prof_log_haar (:real) f,    *)
(*   which is 0 for a function that is not integrable; that f is a window    *)
(*   at floor 0 is beal_prof_window (&0) f.                                  *)
(* - The variables D, kappa, E, p are quantified in this order.              *)
(* - Junk values. log (&p) and division by &p occur with prime p in every    *)
(*   statement (in the definitions p stands for a prime). Division by r in   *)
(*   the profile is on the branch 2 r IN E, where r is positive; inv u in    *)
(*   BEAL_SB_ECHO_RESCALE is on the branch u IN D.                           *)
(* Inputs: Beal/beal_profile_band.ml (beal_band_up, with it beal_prof_window *)
(* of Beal/beal_profile_radial.ml, beal_prof_log_haar and the measure        *)
(* library Beal/beal_lib_meas.ml, Beal/beal_band.ml), Beal/beal_packet.ml    *)
(* (beal_angle_leaf with BEAL_ANGLE_LEAF_LO, _HI; Beal/beal_angle.ml).       *)
(* Proofs. BEAL_SB_ECHO_WINDOW rests on BEAL_PROF_IS_BAND_DILATE (with       *)
(* BEAL_PROF_IS_BAND_WINDOW) of Beal/beal_profile_radial.ml;                 *)
(* BEAL_SB_ECHO_SUM_AMOUNT on BEAL_BAND_INTEGRAL_INV                         *)
(* (Beal/beal_profile_band.ml), on BEAL_PROF_WINDOW_LOG_INTEGRABLE           *)
(* (Beal/beal_profile_radial.ml), on BEAL_PROF_LOG_HAAR_INTEGRAL_MUL,        *)
(* _INTEGRABLE_MUL and on the measure library Beal/beal_lib_meas.ml.         *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_profile_band.ml";;
needs "Beal/beal_packet.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The leaf band of an angle contains the halves of the band.                *)
(* ------------------------------------------------------------------------- *)

let BEAL_ANGLE_MEM_LEAF_OF_DOUBLE = prove
 (`!a D r. &2 * r IN beal_band_set D
           ==> r IN beal_band_set (beal_angle_leaf a D)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[BEAL_BAND_MEM_IFF; BEAL_ANGLE_LEAF_LO; BEAL_ANGLE_LEAF_HI] THEN
  ASM_SMT_TAC[BEAL_ANGLE_POS; BEAL_BAND_POS; REAL_LT_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Echoes: depth, profile and amount at a prime p.                           *)
(* ------------------------------------------------------------------------- *)

(* Common marker depth required for resonance *)
let beal_sb_echo_depth = new_definition
 `beal_sb_echo_depth (D:beal_band) (p:num) =
    &2 / beal_band_lo D * (log (&p) / &p)`;;

(* Profile saved for a matched old marker on the band E, from a current      *)
(* marker on the band kappa D                                                *)
let beal_sb_echo_profile = new_definition
 `beal_sb_echo_profile (D:beal_band) (kappa:real) (E:beal_band) (p:num)
                       (r:real) =
    if &2 * r IN beal_band_set E /\
       &2 * r / (kappa * &p) IN beal_band_set D
    then kappa * log (&p) / r else &0`;;

(* Amount saved *)
let beal_sb_echo_amount = new_definition
 `beal_sb_echo_amount (D:beal_band) (kappa:real) (E:beal_band) (p:num) =
    beal_meas_integral_on beal_prof_log_haar (:real)
                          (beal_sb_echo_profile D kappa E p)`;;

let BEAL_SB_ECHO_P_POS = prove
 (`!p. prime p ==> &0 < &p`,
  ASM_SMT_TAC[PRIME_GE_2]);;

let BEAL_SB_ECHO_LOGP_POS = prove
 (`!p. prime p ==> &0 < log (&p)`,
  ASM_SMT_TAC[PRIME_GE_2; LOG_POS_LT]);;

let BEAL_SB_ECHO_DEPTH_POS = prove
 (`!D p. prime p ==> &0 < beal_sb_echo_depth D p`,
  ASM_SMT_TAC[beal_sb_echo_depth; REAL_LT_DIV; BEAL_BAND_POS;
    BEAL_SB_ECHO_P_POS; BEAL_SB_ECHO_LOGP_POS]);;

let BEAL_SB_ECHO_DEPTH_LE = prove
 (`!D p. prime p ==> beal_sb_echo_depth D p <= &2 / beal_band_lo D`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_sb_echo_depth] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_DIV; BEAL_BAND_POS];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SB_ECHO_P_POS) THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_MUL_LID] THEN
  MP_TAC(SPEC `&p - &1` LOG_LE) THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The theorems with the hypothesis &0 < kappa.                              *)
(* ------------------------------------------------------------------------- *)

let BEAL_SB_ECHO_PROFILE_NONNEG = prove
 (`!D kappa E p r.
        &0 < kappa /\ prime p ==> &0 <= beal_sb_echo_profile D kappa E p r`,
  ASM_SMT_TAC[beal_sb_echo_profile; BEAL_BAND_MEM_POS; REAL_LE_MUL;
    REAL_LE_DIV; BEAL_SB_ECHO_LOGP_POS]);;

let BEAL_SB_ECHO_LE_DEPTH = prove
 (`!D kappa E p r.
        &0 < kappa /\ prime p
        ==> beal_sb_echo_profile D kappa E p r <= beal_sb_echo_depth D p`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_sb_echo_profile] THEN
  COND_CASES_TAC THENL
   [ALL_TAC; ASM_SIMP_TAC[BEAL_SB_ECHO_DEPTH_POS; REAL_LT_IMP_LE]] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 (ASSUME_TAC o MATCH_MP BEAL_BAND_MEM_POS)
    MP_TAC) THEN
  REWRITE_TAC[BEAL_BAND_MEM_IFF] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SB_ECHO_P_POS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SB_ECHO_LOGP_POS) THEN
  MP_TAC(SPEC `D:beal_band` BEAL_BAND_POS) THEN
  SUBGOAL_THEN `&0 < r /\ &0 < kappa * &p` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MUL] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ARITH `&2 * r / d = (&2 * r) / d`; REAL_LE_RDIV_EQ] THEN
  REPEAT DISCH_TAC THEN REWRITE_TAC[beal_sb_echo_depth] THEN
  SUBGOAL_THEN
   `kappa * log (&p) / r = (kappa * log (&p)) / r /\
    &2 / beal_band_lo D * log (&p) / &p =
    (&2 * log (&p)) / (beal_band_lo D * &p)`
   (CONJUNCTS_THEN SUBST1_TAC) THENL
   [UNDISCH_TAC `&0 < beal_band_lo D` THEN UNDISCH_TAC `&0 < &p` THEN
    UNDISCH_TAC `&0 < r` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `a / b * c = (a * c) / b`;
    REAL_LE_RDIV_EQ; REAL_LT_MUL] THEN
  MATCH_MP_TAC(REAL_ARITH
   `l * (lo * (k * p)) <= l * (&2 * r)
    ==> (k * l) * lo * p <= (&2 * l) * r`) THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]);;

let BEAL_SB_ECHO_LE_OLD = prove
 (`!D kappa E p a r.
        &0 < kappa /\ prime p
        ==> beal_sb_echo_profile D kappa E p r <=
            beal_band_up (beal_angle_leaf a E) (&0) (beal_sb_echo_depth D p) r`,
  ASM_SMT_TAC[BEAL_BAND_UP_OF_MEM; BEAL_SB_ECHO_LE_DEPTH; BEAL_BAND_UP_OF_NOT_MEM;
    beal_sb_echo_profile; BEAL_ANGLE_MEM_LEAF_OF_DOUBLE]);;

let BEAL_SB_ECHO_LE_NEW = prove
 (`!D kappa E p a r.
        &0 < kappa /\ prime p
        ==> beal_sb_echo_profile D kappa E p (&p * r) <=
            beal_band_up (beal_angle_leaf a (beal_band_scale D kappa)) (&0)
                         (beal_sb_echo_depth D p) r`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC
   `r IN beal_band_set (beal_angle_leaf a (beal_band_scale D kappa))` THENL
   [ASM_SMT_TAC[BEAL_BAND_UP_OF_MEM; BEAL_SB_ECHO_LE_DEPTH];
    ASM_SIMP_TAC[BEAL_BAND_UP_OF_NOT_MEM; beal_sb_echo_profile] THEN
    COND_CASES_TAC THEN REWRITE_TAC[REAL_LE_REFL] THEN
    FIRST_X_ASSUM(MP_TAC o CONJUNCT2) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SB_ECHO_P_POS) THEN
    SUBGOAL_THEN `&2 * (&p * r) / (kappa * &p) = (&2 * r) / kappa`
    SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < &p` THEN UNDISCH_TAC `&0 < kappa` THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    ASM_SMT_TAC[BEAL_ANGLE_MEM_LEAF_OF_DOUBLE; BEAL_BAND_MEM_SCALE]]);;

let BEAL_SB_ECHO_LOW = prove
 (`!D kappa E p r.
        &0 < kappa /\ prime p /\ &0 < r
        ==> r * beal_sb_echo_profile D kappa E p r <= kappa * log (&p)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_sb_echo_profile] THEN
  COND_CASES_TAC THENL
   [MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC `&0 < r` THEN
    CONV_TAC REAL_FIELD;
    REWRITE_TAC[REAL_MUL_RZERO] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; BEAL_SB_ECHO_LOGP_POS]]);;

let BEAL_SB_ECHO_WINDOW = prove
 (`!D kappa E p.
        &0 < kappa /\ prime p
        ==> beal_prof_window (&0) (beal_sb_echo_profile D kappa E p)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_PROF_IS_BAND_WINDOW THEN
  MAP_EVERY EXISTS_TAC
   [`{r | &2 * r IN beal_band_set E}`; `beal_sb_echo_depth D p`] THEN
  ASM_SIMP_TAC[BEAL_SB_ECHO_PROFILE_NONNEG; BEAL_SB_ECHO_LE_DEPTH] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SB_ECHO_P_POS) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_PROF_IS_BAND_DILATE; BEAL_BAND_IS_BAND];
    SUBGOAL_THEN
     `beal_sb_echo_profile D kappa E p =
      (\r. if &2 * r IN beal_band_set E /\
              &2 * r / (kappa * &p) IN beal_band_set D
           then kappa * log (&p) / r else &0)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; beal_sb_echo_profile]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_MEASURABLE_ON_CASES THEN
    REWRITE_TAC[REAL_MEASURABLE_ON_CONST] THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `{r | &2 * r IN beal_band_set E /\
             &2 * r / (kappa * &p) IN beal_band_set D} =
        {r | beal_band_lo E / &2 <= r /\ r < beal_band_hi E / &2} INTER
        {r | (beal_band_lo D * (kappa * &p)) / &2 <= r /\
             r < (beal_band_hi D * (kappa * &p)) / &2}`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; BEAL_BAND_MEM_IFF] THEN
        GEN_TAC THEN
        ASM_SIMP_TAC[REAL_ARITH `&2 * r / d = (&2 * r) / d`; REAL_LE_RDIV_EQ;
          REAL_LT_LDIV_EQ; REAL_LT_MUL] THEN
        REAL_ARITH_TAC;
        ASM_SIMP_TAC[REAL_LEBESGUE_MEASURABLE_INTER; BEAL_PROF_MEASURABLE_ICO]];
      ASM_SIMP_TAC[REAL_MEASURABLE_ON_LMUL; REAL_MEASURABLE_ON_DIV;
        REAL_MEASURABLE_ON_CONST; SING_GSPEC; REAL_NEGLIGIBLE_SING;
        REAL_CONTINUOUS_IMP_REAL_MEASURABLE_ON_CLOSED_SUBSET; REAL_CLOSED_UNIV;
        REAL_CONTINUOUS_ON_ID]];
    ASM_SMT_TAC[beal_sb_echo_profile]]);;

let BEAL_SB_ECHO_RESCALE = prove
 (`!D kappa E p u.
        &0 < kappa /\ prime p
        ==> beal_sb_echo_profile D kappa E p (kappa * &p / &2 * u) =
            if &p * (kappa * u) IN beal_band_set E /\ u IN beal_band_set D
            then log (&p) / &p * (&2 * inv u) else &0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_sb_echo_profile] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SB_ECHO_P_POS) THEN
  SUBGOAL_THEN
   `&2 * (kappa * &p / &2 * u) = &p * (kappa * u) /\
    &2 * (kappa * &p / &2 * u) / (kappa * &p) = u`
   (CONJUNCTS_THEN SUBST1_TAC) THENL
   [UNDISCH_TAC `&0 < &p` THEN UNDISCH_TAC `&0 < kappa` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP BEAL_BAND_MEM_POS o CONJUNCT2) THEN
  UNDISCH_TAC `&0 < &p` THEN UNDISCH_TAC `&0 < kappa` THEN
  CONV_TAC REAL_FIELD);;

(* Collect echoes over rational primes by testing each frequency (s is the   *)
(* finite set of primes; the inner sum is over the primes p of s with        *)
(* p (kappa u) in E)                                                         *)
let BEAL_SB_ECHO_SUM_AMOUNT = prove
 (`!D kappa E (s:num->bool) B.
        &0 < kappa /\ FINITE s /\ (!p. p IN s ==> prime p) /\
        (!u. u IN beal_band_set D
             ==> B <= sum {p | p IN s /\ &p * (kappa * u) IN beal_band_set E}
                          (\p. log (&p) / &p))
        ==> B * (&2 * beal_band_width D) <=
            sum s (\p. beal_sb_echo_amount D kappa E p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!p. p IN s
        ==> beal_meas_integrable_on beal_prof_log_haar (:real)
              (\u. beal_sb_echo_profile D kappa E p ((kappa * &p / &2) * u)) /\
            beal_meas_integral_on beal_prof_log_haar (:real)
              (\u. beal_sb_echo_profile D kappa E p ((kappa * &p / &2) * u)) =
            beal_sb_echo_amount D kappa E p`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `prime p` ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SB_ECHO_P_POS) THEN
    SUBGOAL_THEN `&0 < kappa * &p / &2` ASSUME_TAC THENL
     [ASM_SMT_TAC[REAL_LT_MUL];
      ALL_TAC] THEN
    ASM_SIMP_TAC[BEAL_PROF_LOG_HAAR_INTEGRABLE_MUL;
                 BEAL_PROF_LOG_HAAR_INTEGRAL_MUL; beal_sb_echo_amount] THEN
    MP_TAC(SPECL [`&0`; `beal_sb_echo_profile D kappa E p`]
      BEAL_PROF_WINDOW_LOG_INTEGRABLE) THEN
    ASM_SIMP_TAC[BEAL_SB_ECHO_WINDOW; REAL_SUB_RZERO; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum s (\p. beal_sb_echo_amount D kappa E p) =
    beal_meas_integral_on beal_prof_log_haar (:real)
      (\u. sum s (\p. beal_sb_echo_profile D kappa E p
                        ((kappa * &p / &2) * u)))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[BEAL_MEAS_INTEGRAL_SUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `B * &2 * beal_band_width D =
    beal_meas_integral_on beal_prof_log_haar (:real)
      (\u. if u IN beal_band_set D then B * &2 * inv u else &0)`
  SUBST1_TAC THENL
   [REWRITE_TAC[BEAL_MEAS_INTEGRAL_RESTRICT; INTER_UNIV;
                BEAL_MEAS_INTEGRAL_CMUL; BEAL_BAND_INTEGRAL_INV];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_MEAS_INTEGRAL_MONO_AE THEN
  REWRITE_TAC[BEAL_PROF_LOG_HAAR_MEAS] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_MEAS_INTEGRAL_RESTRICT; INTER_UNIV;
      BEAL_MEAS_INTEGRABLE_CMUL; BEAL_BAND_INTEGRABLE_INV];
    ASM_SIMP_TAC[BEAL_MEAS_INTEGRABLE_SUM];
    MATCH_MP_TAC BEAL_MEAS_AE_OF_FORALL THEN X_GEN_TAC `u:real` THEN
    REWRITE_TAC[IN_UNIV] THEN COND_CASES_TAC THENL
     [SUBGOAL_THEN
       `sum s (\p. beal_sb_echo_profile D kappa E p ((kappa * &p / &2) * u)) =
        sum s (\p. if &p * (kappa * u) IN beal_band_set E
                   then log (&p) / &p * (&2 * inv u) else &0)`
      SUBST1_TAC THENL
       [ASM_SMT_TAC[SUM_EQ; BEAL_SB_ECHO_RESCALE];
        ALL_TAC] THEN
      REWRITE_TAC[GSYM SUM_RESTRICT_SET; SUM_RMUL] THEN
      ASM_SMT_TAC[REAL_LE_RMUL; REAL_LE_INV_EQ;
        BEAL_BAND_MEM_POS];
      ASM_SMT_TAC[SUM_POS_LE; BEAL_SB_ECHO_PROFILE_NONNEG]]]);;

type_invention_error := false;;
