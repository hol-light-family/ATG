(* ========================================================================= *)
(* The limiting regions for noise: the parameters ensure that the leading    *)
(* coefficient lead of the noise lines is minimized in slot j on the band of *)
(* that slot, with the terminal slot taking the tail.                        *)
(*                                                                           *)
(*   beal_sens_rate B n            the slope per unit large step             *)
(*   beal_sens_lead B n r          the varying part of the leading           *)
(*                                 coefficient of the costs                  *)
(*   beal_sens_region N B j        the region of activity (up to endpoints)  *)
(*   beal_sens_winner N B j r      the slot j is the winner at r: r is above *)
(*                                 the lower end of B and in the region of   *)
(*                                 j, and the lead of j is strictly the      *)
(*                                 least                                     *)
(* Theorems: BEAL_SENS_WINNER_INDEX, _WINNER_GT, _WINNER_MEM, _WINNER_LT     *)
(* (the conjuncts of beal_sens_winner); BEAL_SENS_RATE_POS, _LO_SUCC,        *)
(* _LO_MONO, _LO_BASE, _RATE_SUCC, _LEAD_SUCC; BEAL_SENS_REGION_CAST,        *)
(* _MEASURABLE_SET_REGION, _MEM_REGION, _REGION_SUBSET, _REGION_UNIQUE,      *)
(* _MEM_REGION_OF_MIN; BEAL_SENS_AE_WINNER (almost every r is below the      *)
(* lower end of B or has a winner); BEAL_SENS_INTEGRABLE_ON_REGION_INV,      *)
(* _INTEGRAL_REGION_INV (the integral of inv over the region of j is         *)
(* beal_sens_prob N B j / beal_band_lo B).                                   *)
(* Lemma: BEAL_SENS_EXISTS_MIN_LT (a function on an initial segment of the   *)
(* naturals has a least value).                                              *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - A slot is j:num with j < N + 1 and N is the first argument (as in       *)
(*   beal_sens_prob N B j); the terminal slot is N, the others are the j     *)
(*   with j < N. beal_sens_rate and beal_sens_lead take any natural number.  *)
(* - The closed half line from a is {r | a <= r}; the set of a band is       *)
(*   beal_band_set (half open).                                              *)
(* - beal_sens_winner N B j r is the conjunction of its three conditions and *)
(*   of the typing j < N + 1 (BEAL_SENS_WINNER_INDEX), so that a statement   *)
(*   with the hypothesis beal_sens_winner N B j r needs no separate bound on *)
(*   j and the existential of BEAL_SENS_AE_WINNER gives it.                  *)
(* - Measures are densities: the measure is beal_prof_log_haar, for almost   *)
(*   all r is beal_meas_ae, integrability on a set and the integral over a   *)
(*   set are beal_meas_integrable_on and beal_meas_integral_on (0 when not   *)
(*   integrable), the function 1/r is the constant inv; a measurable set is  *)
(*   real_lebesgue_measurable.                                               *)
(* - BEAL_SENS_LO_MONO: monotone is written out for m <= n.                  *)
(* - BEAL_SENS_MEASURABLE_SET_REGION, _MEM_REGION, _REGION_SUBSET,           *)
(*   _INTEGRABLE_ON_REGION_INV hold for every j:num and have no hypothesis   *)
(*   j < N + 1. BEAL_SENS_REGION_UNIQUE, _MEM_REGION_OF_MIN and              *)
(*   _INTEGRAL_REGION_INV have the bounds (the first is false without them:  *)
(*   the terminal region contains the later bands).                          *)
(* Inputs: Beal/beal_sensor_slots.ml (beal_sens_ratio, beal_sens_band_at,    *)
(* beal_sens_prob and their lemmas); Beal/beal_profile_band.ml and through   *)
(* it Beal/beal_profile_log_haar.ml, Beal/beal_lib_meas.ml,                  *)
(* Beal/beal_band.ml.                                                        *)
(* Proofs. BEAL_SENS_AE_WINNER: almost every r differs from the lower end    *)
(* of B and from the upper ends of all the bands                             *)
(* (BEAL_PROF_LOG_HAAR_NULL_SINGLETON, BEAL_MEAS_AE_FORALL_NUM); for such r  *)
(* above the lower end a least value of lead over the N + 1 slots            *)
(* (BEAL_SENS_EXISTS_MIN_LT) is a winner by BEAL_SENS_MEM_REGION_OF_MIN and  *)
(* BEAL_SENS_REGION_UNIQUE. BEAL_SENS_INTEGRAL_REGION_INV:                   *)
(* BEAL_PROF_LOG_HAAR_INTEGRAL_IOI_INV with BEAL_MEAS_INTEGRAL_SPIKE_SET for *)
(* the terminal slot, BEAL_BAND_INTEGRAL_INV for the others.                 *)
(* Arithmetic priority: real. Every index binder is annotated (j:num).       *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_sensor_slots.ml";;
needs "Beal/beal_profile_band.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The slope per unit large step and the leading coefficient.                *)
(* ------------------------------------------------------------------------- *)

(* The slope per unit large step *)
let beal_sens_rate = new_definition
 `beal_sens_rate (B:beal_band) (n:num) =
    beal_band_lo (beal_sens_band_at B n) / (&1 - beal_sens_ratio B)`;;

(* The varying part of the leading coefficient of the costs *)
let beal_sens_lead = new_definition
 `beal_sens_lead (B:beal_band) (n:num) (r:real) =
    beal_sens_rate B n / r - &n`;;

let BEAL_SENS_RATE_POS = prove
 (`!B (n:num). &0 < beal_sens_rate B n`,
  ASM_SMT_TAC[beal_sens_rate; REAL_LT_DIV; BEAL_BAND_POS; BEAL_SENS_RATIO_LT]);;

let BEAL_SENS_LO_SUCC = prove
 (`!B (n:num). beal_band_lo (beal_sens_band_at B (n + 1)) =
               beal_band_hi (beal_sens_band_at B n)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[BEAL_SENS_BAND_AT_LO; BEAL_SENS_BAND_AT_HI; REAL_POW_ADD;
              REAL_POW_1] THEN
  MP_TAC(SPECL [`beal_sens_ratio B`; `n:num`] REAL_POW_LT) THEN
  REWRITE_TAC[BEAL_SENS_RATIO_POS] THEN
  SPEC_TAC(`beal_sens_ratio B pow n`,`x:real`) THEN GEN_TAC THEN
  REWRITE_TAC[beal_sens_ratio] THEN
  MP_TAC(SPEC `B:beal_band` BEAL_BAND_POS) THEN
  MP_TAC(SPEC `B:beal_band` BEAL_BAND_HI_POS) THEN
  CONV_TAC REAL_FIELD);;

(* Monotone, written out *)
let BEAL_SENS_LO_MONO = prove
 (`!B (m:num) (n:num).
        m <= n
        ==> beal_band_lo (beal_sens_band_at B m) <=
            beal_band_lo (beal_sens_band_at B n)`,
  GEN_TAC THEN MATCH_MP_TAC TRANSITIVE_STEPWISE_LE THEN
  SIMP_TAC[REAL_LE_REFL; ADD1; BEAL_SENS_LO_SUCC; REAL_LT_IMP_LE;
    BEAL_BAND_LT] THEN REAL_ARITH_TAC);;

let BEAL_SENS_LO_BASE = prove
 (`!B (n:num). beal_band_lo B <= beal_band_lo (beal_sens_band_at B n)`,
  ASM_SMT_TAC[BEAL_SENS_LO_MONO; BEAL_SENS_BAND_AT_ZERO]);;

let BEAL_SENS_RATE_SUCC = prove
 (`!B (n:num). beal_sens_rate B (n + 1) =
               beal_sens_rate B n + beal_band_hi (beal_sens_band_at B n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_sens_rate; BEAL_SENS_LO_SUCC] THEN
  MP_TAC(SPECL [`B:beal_band`; `n:num`] BEAL_SENS_RATIO_BAND_AT) THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [beal_sens_ratio] THEN
  MP_TAC(SPEC_ALL BEAL_SENS_RATIO_LT) THEN
  MP_TAC(SPEC `beal_sens_band_at B n` BEAL_BAND_HI_POS) THEN
  CONV_TAC REAL_FIELD);;

let BEAL_SENS_LEAD_SUCC = prove
 (`!B (n:num) r.
        beal_sens_lead B (n + 1) r - beal_sens_lead B n r =
        beal_band_hi (beal_sens_band_at B n) / r - &1`,
  ASM_SMT_TAC[beal_sens_lead; BEAL_SENS_RATE_SUCC; real_div]);;

(* ------------------------------------------------------------------------- *)
(* The regions of activity.                                                  *)
(* ------------------------------------------------------------------------- *)

(* The region of activity (up to endpoints) *)
let beal_sens_region = new_definition
 `beal_sens_region (N:num) (B:beal_band) (j:num) =
    if j = N then {r | beal_band_lo (beal_sens_band_at B j) <= r}
    else beal_band_set (beal_sens_band_at B j)`;;

(* For j < N the region is the band of the slot *)
let BEAL_SENS_REGION_CAST = prove
 (`!(N:num) B (j:num).
        j < N
        ==> beal_sens_region N B j = beal_band_set (beal_sens_band_at B j)`,
  ASM_SMT_TAC[beal_sens_region]);;

(* The regions are measurable (for every j) *)
let BEAL_SENS_MEASURABLE_SET_REGION = prove
 (`!(N:num) B (j:num). real_lebesgue_measurable (beal_sens_region N B j)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_sens_region] THEN COND_CASES_TAC THEN
  REWRITE_TAC[BEAL_PROF_MEASURABLE_ICI; BEAL_BAND_MEASURABLE_SET]);;

(* Membership in a region (for every j) *)
let BEAL_SENS_MEM_REGION = prove
 (`!(N:num) B (j:num) r.
        r IN beal_sens_region N B j <=>
        beal_band_lo (beal_sens_band_at B j) <= r /\
        (~(j = N) ==> r < beal_band_hi (beal_sens_band_at B j))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_sens_region] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; BEAL_BAND_MEM_IFF]);;

(* The regions lie above the lower end of B (for every j) *)
let BEAL_SENS_REGION_SUBSET = prove
 (`!(N:num) B (j:num).
        beal_sens_region N B j SUBSET {r | beal_band_lo B <= r}`,
  ASM_SMT_TAC[BEAL_SENS_MEM_REGION; BEAL_SENS_LO_BASE]);;

let BEAL_SENS_REGION_UNIQUE = prove
 (`!(N:num) B (j:num) (k:num) r.
        j < N + 1 /\ k < N + 1 /\
        r IN beal_sens_region N B j /\ r IN beal_sens_region N B k
        ==> j = k`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `!(j:num) (k:num).
        j < k /\ k < N + 1 /\
        r IN beal_sens_region N B j /\ r IN beal_sens_region N B k
        ==> F`
   (fun th -> MESON_TAC[th; LT_CASES]) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[BEAL_SENS_MEM_REGION] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    MP_TAC)) THEN
  SUBGOAL_THEN `~(j = N:num)` (fun th -> REWRITE_TAC[th]) THENL
   [MAP_EVERY UNDISCH_TAC [`j < k:num`; `k < N + 1`] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`B:beal_band`; `j + 1`; `k:num`] BEAL_SENS_LO_MONO) THEN
  ASM_SMT_TAC[BEAL_SENS_LO_SUCC]);;

let BEAL_SENS_MEM_REGION_OF_MIN = prove
 (`!(N:num) B r (j:num).
        j < N + 1 /\
        beal_band_lo B < r /\
        (!n:num. ~(r = beal_band_hi (beal_sens_band_at B n))) /\
        (!k:num. k < N + 1 ==> beal_sens_lead B j r <= beal_sens_lead B k r)
        ==> r IN beal_sens_region N B j`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BEAL_SENS_MEM_REGION] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "he") (LABEL_TAC "hj")))) THEN
  SUBGOAL_THEN `&0 < r` ASSUME_TAC THENL
   [MP_TAC(SPEC `B:beal_band` BEAL_BAND_POS) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_CASES_TAC `j = 0` THENL
     [ASM_REWRITE_TAC[BEAL_SENS_BAND_AT_ZERO] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `?i:num. j = i + 1` (X_CHOOSE_THEN `i:num` SUBST_ALL_TAC) THENL
     [EXISTS_TAC `j - 1` THEN UNDISCH_TAC `~(j = 0)` THEN ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[BEAL_SENS_LO_SUCC] THEN
    USE_THEN "hj" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [UNDISCH_TAC `i + 1 < N + 1` THEN ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`B:beal_band`; `i:num`; `r:real`] BEAL_SENS_LEAD_SUCC) THEN
    DISCH_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `beal_band_hi (beal_sens_band_at B i) / r <= &1` MP_TAC THENL
     [ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN REAL_ARITH_TAC];
    DISCH_TAC THEN ASM_REWRITE_TAC[REAL_LT_LE] THEN
    USE_THEN "hj" (MP_TAC o SPEC `j + 1`) THEN
    ANTS_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`j < N + 1`; `~(j = N:num)`] THEN ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`B:beal_band`; `j:num`; `r:real`] BEAL_SENS_LEAD_SUCC) THEN
    DISCH_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `&1 <= beal_band_hi (beal_sens_band_at B j) / r` MP_TAC THENL
     [ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN REAL_ARITH_TAC]]);;

(* The slot j is the winner at r, with the typing of j *)
let beal_sens_winner = new_definition
 `beal_sens_winner (N:num) (B:beal_band) (j:num) (r:real) <=>
    j < N + 1 /\
    beal_band_lo B < r /\
    r IN beal_sens_region N B j /\
    (!k:num. k < N + 1 /\ ~(k = j)
             ==> beal_sens_lead B j r < beal_sens_lead B k r)`;;

(* The typing of j inside beal_sens_winner *)
let BEAL_SENS_WINNER_INDEX = prove
 (`!(N:num) B (j:num) r. beal_sens_winner N B j r ==> j < N + 1`,
  SIMP_TAC[beal_sens_winner]);;

let BEAL_SENS_WINNER_GT = prove
 (`!(N:num) B (j:num) r. beal_sens_winner N B j r ==> beal_band_lo B < r`,
  SIMP_TAC[beal_sens_winner]);;

let BEAL_SENS_WINNER_MEM = prove
 (`!(N:num) B (j:num) r.
        beal_sens_winner N B j r ==> r IN beal_sens_region N B j`,
  SIMP_TAC[beal_sens_winner]);;

let BEAL_SENS_WINNER_LT = prove
 (`!(N:num) B (j:num) r (k:num).
        beal_sens_winner N B j r /\ k < N + 1 /\ ~(k = j)
        ==> beal_sens_lead B j r < beal_sens_lead B k r`,
  SIMP_TAC[beal_sens_winner]);;

(* A function on an initial segment of the naturals has a least value *)
let BEAL_SENS_EXISTS_MIN_LT = prove
 (`!(f:num->real) (n:num).
        ?j. j < n + 1 /\ !k. k < n + 1 ==> f j <= f k`,
  GEN_TAC THEN INDUCT_TAC THENL
   [ASM_SMT_TAC[ADD_CLAUSES];
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let BEAL_SENS_AE_WINNER = prove
 (`!B (N:num).
        beal_meas_ae beal_prof_log_haar
          (\r. r < beal_band_lo B \/ ?j:num. beal_sens_winner N B j r)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC BEAL_MEAS_AE_MONO THEN
  EXISTS_TAC
   `\r. ~(r = beal_band_lo B) /\
        (!n:num. ~(r = beal_band_hi (beal_sens_band_at B n)))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_MEAS_AE_AND; BEAL_PROF_LOG_HAAR_NULL_SINGLETON;
      BEAL_MEAS_AE_FORALL_NUM];
    ALL_TAC] THEN
  X_GEN_TAC `r:real` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `r < beal_band_lo B` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`\k:num. beal_sens_lead B k r`; `N:num`]
    BEAL_SENS_EXISTS_MIN_LT) THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN ASM_SMT_TAC[beal_sens_winner;
    BEAL_SENS_MEM_REGION_OF_MIN; BEAL_SENS_REGION_UNIQUE]);;

(* inv is integrable on every region (for every j) *)
let BEAL_SENS_INTEGRABLE_ON_REGION_INV = prove
 (`!(N:num) B (j:num).
        beal_meas_integrable_on beal_prof_log_haar (beal_sens_region N B j)
                                inv`,
  ASM_SMT_TAC[BEAL_MEAS_INTEGRABLE_SUBSET;
    BEAL_PROF_LOG_HAAR_INTEGRABLE_ON_ICI_INV; BEAL_BAND_POS;
    BEAL_SENS_REGION_SUBSET; BEAL_SENS_MEASURABLE_SET_REGION]);;

let BEAL_SENS_INTEGRAL_REGION_INV = prove
 (`!(N:num) B (j:num).
        j < N + 1
        ==> beal_meas_integral_on beal_prof_log_haar (beal_sens_region N B j)
                                  inv =
            beal_sens_prob N B j / beal_band_lo B`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_sens_region; beal_sens_prob] THEN
  MP_TAC(SPECL [`beal_sens_ratio B`; `j:num`] REAL_POW_LT) THEN
  REWRITE_TAC[BEAL_SENS_RATIO_POS] THEN DISCH_TAC THEN
  COND_CASES_TAC THENL
   [MP_TAC(ISPECL
     [`beal_prof_log_haar`;
      `{r | beal_band_lo (beal_sens_band_at B j) <= r}`;
      `{r | beal_band_lo (beal_sens_band_at B j) < r}`; `inv:real->real`]
     BEAL_MEAS_INTEGRAL_SPIKE_SET) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC REAL_NEGLIGIBLE_SUBSET THEN
      EXISTS_TAC `{beal_band_lo (beal_sens_band_at B j)}` THEN
      ASM_SMT_TAC[REAL_NEGLIGIBLE_SING];
      DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
    SIMP_TAC[BEAL_PROF_LOG_HAAR_INTEGRAL_IOI_INV; BEAL_BAND_POS;
      BEAL_SENS_BAND_AT_LO] THEN
    MP_TAC(SPEC `B:beal_band` BEAL_BAND_POS) THEN
    UNDISCH_TAC `&0 < beal_sens_ratio B pow j` THEN CONV_TAC REAL_FIELD;
    REWRITE_TAC[BEAL_BAND_INTEGRAL_INV; beal_band_width;
                BEAL_SENS_BAND_AT_LO; BEAL_SENS_BAND_AT_HI] THEN
    UNDISCH_TAC `&0 < beal_sens_ratio B pow j` THEN
    SPEC_TAC(`beal_sens_ratio B pow j`,`x:real`) THEN GEN_TAC THEN
    REWRITE_TAC[beal_sens_ratio] THEN
    MP_TAC(SPEC `B:beal_band` BEAL_BAND_POS) THEN
    MP_TAC(SPEC `B:beal_band` BEAL_BAND_HI_POS) THEN
    CONV_TAC REAL_FIELD]);;

type_invention_error := false;;
