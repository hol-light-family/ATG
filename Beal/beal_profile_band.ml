(* ========================================================================= *)
(* Bands and their profiles: a band is a band of frequencies in the sense    *)
(* of Beal/beal_profile_radial.ml (BEAL_BAND_IS_BAND), its logarithmic       *)
(* measure is its length (BEAL_BAND_LOG_HAAR_REAL), the integral of 1 / r    *)
(* over it is its width (BEAL_BAND_INTEGRAL_INV); the rectangular profile    *)
(* up and the profile lid with top t + c / r.                                *)
(*                                                                           *)
(*   beal_band_up bi a t      (:real->real)   the rectangular profile        *)
(*   beal_band_lid bi a t c r                 the profile with top height    *)
(*                                            t + c / r on the band          *)
(*                                                                           *)
(* Encoding. Bands are bi (Beal/beal_band.ml: the type beal_band); the set   *)
(* of a band is beal_band_set bi (half open); measures are densities, the    *)
(* logarithmic measure is beal_prof_log_haar, and that the measure of a      *)
(* band is finite is beal_meas_finite (BEAL_BAND_LOG_HAAR_LT_TOP); 1 / r     *)
(* written with the inverse is the constant inv. The theorems are            *)
(* BEAL_BAND_...; none of them is a name of Beal/beal_band.ml.               *)
(* BEAL_BAND_UP, BEAL_BAND_LID: the two functions unfolded.                  *)
(* Inputs: Beal/beal_band.ml (beal_band, beal_band_set, _lo, _hi, _len,      *)
(* _width); Beal/beal_profile_radial.ml (beal_prof_is_band,                  *)
(* beal_prof_window, beal_prof_rise) and through it beal_prof_log_haar       *)
(* (Beal/beal_profile_log_haar.ml) and the measure library                   *)
(* (Beal/beal_lib_meas.ml).                                                  *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_band.ml";;
needs "Beal/beal_profile_radial.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A band as a set of frequencies; its measure and the integral of 1 / r.    *)
(* ------------------------------------------------------------------------- *)

let BEAL_BAND_IS_BAND = prove
 (`!bi. beal_prof_is_band (beal_band_set bi)`,
  GEN_TAC THEN
  ASM_SMT_TAC[beal_prof_is_band; BEAL_BAND_MEM_IFF; beal_band_set;
    BEAL_PROF_MEASURABLE_ICO; BEAL_BAND_POS]);;

let BEAL_BAND_MEASURABLE_SET = prove
 (`!bi. real_lebesgue_measurable (beal_band_set bi)`,
  REWRITE_TAC[beal_band_set; BEAL_PROF_MEASURABLE_ICO]);;

let BEAL_BAND_LOG_HAAR_LT_TOP = prove
 (`!bi. beal_meas_finite beal_prof_log_haar (beal_band_set bi)`,
  SIMP_TAC[BEAL_PROF_IS_BAND_MASS_LT_TOP; BEAL_BAND_IS_BAND]);;

let BEAL_BAND_LOG_HAAR_REAL = prove
 (`!bi. beal_meas_real beal_prof_log_haar (beal_band_set bi) =
        beal_band_len bi`,
  ASM_SMT_TAC[beal_band_set; BEAL_BAND_LEN_EQ; BEAL_PROF_LOG_HAAR_REAL_ICO;
    BEAL_BAND_POS; BEAL_BAND_LT]);;

let BEAL_BAND_INTEGRABLE_INV = prove
 (`!bi. beal_meas_integrable_on beal_prof_log_haar (beal_band_set bi) inv`,
  GEN_TAC THEN MATCH_MP_TAC BEAL_MEAS_INTEGRABLE_SUBSET THEN
  ASM_SMT_TAC[BEAL_PROF_LOG_HAAR_INTEGRABLE_ON_ICI_INV; BEAL_BAND_POS;
    BEAL_BAND_MEASURABLE_SET; BEAL_BAND_MEM_IFF]);;

let BEAL_BAND_INTEGRAL_INV = prove
 (`!bi. beal_meas_integral_on beal_prof_log_haar (beal_band_set bi) inv =
        beal_band_width bi`,
  GEN_TAC THEN REWRITE_TAC[beal_band_set; beal_band_width] THEN
  MP_TAC(ISPECL
   [`beal_prof_log_haar`;
    `{r | beal_band_lo bi <= r /\ r < beal_band_hi bi}`;
    `real_interval[beal_band_lo bi,beal_band_hi bi]`; `inv:real->real`]
    BEAL_MEAS_INTEGRAL_SPIKE_SET) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC REAL_NEGLIGIBLE_SUBSET THEN
    EXISTS_TAC `{beal_band_hi bi}` THEN
    REWRITE_TAC[REAL_NEGLIGIBLE_SING; SUBSET; IN_UNION; IN_DIFF; IN_ELIM_THM;
                IN_REAL_INTERVAL; IN_SING] THEN
    REAL_ARITH_TAC;
    DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  ASM_SMT_TAC[BEAL_PROF_LOG_HAAR_INTEGRAL_ICC_INV; BEAL_BAND_POS;
    BEAL_BAND_LT]);;

(* ------------------------------------------------------------------------- *)
(* The profiles up and lid.                                                  *)
(* ------------------------------------------------------------------------- *)

(* The rectangular profile *)
let beal_band_up = new_definition
 `beal_band_up (bi:beal_band) (a:real) (t:real) =
    beal_prof_rise a t (beal_band_set bi)`;;

(* The profile with top height t + c / r on the band *)
let beal_band_lid = new_definition
 `beal_band_lid (bi:beal_band) (a:real) (t:real) (c:real) (r:real) =
    if r IN beal_band_set bi then max a (t + c / r) else a`;;

(* the two functions unfolded *)
let BEAL_BAND_UP = prove
 (`!bi a t. beal_band_up bi a t =
            (\r. if r IN beal_band_set bi then max a t else a)`,
  REWRITE_TAC[beal_band_up; BEAL_PROF_RISE]);;

let BEAL_BAND_LID = prove
 (`!bi a t c. beal_band_lid bi a t c =
              (\r. if r IN beal_band_set bi then max a (t + c / r) else a)`,
  REWRITE_TAC[FUN_EQ_THM; beal_band_lid]);;

let BEAL_BAND_UP_OF_MEM = prove
 (`!bi a t r. r IN beal_band_set bi ==> beal_band_up bi a t r = max a t`,
  SIMP_TAC[beal_band_up; beal_prof_rise]);;

let BEAL_BAND_UP_OF_NOT_MEM = prove
 (`!bi a t r. ~(r IN beal_band_set bi) ==> beal_band_up bi a t r = a`,
  SIMP_TAC[beal_band_up; beal_prof_rise]);;

let BEAL_BAND_WINDOW_UP = prove
 (`!bi a t. beal_prof_window a (beal_band_up bi a t)`,
  SIMP_TAC[beal_band_up; BEAL_PROF_IS_BAND_WINDOW_RISE; BEAL_BAND_IS_BAND]);;

let BEAL_BAND_INTEGRAL_UP = prove
 (`!bi a t.
        beal_meas_integral_on beal_prof_log_haar (:real)
          (\r. beal_band_up bi a t r - a) =
        beal_band_len bi * (max a t - a)`,
  REWRITE_TAC[beal_band_up; BEAL_PROF_INTEGRAL_RISE;
              BEAL_BAND_LOG_HAAR_REAL]);;

let BEAL_BAND_LID_OF_MEM = prove
 (`!bi a t c r. r IN beal_band_set bi
                ==> beal_band_lid bi a t c r = max a (t + c / r)`,
  SIMP_TAC[beal_band_lid]);;

let BEAL_BAND_LID_OF_NOT_MEM = prove
 (`!bi a t c r. ~(r IN beal_band_set bi) ==> beal_band_lid bi a t c r = a`,
  SIMP_TAC[beal_band_lid]);;

let BEAL_BAND_LID_LE = prove
 (`!bi a t c r.
        beal_band_lid bi a t c r <= max a (t + abs c / beal_band_lo bi)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_band_lid] THEN
  COND_CASES_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `x <= y ==> max a (t + x) <= max a (t + y)`) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [BEAL_BAND_MEM_IFF]) THEN
  ASSUME_TAC(SPEC_ALL BEAL_BAND_POS) THEN
  TRANS_TAC REAL_LE_TRANS `abs c / r` THEN
  ASM_SMT_TAC[REAL_LE_DIV2_EQ; real_div; REAL_LE_LMUL; REAL_LE_INV2]);;

let BEAL_BAND_WINDOW_LID = prove
 (`!bi a t c. beal_prof_window a (beal_band_lid bi a t c)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC BEAL_PROF_IS_BAND_WINDOW THEN
  MAP_EVERY EXISTS_TAC
   [`beal_band_set bi`; `max a (t + abs c / beal_band_lo bi)`] THEN
  SIMP_TAC[BEAL_BAND_IS_BAND; BEAL_BAND_LID_LE; BEAL_BAND_LID_OF_NOT_MEM] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[BEAL_BAND_LID] THEN MATCH_MP_TAC REAL_MEASURABLE_ON_CASES THEN
    ASM_SIMP_TAC[SET_RULE `{x:real | x IN s} = s`; BEAL_BAND_MEASURABLE_SET;
      REAL_MEASURABLE_ON_CONST; REAL_MEASURABLE_ON_MAX; REAL_MEASURABLE_ON_ADD;
      BEAL_PROF_MEASURABLE_DIV];
    SIMP_TAC[BEAL_BAND_LID_OF_MEM] THEN REAL_ARITH_TAC]);;

let BEAL_BAND_LID_ZERO = prove
 (`!bi a t. beal_band_lid bi a t (&0) = beal_band_up bi a t`,
  REWRITE_TAC[FUN_EQ_THM; beal_band_lid; beal_band_up; beal_prof_rise;
              real_div; REAL_MUL_LZERO; REAL_ADD_RID]);;

let BEAL_BAND_INTEGRAL_LID = prove
 (`!bi a t c.
        (!r. r IN beal_band_set bi ==> a <= t + c / r)
        ==> beal_meas_integral_on beal_prof_log_haar (:real)
              (\r. beal_band_lid bi a t c r - a) =
            beal_band_len bi * (t - a) + c * beal_band_width bi`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\r. beal_band_lid bi a t c r - a) =
    (\r. if r IN beal_band_set bi
         then (\r. (\r:real. t - a) r + (\r. c * inv r) r) r else &0)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[beal_band_lid];
    ALL_TAC] THEN
  REWRITE_TAC[BEAL_MEAS_INTEGRAL_RESTRICT; INTER_UNIV] THEN
  ASM_SMT_TAC[BEAL_MEAS_INTEGRABLE_CONST; BEAL_BAND_LOG_HAAR_LT_TOP;
    BEAL_MEAS_INTEGRABLE_CMUL; BEAL_BAND_INTEGRABLE_INV;
    BEAL_MEAS_INTEGRAL_ADD; BEAL_MEAS_INTEGRAL_CONST; BEAL_MEAS_INTEGRAL_CMUL;
    BEAL_BAND_LOG_HAAR_REAL; BEAL_BAND_INTEGRAL_INV]);;

type_invention_error := false;;
