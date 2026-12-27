(* ========================================================================= *)
(* The low-digit window. Across powers up to degree k the momenta stay near  *)
(* horizontal momentum 1/k per degree; the regularity of the scale data      *)
(* makes every test scale use the fundamental band L dilated by 1/k on this  *)
(* window (RH_RESONANCE_PROPAGATE_LOW_WINDOW_LOW).                           *)
(*                                                                           *)
(* Encoding. Pulse parameters p:num#real (rh_resonance_params q p) and       *)
(* windows w:real#real with trims and validity                               *)
(* rh_resonance_propagate_window q p w are those of                          *)
(* RH/rh_resonance_propagate_band.ml. The low window is the pair             *)
(* rh_resonance_propagate_low_window p; its validity is                      *)
(* RH_RESONANCE_PROPAGATE_LOW_WINDOW_VALID. Scales are those of              *)
(* RH/rh_primes_scale.ml: a scale is s:rh_scale with                         *)
(* rh_primes_scale q sa s, with rh_primes_scale_m s and the carriers         *)
(* rh_primes_band_carrier of rh_primes_scale_core s and                      *)
(* rh_primes_scale_l s. The theorems assume rh_resonance_params q p (and     *)
(* the validity of the scale).                                               *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_resonance_propagate_band.ml";;
needs "RH/rh_primes_scale.ml";;
needs "RH/rh_resonance_geometry_tactic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_resonance_propagate_low_window = new_definition
 `rh_resonance_propagate_low_window (p:num#real) =
    (&1 / &(rh_resonance_params_k p) - inv(rh_resonance_params_b p pow 4),
     &1 / &(rh_resonance_params_k p) + inv(rh_resonance_params_b p pow 4))`;;

let RH_RESONANCE_PROPAGATE_LOW_BAND_X_LEMMA = prove
 (`!q p. rh_resonance_params q p
         ==> &0 < inv(rh_resonance_params_b p) /\
             inv(rh_resonance_params_b p) <= &1 / &10000 /\
             inv(rh_resonance_params_b p) <= inv(&(rh_resonance_params_k p)) /\
             &(rh_resonance_params_k p) * inv(rh_resonance_params_b p) <= &1 /\
             &(rh_resonance_params_k p) * inv(&(rh_resonance_params_k p)) = &1 /\
             &0 < inv(&(rh_resonance_params_k p)) /\
             inv(&(rh_resonance_params_k p)) <= &1 / &2 /\
             &2 <= &(rh_resonance_params_k p) /\ &2 <= &q`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_GEOMETRY_TACTIC_BOUNDS) THEN
  ABBREV_TAC `b = rh_resonance_params_b p` THEN
  ABBREV_TAC `k = rh_resonance_params_k p` THEN
  SUBGOAL_THEN `&2 <= &k /\ &2 <= &q` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < b /\ &0 < &k` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LT_INV; REAL_MUL_RINV; REAL_LT_IMP_NZ] THEN
  ASM_SMT_TAC[REAL_LE_INV2; real_div; REAL_MUL_LID; REAL_LE_LDIV_EQ]);;

let RH_RESONANCE_PROPAGATE_LOW_BAND_POW_LEMMA = prove
 (`!x. &0 < x /\ x <= &1 / &10000
       ==> x pow 2 <= x * (&1 / &10000) /\ x pow 4 <= x pow 2 /\
           x pow 4 <= &1 /\ x pow 2 <= x /\
           &4 * x pow 7 <= x pow 4 /\ x pow 8 <= x pow 7 /\
           x pow 7 <= x pow 2 /\ x pow 4 <= x * (&1 / &10000)`,
  GEN_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  SUBGOAL_THEN `&0 <= x /\ x <= &1` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!m n. n <= m ==> x pow m <= x pow n` ASSUME_TAC THENL
   [ASM_MESON_TAC[REAL_POW_MONO_INV]; ALL_TAC] THEN
  SUBGOAL_THEN `x pow 2 <= x * (&1 / &10000)` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_POW_2; REAL_LE_LMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `x pow 3 <= x pow 1` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `x pow 4 <= x pow 2 /\ x pow 2 <= x pow 1 /\
                x pow 8 <= x pow 7 /\ x pow 7 <= x pow 2`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= x pow 4 /\ x pow 4 <= &1` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_LE; REAL_POW_1_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `x pow 3 * x pow 4 <= (&1 / &10000) * x pow 4` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_RMUL];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[REAL_POW_1]) THEN ASM_REAL_ARITH_TAC);;

let RH_RESONANCE_PROPAGATE_LOW_BAND_PROD_LEMMA = prove
 (`!a b c x. &0 <= a /\ a <= &1 /\ &0 <= b /\ b <= &1 /\
             &0 <= c /\ c <= &1 /\ &0 <= x
             ==> a * b * c * x <= x`,
  ASM_SMT_TAC[REAL_LE_TRANS; REAL_MUL_LID; REAL_LE_RMUL; REAL_LE_MUL]);;

let RH_RESONANCE_PROPAGATE_LOW_WINDOW_VALID = prove
 (`!q p. rh_resonance_params q p
         ==> rh_resonance_propagate_window q p
               (rh_resonance_propagate_low_window p)`,
  ASM_SMT_TAC[RH_RESONANCE_PROPAGATE_LOW_BAND_X_LEMMA; rh_resonance_propagate_window;
    rh_resonance_propagate_low_window; rh_resonance_params_eta; REAL_POW_INV;
      RH_RESONANCE_PROPAGATE_LOW_BAND_POW_LEMMA]);;

let RH_RESONANCE_PROPAGATE_LOW_WINDOW_DEST = prove
 (`!q p f.
        rh_resonance_params q p /\
        f IN rh_resonance_propagate_window_trims p
               (rh_resonance_propagate_low_window p) 0
        ==> &1 <= &10 * &(rh_resonance_params_k p) * f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_PROPAGATE_LOW_BAND_X_LEMMA) THEN
  UNDISCH_TAC `f IN rh_resonance_propagate_window_trims p
               (rh_resonance_propagate_low_window p) 0` THEN
  REWRITE_TAC[rh_resonance_propagate_window_trims; rh_resonance_propagate_low_window;
              IN_REAL_INTERVAL; REAL_MUL_LZERO; REAL_ADD_RID; REAL_SUB_RZERO;
              real_div; REAL_MUL_LID; GSYM REAL_POW_INV] THEN
  MP_TAC(SPEC `inv(rh_resonance_params_b p)` RH_RESONANCE_PROPAGATE_LOW_BAND_POW_LEMMA) THEN
  STRIP_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `x = inv(rh_resonance_params_b p)` THEN
  ABBREV_TAC `y = inv(&(rh_resonance_params_k p))` THEN
  ABBREV_TAC `k = &(rh_resonance_params_k p)` THEN
  SUBGOAL_THEN `k * (y - x pow 4) <= k * f` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `k * x pow 4 <= x pow 3` ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `4 = 1 + 3`; REAL_POW_ADD; REAL_POW_1; REAL_MUL_ASSOC] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `x pow 3 <= x` ASSUME_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_POW_1] THEN
    MATCH_MP_TAC REAL_POW_MONO_INV THEN
    REPEAT CONJ_TAC THEN TRY ARITH_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let RH_RESONANCE_PROPAGATE_LOW_WINDOW_OUT = prove
 (`!q p h.
        rh_resonance_params q p /\ h <= 4 * rh_resonance_params_k p
        ==> &1 / &(rh_resonance_params_k p) IN
            rh_resonance_propagate_window_trims p
              (rh_resonance_propagate_low_window p) h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_PROPAGATE_LOW_BAND_X_LEMMA) THEN
  REWRITE_TAC[rh_resonance_propagate_window_trims; rh_resonance_propagate_low_window;
              IN_REAL_INTERVAL; real_div; REAL_MUL_LID; GSYM REAL_POW_INV] THEN
  MP_TAC(SPEC `inv(rh_resonance_params_b p)` RH_RESONANCE_PROPAGATE_LOW_BAND_POW_LEMMA) THEN
  SUBGOAL_THEN `&h <= &4 * &(rh_resonance_params_k p)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_LE]; ALL_TAC] THEN
  ABBREV_TAC `x = inv(rh_resonance_params_b p)` THEN
  ABBREV_TAC `y = inv(&(rh_resonance_params_k p))` THEN
  ABBREV_TAC `k = &(rh_resonance_params_k p)` THEN
  SUBGOAL_THEN `&h * x pow 8 <= (&4 * k) * x pow 8` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `k * x pow 8 <= x pow 7` ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `8 = 1 + 7`; REAL_POW_ADD; REAL_POW_1; REAL_MUL_ASSOC] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let RH_RESONANCE_PROPAGATE_LOW_WINDOW_LOW = prove
 (`!q p sa s l f.
        rh_resonance_params q p /\ rh_primes_scale q sa s /\
        &(rh_primes_scale_m s) pow 100 <= rh_resonance_params_b p /\
        l IN rh_primes_band_carrier (rh_primes_scale_core s) /\
        f IN rh_resonance_propagate_window_trims p
               (rh_resonance_propagate_low_window p) 0
        ==> (l * f) * &(rh_resonance_params_k p) IN
            rh_primes_band_carrier (rh_primes_scale_l s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_PROPAGATE_LOW_BAND_X_LEMMA) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRIMES_SCALE_M_GE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRIMES_SCALE_B_LE_M) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRIMES_SCALE_B_POS) THEN
  SUBGOAL_THEN
   `abs(f - inv(&(rh_resonance_params_k p))) <=
    inv(rh_resonance_params_b p) pow 4`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_resonance_propagate_window_trims; rh_resonance_propagate_low_window;
     IN_REAL_INTERVAL; REAL_POW_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_primes_regular_l (rh_primes_scale_b s) (rh_primes_scale_m s) q
      (rh_primes_scale_l s) (rh_primes_scale_core s)`
  MP_TAC THENL [ASM_MESON_TAC[rh_primes_scale];
    ALL_TAC] THEN
  REWRITE_TAC[rh_primes_regular_l] THEN STRIP_TAC THEN
  ABBREV_TAC `m = rh_primes_scale_m s` THEN
  ABBREV_TAC `bs = rh_primes_scale_b s` THEN
  ABBREV_TAC `x = inv(rh_resonance_params_b p)` THEN
  ABBREV_TAC `y = inv(&(rh_resonance_params_k p))` THEN
  ABBREV_TAC `k = &(rh_resonance_params_k p)` THEN
  SUBGOAL_THEN `&1 / &bs <= l /\ l <= &bs` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_REAL_INTERVAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(l * f) * k IN
    euclideanreal interior_of rh_primes_band_carrier (rh_primes_scale_l s)`
  MP_TAC THENL
   [ALL_TAC; MESON_TAC[INTERIOR_OF_SUBSET; SUBSET]] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `l:real` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < l` ASSUME_TAC THENL
   [UNDISCH_TAC `&1 / &bs <= l` THEN
    MATCH_MP_TAC(REAL_ARITH `&0 < a ==> a <= l ==> &0 < l`) THEN
    MATCH_MP_TAC REAL_LT_DIV THEN REWRITE_TAC[REAL_OF_NUM_LT] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(l * f) * k - l = l * k * (f - y)` SUBST1_TAC THENL
   [UNDISCH_TAC `k * y = &1` THEN CONV_TAC REAL_RING; ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_MUL] THEN
  SUBGOAL_THEN `abs l = l /\ abs k = k` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= &m` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&m <= &m pow 100` ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_POW_1] THEN
    MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&m pow 100 * x <= &1` ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN REWRITE_TAC[GSYM real_div] THEN
    SUBGOAL_THEN `&0 < rh_resonance_params_b p` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &m pow 100` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
  SUBGOAL_THEN `&m * x <= &1` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `&m pow 100 * x` THEN ASM_SMT_TAC[REAL_LE_RMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(l * k * abs(f - y)) * &m pow 100 <=
                (&m * k * x pow 4) * &m pow 100` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL2; REAL_LE_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&m * k * x pow 4) * &m pow 100 =
                (&m * x) * (k * x) * (&m pow 100 * x) * x` SUBST_ALL_TAC THENL
   [REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_MUL; RH_RESONANCE_PROPAGATE_LOW_BAND_PROD_LEMMA]);;
