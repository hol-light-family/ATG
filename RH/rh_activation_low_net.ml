(* ========================================================================= *)
(* Low sensors, the profiles: straight tents placed along a logarithmic net  *)
(* (mesh eta_r^2) in the frequency band, with slope (1 + 4 eta_r) v; some    *)
(* tent reaches depth v at each point near the band, and every tent is       *)
(* positive only near the band.                                              *)
(*                                                                           *)
(* Encoding. A resolution is the real eta_r with                             *)
(* rh_activation_low_sensors_resolution eta_r                                *)
(* (RH/rh_activation_low_tune.ml) and a band is a set of intervals B with    *)
(* rh_primes_band B (RH/rh_primes_band.ml). Tents are those of               *)
(* RH/rh_activation_sensor_tent.ml and RH/rh_activation_low_near.ml.         *)
(*  - The index set of the net (an interval of B and a grid index) is the    *)
(*    finite set of idx rh_activation_low_sensors_resolution_index eta_r B   *)
(*    of the codes ixpair (ixpair (ixreal a) (ixreal b)) (Ixn n) with        *)
(*    (a,b) IN B and &n <= (log b - log a) / eta_r pow 2.                    *)
(*  - The center exp(log a + n eta_r^2) and the tent of the index j are      *)
(*    rh_activation_low_sensors_resolution_center eta_r j and                *)
(*    rh_activation_low_sensors_resolution_tent eta_r v j (0 < v is a        *)
(*    hypothesis of the lemmas). The center reads the interval endpoint and  *)
(*    the grid index off the code of j, and is positive for every j.         *)
(*                                                                           *)
(* The lemmas assume rh_activation_low_sensors_resolution eta_r,             *)
(* rh_primes_band B, &0 < v and j IN the index set;                          *)
(* RH_ACTIVATION_LOW_SENSORS_RESOLUTION_CEILING holds for every j. Further   *)
(* lemmas: RH_ACTIVATION_LOW_SENSORS_RESOLUTION_FINITE_INDEX (the index set  *)
(* is finite), _TENT (the tent is a tent) and _CENTER (the value of the      *)
(* center on a code). The lemmas RH_ACTIVATION_LOW_NET_... are internal.     *)
(*                                                                           *)
(* Priority: prioritize_real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_activation_low_near.ml";;
needs "RH/rh_activation_low_tune.ml";;
needs "RH/rh_primes_band.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The index set of the net, the centers and the tents.                      *)
(* ------------------------------------------------------------------------- *)

let rh_activation_low_sensors_resolution_index = new_definition
 `rh_activation_low_sensors_resolution_index (eta_r:real) (B:real#real->bool) =
        {ixpair (ixpair (ixreal a) (ixreal b)) (Ixn n) | a,b,n |
         (a,b) IN B /\ &n <= (log b - log a) / eta_r pow 2}`;;

let rh_activation_low_sensors_resolution_center = new_definition
 `rh_activation_low_sensors_resolution_center (eta_r:real) (j:idx) =
        exp(log(Re(@z. Ixc z = ixfst(ixfst j))) +
            &(@n. Ixn n = ixsnd j) * eta_r pow 2)`;;

let rh_activation_low_sensors_resolution_tent = new_definition
 `rh_activation_low_sensors_resolution_tent (eta_r:real) (v:real) (j:idx) =
        rh_activation_tent_near ((&1 + &4 * eta_r) * v) (v / eta_r)
          (rh_activation_low_sensors_resolution_center eta_r j)`;;

let RH_ACTIVATION_LOW_SENSORS_RESOLUTION_CENTER = prove
 (`!eta_r a b n.
        rh_activation_low_sensors_resolution_center eta_r
          (ixpair (ixpair (ixreal a) (ixreal b)) (Ixn n)) =
        exp(log a + &n * eta_r pow 2)`,
  REWRITE_TAC[rh_activation_low_sensors_resolution_center; TR_BASIC_IXPAIR;
              ixreal; TR_BASIC_IDX_INJ; RE_CX]);;

(* ------------------------------------------------------------------------- *)
(* Internal: grids of naturals, the index set as a union, the slopes; the    *)
(* centers lie in the band.                                                  *)
(* ------------------------------------------------------------------------- *)

let RH_ACTIVATION_LOW_NET_NUM_SEG = prove
 (`!x. &0 <= x
       ==> FINITE {n | &n <= x} /\ &(CARD {n | &n <= x}) <= x + &1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `k:num` o MATCH_MP FLOOR_POS) THEN
  SUBGOAL_THEN `{n | &n <= x} = {n | n <= k}` SUBST1_TAC THENL
   [ASM_SMT_TAC[REAL_LE_FLOOR; INTEGER_CLOSED; REAL_OF_NUM_LE];
    ASM_SMT_TAC[FINITE_NUMSEG_LE; CARD_NUMSEG_LE; FLOOR]]);;

let RH_ACTIVATION_LOW_NET_CARD_UNIONS_LE = prove
 (`!(g:A->B->bool) s. FINITE s /\ (!i. i IN s ==> FINITE(g i))
        ==> CARD(UNIONS(IMAGE g s)) <= nsum s (\i. CARD(g i))`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[IMAGE_CLAUSES; UNIONS_INSERT; UNIONS_0; CARD_CLAUSES;
           NSUM_CLAUSES; LE_REFL; FORALL_IN_INSERT] THEN
  ASM_SMT_TAC[CARD_UNION_LE; FINITE_UNIONS; FINITE_IMAGE;
    FORALL_IN_IMAGE]);;

let RH_ACTIVATION_LOW_NET_INDEX_UNIONS = prove
 (`!eta_r B. rh_activation_low_sensors_resolution_index eta_r B =
           UNIONS (IMAGE (\i. IMAGE (\n. ixpair (ixpair (ixreal (FST i))
                                                        (ixreal (SND i)))
                                                (Ixn n))
                                    {n | &n <= (log(SND i) - log(FST i)) /
                                               eta_r pow 2}) B)`,
  REWRITE_TAC[rh_activation_low_sensors_resolution_index; UNIONS_IMAGE;
              EXTENSION; IN_IMAGE; IN_ELIM_THM; EXISTS_PAIR_THM] THEN
  ASM_SMT_TAC[]);;

let RH_ACTIVATION_LOW_NET_RATIO_NONNEG = prove
 (`!eta_r B i. rh_primes_band B /\ i IN B
             ==> &0 <= (log(SND i) - log(FST i)) / eta_r pow 2`,
  ASM_SMT_TAC[rh_primes_band; REAL_LE_DIV; REAL_LE_POW_2; LOG_MONO_LE_IMP]);;

let RH_ACTIVATION_LOW_NET_SLOPE = prove
 (`!eta_r v. rh_activation_low_sensors_resolution eta_r /\ &0 < v
           ==> &0 < (&1 + &4 * eta_r) * v /\ (&1 + &4 * eta_r) * v < v / eta_r`,
  REWRITE_TAC[rh_activation_low_sensors_resolution] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN
    SUBGOAL_THEN `eta_r * (&1 + &4 * eta_r) < &1` ASSUME_TAC THENL
     [TRANS_TAC REAL_LET_TRANS `(&1 / &16) * (&5 / &4)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `((&1 + &4 * eta_r) * v) * eta_r = v * (eta_r * (&1 + &4 * eta_r))`
    SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    ASM_SIMP_TAC[REAL_LT_LMUL_EQ]]);;

let RH_ACTIVATION_LOW_NET_CENTER_MEM = prove
 (`!eta_r B j. rh_activation_low_sensors_resolution eta_r /\ rh_primes_band B /\
             j IN rh_activation_low_sensors_resolution_index eta_r B
             ==> rh_activation_low_sensors_resolution_center eta_r j IN
                 rh_primes_band_carrier B`,
  REWRITE_TAC[rh_activation_low_sensors_resolution_index; IN_ELIM_THM;
              rh_activation_low_sensors_resolution] THEN
  ASM_SMT_TAC[RH_ACTIVATION_LOW_SENSORS_RESOLUTION_CENTER;
    RH_PRIMES_BAND_MEM_CARRIER; IN_REAL_INTERVAL; rh_primes_band; REAL_POW_LT;
    REAL_LE_RDIV_EQ; REAL_LE_MUL; EXP_LOG; REAL_EXP_MONO_LE]);;

(* ------------------------------------------------------------------------- *)
(* Finiteness and size of the index set; factor bound; tents.                *)
(* ------------------------------------------------------------------------- *)

let RH_ACTIVATION_LOW_SENSORS_RESOLUTION_FINITE_INDEX = prove
 (`!eta_r B. rh_activation_low_sensors_resolution eta_r /\ rh_primes_band B
           ==> FINITE (rh_activation_low_sensors_resolution_index eta_r B)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[RH_ACTIVATION_LOW_NET_INDEX_UNIONS; FINITE_UNIONS;
              FORALL_IN_IMAGE] THEN
  ASM_SMT_TAC[FINITE_IMAGE; rh_primes_band; RH_ACTIVATION_LOW_NET_NUM_SEG;
    RH_ACTIVATION_LOW_NET_RATIO_NONNEG]);;

let RH_ACTIVATION_LOW_SENSORS_RESOLUTION_INDEX_CARD_LE = prove
 (`!eta_r B. rh_activation_low_sensors_resolution eta_r /\ rh_primes_band B
           ==> &(CARD (rh_activation_low_sensors_resolution_index eta_r B)) <=
               rh_primes_band_log_length B / eta_r pow 2 +
               &(rh_primes_band_card B)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(B:real#real->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[rh_primes_band]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN B
        ==> FINITE {n | &n <= (log(SND i) - log(FST i)) / eta_r pow 2} /\
            &(CARD {n | &n <= (log(SND i) - log(FST i)) / eta_r pow 2}) <=
            (log(SND i) - log(FST i)) / eta_r pow 2 + &1`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_ACTIVATION_LOW_NET_NUM_SEG; RH_ACTIVATION_LOW_NET_RATIO_NONNEG];
    ALL_TAC] THEN
  REWRITE_TAC[RH_ACTIVATION_LOW_NET_INDEX_UNIONS; rh_primes_band_log_length;
              rh_primes_band_card] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_ACTIVATION_LOW_NET_CARD_UNIONS_LE o
    rand o lhand o snd) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[FINITE_IMAGE]; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN
  MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z`) THEN
  ASM_SIMP_TAC[REAL_OF_NUM_SUM] THEN
  TRANS_TAC REAL_LE_TRANS `sum B (\i:real#real. (log(SND i) - log(FST i)) / eta_r
    pow 2 + &1)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[SUM_LE; CARD_IMAGE_LE];
    ASM_SIMP_TAC[SUM_ADD; real_div; SUM_RMUL; SUM_CONST; REAL_MUL_RID;
      REAL_LE_REFL]]);;

let RH_ACTIVATION_LOW_SENSORS_RESOLUTION_FACTOR_LE = prove
 (`!eta_r. rh_activation_low_sensors_resolution eta_r
         ==> &1 + &4 * eta_r <= &3 / &2`,
  REWRITE_TAC[rh_activation_low_sensors_resolution] THEN REAL_ARITH_TAC);;

let RH_ACTIVATION_LOW_SENSORS_RESOLUTION_TENT = prove
 (`!eta_r v j. rh_activation_low_sensors_resolution eta_r /\ &0 < v
             ==> rh_activation_tent
                   (rh_activation_low_sensors_resolution_tent eta_r v j)`,
  ASM_SMT_TAC[rh_activation_low_sensors_resolution_tent; RH_ACTIVATION_TENT_NEAR;
    RH_ACTIVATION_LOW_NET_SLOPE; rh_activation_low_sensors_resolution_center;
    REAL_EXP_POS_LT]);;

(* ------------------------------------------------------------------------- *)
(* The valid cut, the ceiling, the reach and the support of the tents.       *)
(* ------------------------------------------------------------------------- *)

let RH_ACTIVATION_LOW_SENSORS_RESOLUTION_VALID_CUT = prove
 (`!eta_r B v f j.
        rh_activation_low_sensors_resolution eta_r /\ rh_primes_band B /\
        &0 < v /\ &0 < f /\
        (!y. y IN rh_primes_band_carrier B ==> f <= y) /\
        j IN rh_activation_low_sensors_resolution_index eta_r B
        ==> rh_activation_tent_valid_cut
              (rh_activation_low_sensors_resolution_tent eta_r v j) (f / &2)`,
  ASM_SMT_TAC[RH_ACTIVATION_LOW_NET_SLOPE; RH_ACTIVATION_LOW_NET_CENTER_MEM;
    rh_activation_low_sensors_resolution_tent; RH_ACTIVATION_TENT_NEAR_VALID_CUT]);;

let RH_ACTIVATION_LOW_SENSORS_RESOLUTION_CEILING = prove
 (`!eta_r v j s.
        rh_activation_low_sensors_resolution eta_r /\ &0 < v
        ==> rh_activation_tent_w
              (rh_activation_low_sensors_resolution_tent eta_r v j) s <=
            ((&1 + &4 * eta_r) * v) * s`,
  ASM_SMT_TAC[RH_ACTIVATION_LOW_NET_SLOPE;
    rh_activation_low_sensors_resolution_tent; RH_ACTIVATION_TENT_W_NEAR;
    rh_activation_low_sensors_resolution_center; REAL_EXP_POS_LT; REAL_LE_MUL]);;

let RH_ACTIVATION_LOW_SENSORS_RESOLUTION_REACH = prove
 (`!eta_r B v x s.
        rh_activation_low_sensors_resolution eta_r /\ rh_primes_band B /\
        &0 < v /\ x IN rh_primes_band_carrier B /\ &0 < s /\
        abs(log s - log x) <= eta_r pow 2
        ==> ?j. j IN rh_activation_low_sensors_resolution_index eta_r B /\
                v * s <=
                rh_activation_tent_w
                  (rh_activation_low_sensors_resolution_tent eta_r v j) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < eta_r /\ eta_r <= &1 / &16` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[rh_activation_low_sensors_resolution]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_ACTIVATION_LOW_NET_SLOPE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `x IN rh_primes_band_carrier B` THEN
  REWRITE_TAC[RH_PRIMES_BAND_MEM_CARRIER; IN_REAL_INTERVAL; EXISTS_PAIR_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:real` (X_CHOOSE_THEN `b:real` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `&0 < a /\ a < b` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_primes_band];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (log x - log a) / eta_r pow 2` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_DIV; REAL_SUB_LE; LOG_MONO_LE_IMP];
    ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_TAC `k:num` o MATCH_MP FLOOR_POS) THEN
  MP_TAC(SPEC `(log x - log a) / eta_r pow 2` FLOOR) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC `ixpair (ixpair (ixreal a) (ixreal b)) (Ixn k)` THEN CONJ_TAC THENL
   [REWRITE_TAC[rh_activation_low_sensors_resolution_index; IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC [`a:real`; `b:real`; `k:num`] THEN
    ASM_SIMP_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS `(log x - log a) / eta_r pow 2` THEN
    ASM_SIMP_TAC[REAL_LE_DIV2_EQ; REAL_POW_LT] THEN
    MATCH_MP_TAC(REAL_ARITH `x <= y ==> x - a <= y - a`) THEN
    MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[rh_activation_low_sensors_resolution_tent] THEN
  MP_TAC(SPECL [`(&1 + &4 * eta_r) * v`; `v / eta_r`;
                `rh_activation_low_sensors_resolution_center eta_r
                   (ixpair (ixpair (ixreal a) (ixreal b)) (Ixn k))`;
                `s:real`; `&2 * eta_r pow 2`] RH_ACTIVATION_TENT_NEAR_REACH) THEN
  ASM_SIMP_TAC[RH_ACTIVATION_LOW_SENSORS_RESOLUTION_CENTER; REAL_EXP_POS_LT;
                  LOG_EXP] THEN
  SUBGOAL_THEN `v / eta_r * &2 * &2 * eta_r pow 2 = &4 * eta_r * v` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < eta_r` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `(&1 + &4 * eta_r) * v - &4 * eta_r * v = v`] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `x <= &1 / &256 ==> &2 * x <= &1`) THEN
    TRANS_TAC REAL_LE_TRANS `(&1 / &16) pow 2` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
      CONV_TAC REAL_RAT_REDUCE_CONV];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_RDIV_EQ; REAL_LT_LDIV_EQ; REAL_POW_LT]);;

let RH_ACTIVATION_LOW_SENSORS_RESOLUTION_SUPPORT = prove
 (`!eta_r B v j s.
        rh_activation_low_sensors_resolution eta_r /\ rh_primes_band B /\
        &0 < v /\ j IN rh_activation_low_sensors_resolution_index eta_r B /\
        &0 <= rh_activation_tent_w
                (rh_activation_low_sensors_resolution_tent eta_r v j) s
        ==> &0 < s /\
            ?x. x IN rh_primes_band_carrier B /\
                abs(log s - log x) <= &4 * eta_r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < eta_r /\ eta_r <= &1 / &16` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[rh_activation_low_sensors_resolution]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_ACTIVATION_LOW_NET_SLOPE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`(&1 + &4 * eta_r) * v`; `v / eta_r`;
                `rh_activation_low_sensors_resolution_center eta_r j`;
                `s:real`; `&4 * eta_r`] RH_ACTIVATION_TENT_NEAR_SUPPORT) THEN
  ASM_REWRITE_TAC[GSYM rh_activation_low_sensors_resolution_tent] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[rh_activation_low_sensors_resolution_center;
                REAL_EXP_POS_LT] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `v / eta_r * &4 * eta_r = &4 * v` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < eta_r` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    SUBGOAL_THEN `&2 * (&1 + &4 * eta_r) * v = (&2 + &8 * eta_r) * v`
    SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LT_RMUL THEN ASM_REAL_ARITH_TAC;
    ASM_SMT_TAC[RH_ACTIVATION_LOW_NET_CENTER_MEM]]);;
