(* ========================================================================= *)
(* Propagation using an installed pool. The union of the half cores of a     *)
(* pool of installed batches is a boost band; the two density bounds then    *)
(* give a surplus for adding an individual batch of the next stage far       *)
(* enough out (center sufficiently negative), for any history containing     *)
(* the pool (RH_ACTIVATION_HIGH_POOL_PROPAGATE).                             *)
(*                                                                           *)
(* Encoding. Radii, stages, batches, histories, rh_activation_high_pool and  *)
(* rh_activation_high_grow are those of RH/rh_activation_high_batch.ml and   *)
(* RH/rh_activation_high_repeat.ml; rh_activation_high_density,              *)
(* rh_activation_high_step, rh_activation_high_height and the radius         *)
(* rh_activation_high_scale_radius P those of                                *)
(* RH/rh_activation_high_schedule.ml and                                     *)
(* RH/rh_activation_high_parameters.ml; scales are s:rh_scale with           *)
(* rh_primes_scale q P s (RH/rh_primes_scale.ml), which is a hypothesis.     *)
(* The numbers b and m of a scale are &(rh_primes_scale_b s) and             *)
(* &(rh_primes_scale_m s); exp(-gain / 2) is written exp(--(gain / &2)),     *)
(* as in RH/rh_activation_high_schedule.ml.                                  *)
(* The lemmas RH_ACTIVATION_HIGH_PROPAGATE_... are internal.                 *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_activation_high_schedule.ml";;
needs "RH/rh_activation_high_repeat.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas: the boost band of a pool, small cutoffs, the window      *)
(* near zero, the two density bounds and the cheap remainder.                *)
(* ------------------------------------------------------------------------- *)

let RH_ACTIVATION_HIGH_PROPAGATE_BOOST = prove
 (`!r cap stage stage' hist centers.
        rh_activation_high_radius r /\
        rh_activation_high_pool r cap stage hist centers /\
        rh_activation_high_stage_can_back stage stage'
        ==> ?B. rh_primes_band B /\
                rh_primes_band_log_length B =
                rh_activation_high_radius_inner r * &(CARD centers) /\
                !t. t IN rh_primes_band_carrier B
                    ==> t <= exp cap /\
                        rh_activation_high_backed r hist stage' t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_ACTIVATION_HIGH_RADIUS_INNER_POS) THEN
  UNDISCH_TAC `rh_activation_high_pool r cap stage hist centers` THEN
  REWRITE_TAC[rh_activation_high_pool] THEN STRIP_TAC THEN
  ABBREV_TAC `w = rh_activation_high_radius_inner r` THEN
  EXISTS_TAC `IMAGE (\z. (exp(z - w / &2), exp(z + w / &2)))
                    (centers:real->bool)` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[rh_primes_band; FINITE_IMAGE; FORALL_IN_IMAGE;
      REAL_EXP_POS_LT; REAL_EXP_MONO_LT] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `z:real` THEN DISCH_TAC THEN
    X_GEN_TAC `y:real` THEN DISCH_TAC THEN
    REWRITE_TAC[PAIR_EQ; REAL_EXP_INJ; REAL_EXP_MONO_LE] THEN ASM_SMT_TAC[];
    REWRITE_TAC[rh_primes_band_log_length] THEN
    W(MP_TAC o PART_MATCH (lhs o rand) SUM_IMAGE o lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[PAIR_EQ; REAL_EXP_INJ] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[o_DEF; LOG_EXP;
      REAL_ARITH `(z + w / &2) - (z - w / &2) = w`; SUM_CONST] THEN
    REAL_ARITH_TAC;
    X_GEN_TAC `t:real` THEN
    REWRITE_TAC[RH_PRIMES_BAND_MEM_CARRIER; EXISTS_IN_IMAGE;
                IN_REAL_INTERVAL] THEN
    ASM_SMT_TAC[REAL_LE_TRANS; REAL_EXP_MONO_LE; rh_activation_high_backed;
      rh_activation_high_batch_stage; rh_activation_high_batch_half_core;
      rh_activation_high_batch_center; IN_REAL_INTERVAL]]);;

let RH_ACTIVATION_HIGH_PROPAGATE_LOWER = prove
 (`!B. rh_primes_band B
       ==> ?a. &0 < a /\ !t. t IN rh_primes_band_carrier B ==> a <= t`,
  GEN_TAC THEN REWRITE_TAC[rh_primes_band] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?a. &0 < a /\ !i:real#real. i IN B ==> a <= FST i`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `!i:real#real. i IN B ==> &0 < FST i` THEN
    UNDISCH_TAC `FINITE (B:real#real->bool)` THEN
    SPEC_TAC(`B:real#real->bool`,`B:real#real->bool`) THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    REWRITE_TAC[NOT_IN_EMPTY; FORALL_IN_INSERT] THEN CONJ_TAC THENL
     [EXISTS_TAC `&1` THEN REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_PRIMES_BAND_MEM_CARRIER; IN_REAL_INTERVAL]);;

let RH_ACTIVATION_HIGH_PROPAGATE_CUTOFF = prove
 (`!B m. rh_primes_band B
         ==> ?e. &0 < e /\
                 !x p. &0 < x /\ x < e /\ p IN rh_primes_band_primes B x
                       ==> m < p`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `a:real` STRIP_ASSUME_TAC o
    MATCH_MP RH_ACTIVATION_HIGH_PROPAGATE_LOWER) THEN
  SUBGOAL_THEN `&0 < &m + &1` ASSUME_TAC THENL
   [MP_TAC(SPEC `m:num` REAL_POS) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `a / (&m + &1)` THEN ASM_SIMP_TAC[REAL_LT_DIV] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[RH_PRIMES_BAND_MEM_PRIMES] THEN
  STRIP_TAC THEN REWRITE_TAC[GSYM NOT_LE] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x * &p`) THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `x < a / (&m + &1)` THEN ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `x * &p <= x * (&m + &1)` MP_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LMUL];
    ASM_REAL_ARITH_TAC]);;

let RH_ACTIVATION_HIGH_PROPAGATE_ENOUGH = prove
 (`!q P s B d wa wb C gain.
        rh_primes_scale q P s /\ rh_primes_band B /\ 0 < d /\
        rh_activation_high_density d wa /\ rh_activation_high_density d wb /\
        C * sqrt(log(&(rh_primes_scale_m s))) + gain + &2 <=
        rh_primes_band_log_length B / &d
        ==> ?e. &0 < e /\
                !x. &0 < x /\ x < e
                    ==> rh_activation_high_height q s d C + gain <=
                        &(rh_primes_scale_m s) *
                        rh_primes_band_weight (rh_primes_scale_core s) x wa +
                        rh_primes_band_weight B x wb`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRIMES_SCALE_M_GE) THEN
  SUBGOAL_THEN
   `rh_primes_band (rh_primes_scale_core s) /\
    log(&q) - &1 / &(rh_primes_scale_m s) pow 3 <=
    rh_primes_band_log_length (rh_primes_scale_core s)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_primes_scale; rh_primes_regular_l];
    ALL_TAC] THEN
  ABBREV_TAC `M = &(rh_primes_scale_m s)` THEN
  ABBREV_TAC `D = &d` THEN
  SUBGOAL_THEN `&2 <= M /\ &1 <= D` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `rh_activation_high_density d wa` THEN
  REWRITE_TAC[rh_activation_high_density] THEN
  DISCH_THEN(MP_TAC o SPECL [`rh_primes_scale_core s`;
                             `log(&q) / D - &1 / M`]) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [TRANS_TAC REAL_LTE_TRANS `(log(&q) - &1 / M pow 3) / D` THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN `(log(&q) - &1 / M pow 3) / D =
                    log(&q) / D - inv(M pow 3 * D)`
      SUBST1_TAC THENL
       [UNDISCH_TAC `&2 <= M` THEN UNDISCH_TAC `&1 <= D` THEN
        CONV_TAC REAL_FIELD;
        ALL_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH `y < x ==> a - x < a - y`) THEN
      REWRITE_TAC[real_div; REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LT_INV2 THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `&4 <= M * M` ASSUME_TAC THENL
       [MP_TAC(SPECL [`&2`; `M:real`; `&2`; `M:real`] REAL_LE_MUL2) THEN
        ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `M pow 3 * &1 <= M pow 3 * D /\ &4 * M <= (M * M) * M`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[REAL_LE_RMUL];
        ALL_TAC] THEN
      ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_LE_DIV2_EQ; REAL_ARITH `&1 <= D ==> &0 < D`]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e1:real` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `rh_activation_high_density d wb` THEN
  REWRITE_TAC[rh_activation_high_density] THEN
  DISCH_THEN(MP_TAC o SPECL [`B:real#real->bool`;
                             `rh_primes_band_log_length B / D - &1`]) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e2:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `min e1 e2` THEN ASM_REWRITE_TAC[REAL_LT_MIN] THEN
  X_GEN_TAC `x:real` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `log(&q) / D - &1 / M <=
    rh_primes_band_weight (rh_primes_scale_core s) x wa /\
    rh_primes_band_log_length B / D - &1 <= rh_primes_band_weight B x wb`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[rh_activation_high_height] THEN
  SUBGOAL_THEN
   `M * (log(&q) / D - &1 / M) <=
    M * rh_primes_band_weight (rh_primes_scale_core s) x wa`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `M * (&1 / M) = &1` MP_TAC THENL
   [UNDISCH_TAC `&2 <= M` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let RH_ACTIVATION_HIGH_PROPAGATE_WINDOW = prove
 (`!e r stage.
        &0 < e
        ==> ?z0. !z x. z <= z0 /\
                       x IN rh_activation_high_batch_window
                              (rh_activation_high_batch_mk stage z) r
                       ==> &0 < x /\ x < e`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `log e - r - &1` THEN
  ASM_SMT_TAC[RH_ACTIVATION_HIGH_BATCH_MEM_WINDOW;
    rh_activation_high_batch_center; LOG_MONO_LT]);;

let RH_ACTIVATION_HIGH_PROPAGATE_CHEAP = prove
 (`!U g. ?z1. !z. z <= z1 ==> exp z * U <= exp g`,
  REPEAT GEN_TAC THEN EXISTS_TAC `g - log(abs U + &1)` THEN
  X_GEN_TAC `z:real` THEN DISCH_TAC THEN
  TRANS_TAC REAL_LE_TRANS `exp z * (abs U + &1)` THEN
  ASM_SMT_TAC[REAL_EXP_POS_LE; REAL_LE_RMUL; REAL_EXP_MONO_LE;
    REAL_EXP_SUB; EXP_LOG; REAL_DIV_RMUL]);;

let RH_ACTIVATION_HIGH_POOL_PROPAGATE = prove
 (`!q P s cap stage stage' hist centers d wa wb
    (cost:(rh_activation_high_batch list)list->real) C gain.
        rh_primes_scale q P s /\
        rh_activation_high_pool (rh_activation_high_scale_radius P) cap stage
                                hist centers /\
        exp cap < &1 / &(rh_primes_scale_b s) /\
        0 < d /\
        rh_activation_high_density d wa /\ rh_activation_high_density d wb /\
        rh_activation_high_step P s wa wb (rh_activation_high_height q s d C)
                                cost /\
        rh_activation_high_stage_can_back stage stage' /\
        &2 <= gain /\
        C * sqrt(log(&(rh_primes_scale_m s))) + gain + &2 <=
        (rh_activation_high_radius_inner (rh_activation_high_scale_radius P) *
         &(CARD centers)) / &d
        ==> rh_activation_high_grow cost hist stage'
              (&9 * exp(--(gain / &2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `r = rh_activation_high_scale_radius P` THEN
  SUBGOAL_THEN `rh_activation_high_radius r` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_ACTIVATION_HIGH_SCALE_RADIUS; rh_primes_scale];
    ALL_TAC] THEN
  REWRITE_TAC[rh_activation_high_grow] THEN
  X_GEN_TAC `hist2:(rh_activation_high_batch list)list` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [rh_activation_high_step]) THEN
  DISCH_THEN(X_CHOOSE_THEN `U:real` (ASSUME_TAC o CONJUNCT2) o
    SPEC `hist2:(rh_activation_high_batch list)list`) THEN
  SUBGOAL_THEN `rh_activation_high_pool r cap stage hist2 centers`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_activation_high_pool];
    ALL_TAC] THEN
  MP_TAC(SPECL [`r:real`; `cap:real`; `stage:rh_activation_high_stage`;
                `stage':rh_activation_high_stage`;
                `hist2:(rh_activation_high_batch list)list`;
                `centers:real->bool`] RH_ACTIVATION_HIGH_PROPAGATE_BOOST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real#real->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `rh_primes_band (rh_primes_scale_core s) /\
    rh_primes_band_carrier (rh_primes_scale_core s) SUBSET
    rh_primes_band_carrier (rh_primes_scale_l s) /\
    rh_primes_band_carrier (rh_primes_scale_l s) SUBSET
    real_interval[&1 / &(rh_primes_scale_b s),&(rh_primes_scale_b s)]`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_primes_scale; rh_primes_regular_l];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `DISJOINT (rh_primes_band_carrier (rh_primes_scale_core s))
             (rh_primes_band_carrier B)`
  ASSUME_TAC THENL
   [REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY] THEN
    ASM_SMT_TAC[IN_REAL_INTERVAL];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_ACTIVATION_HIGH_PROPAGATE_ENOUGH) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e1:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`rh_primes_scale_core s`; `rh_primes_scale_m s`]
    RH_ACTIVATION_HIGH_PROPAGATE_CUTOFF) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e2:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`B:real#real->bool`; `rh_primes_scale_m s`]
    RH_ACTIVATION_HIGH_PROPAGATE_CUTOFF) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e3:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`min e1 (min e2 e3)`; `r:real`;
                `stage':rh_activation_high_stage`]
    RH_ACTIVATION_HIGH_PROPAGATE_WINDOW) THEN
  ASM_REWRITE_TAC[REAL_LT_MIN] THEN
  DISCH_THEN(X_CHOOSE_TAC `z2:real`) THEN
  MP_TAC(SPECL [`U:real`; `--(gain / &2)`]
    RH_ACTIVATION_HIGH_PROPAGATE_CHEAP) THEN
  DISCH_THEN(X_CHOOSE_TAC `z1:real`) THEN
  EXISTS_TAC `min z1 z2` THEN X_GEN_TAC `z:real` THEN
  REWRITE_TAC[REAL_LE_MIN] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`[rh_activation_high_batch_mk stage' z]`; `B:real#real->bool`;
    `gain:real`; `exp z`; `exp z`]) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[rh_activation_high_surplus; MEM; REAL_EXP_POS_LT;
     rh_activation_high_batch_scale; rh_activation_high_batch_center;
     rh_activation_high_batch_stage; IN_REAL_INTERVAL];
    ALL_TAC] THEN
  SIMP_TAC[LENGTH; ARITH; REAL_DIV_REFL; REAL_EXP_NZ; REAL_MUL_RID] THEN
  SUBGOAL_THEN `exp z * U <= exp(--(gain / &2))` MP_TAC THENL
   [ASM_SMT_TAC[]; REAL_ARITH_TAC]);;
