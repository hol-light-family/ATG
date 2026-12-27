(* ========================================================================= *)
(* Scheduling the three stages of the high sensor batches                    *)
(* (RH_ACTIVATION_HIGH_EVENTUALLY_SCHEDULES). The first and third stages     *)
(* use the surplus 8 log m, the second a surplus eps log m from a pool of    *)
(* at least c log m centers, enough to add ceil(A log m) new centers for     *)
(* any fixed A; the last stage uses m^3 centers. For every sufficiently      *)
(* large scale, the prime excess and the two density lower bounds give       *)
(* coverage at cost increment at most 3.                                     *)
(*                                                                           *)
(* Encoding (RH/rh_activation_high_schedule.ml; stages from                  *)
(* RH/rh_activation_high_seed.ml and RH/rh_activation_high_propagate.ml).    *)
(* Scale parameters are pairs P:num#real and scales s:rh_scale with the      *)
(* validity rh_primes_scale q P s (RH/rh_primes_scale.ml). For every         *)
(* sufficiently large scale is rh_primes_scale_large q P (for all valid s    *)
(* with b s >= some N); the scheduling property is                           *)
(* rh_activation_high_schedules q P s d C.                                   *)
(* The lemmas RH_SCHED_... are internal.                                     *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_activation_high_schedule.ml";;
needs "RH/rh_activation_high_seed.ml";;
needs "RH/rh_activation_high_propagate.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_SCHED_EXP_QUAD = prove
 (`!x. &0 <= x ==> x pow 2 / &4 <= exp x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `exp x = exp(x / &2) * exp(x / &2)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `(x / &2) * (x / &2)` THEN
  ASM_SMT_TAC[REAL_LE_MUL2; REAL_EXP_LE_X]);;

let RH_SCHED_SQRT_BOUND = prove
 (`!K L. &0 <= K /\ K pow 2 <= L ==> K * sqrt L <= L`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `sqrt L * sqrt L` THEN
  ASM_SMT_TAC[REAL_LE_RMUL; SQRT_POW_2; SQRT_MONO_LE; POW_2_SQRT;
    REAL_LE_POW_2]);;

let RH_SCHED_LOG_SQRT = prove
 (`!x. &1 <= x ==> log x <= &2 * sqrt x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= sqrt x` ASSUME_TAC THENL
   [MP_TAC(SPECL [`&1`; `x:real`] SQRT_MONO_LE) THEN
    ASM_REWRITE_TAC[SQRT_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `log x = &2 * log(sqrt x)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[LOG_SQRT; REAL_ARITH `&1 <= x ==> &0 < x`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `sqrt x - &1` LOG_LE) THEN
  ASM_SMT_TAC[]);;

let RH_SCHED_ABS_SQRT = prove
 (`!C L. &1 <= L ==> C * sqrt L <= abs C * L`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= sqrt L /\ sqrt L <= L` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SQRT_MONO_LE; SQRT_1; RH_SCHED_SQRT_BOUND];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `abs C * sqrt L` THEN
  ASM_SMT_TAC[REAL_LE_LMUL]);;

let RH_SCHED_CEIL = prove
 (`!x. &0 <= x ==> ?n. x <= &n /\ &n <= x + &1`,
  ASM_SMT_TAC[FLOOR_POS; FLOOR]);;

let RH_SCHED_E0 = prove
 (`!C J b. &1 <= J /\ &1 <= b /\ (&2 * J * (abs C + &8)) pow 2 <= b
           ==> (abs C + &8) * (J * log b) <= b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`&2 * J * (abs C + &8)`; `b:real`] RH_SCHED_SQRT_BOUND) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= J * (abs C + &8)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_LMUL; RH_SCHED_LOG_SQRT]);;

let RH_SCHED_E1 = prove
 (`!C c L m b h.
        &0 < c /\ &1 <= L /\ exp L = m /\ &0 < b /\ b <= m /\
        &0 <= h /\ h <= inv c * L /\ &16 / c <= m /\ (abs C + &8) * L <= b
        ==> &2 <= &8 * L /\ C * sqrt L + &8 * L <= b /\
            ((&8 * exp(--((&8 * L) / &2))) * h) * b pow 2 <= &1 / &2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    ASM_SMT_TAC[RH_SCHED_ABS_SQRT];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < m` ASSUME_TAC THENL
   [ASM_MESON_TAC[REAL_EXP_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `exp(--((&8 * L) / &2)) = inv(m pow 4)` SUBST1_TAC THENL
   [ASM_SMT_TAC[REAL_EXP_NEG; REAL_EXP_N];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < m pow 4 /\ &16 <= m * c` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_POW_LT; REAL_LE_LDIV_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `((&8 * inv(m pow 4)) * h) * b pow 2 =
                (&8 * h * b pow 2) / m pow 4` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < m pow 4` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(&8 * (inv c * m) * m pow 2) / m pow 4` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_DIV2_EQ; REAL_LE_LMUL; REAL_LE_MUL2; REAL_LE_TRANS;
     REAL_LE_INV_EQ; REAL_POW_LE; REAL_POW_LE2; REAL_EXP_LE_X];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&8 * (inv c * m) * m pow 2) / m pow 4 = &8 / (m * c)`
  SUBST1_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`&0 < m`; `&0 < c`] THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_LDIV_EQ]);;

let RH_SCHED_EXP_M4 = prove
 (`!m L. exp L = m ==> exp(--((&8 * L) / &2)) = inv(m pow 4)`,
  ASM_SMT_TAC[REAL_EXP_NEG; REAL_EXP_N]);;

let RH_SCHED_E2 = prove
 (`!C c Iv d L.
        &0 < c /\ &0 < Iv /\ &0 < d /\ &1 <= L /\
        &2 / (Iv * c / (&2 * d)) <= L /\
        ((abs C + &2) / (Iv * c / (&2 * d))) pow 2 <= L /\
        &144 * (&9 * d / Iv + &1) / (Iv * c / (&2 * d)) pow 2 <= L /\
        (abs C + &2) pow 2 <= L
        ==> ?gain n. &2 <= gain /\
                     C * sqrt L + gain + &2 <= (Iv * (c * L)) / d /\
                     &n * (&9 * exp(--(gain / &2))) <= &1 /\
                     C * sqrt L + &8 * L + &2 <= (Iv * &n) / d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `e = Iv * c / (&2 * d)` THEN
  SUBGOAL_THEN `&0 < e` ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN
    ASM_SIMP_TAC[REAL_LT_MUL; REAL_LT_DIV; REAL_ARITH `&0 < d ==> &0 < &2 * d`];
    ALL_TAC] THEN
  ABBREV_TAC `A = &9 * d / Iv` THEN
  SUBGOAL_THEN `&0 < A` ASSUME_TAC THENL
   [EXPAND_TAC "A" THEN
    ASM_SIMP_TAC[REAL_LT_MUL; REAL_LT_DIV; REAL_ARITH `&0 < &9`];
    ALL_TAC] THEN
  MP_TAC(SPEC `A * L` RH_SCHED_CEIL) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`e * L`; `n:num`] THEN
  SUBGOAL_THEN `&1 <= sqrt L` ASSUME_TAC THENL
   [MP_TAC(SPECL [`&1`; `L:real`] SQRT_MONO_LE) THEN ASM_REWRITE_TAC[SQRT_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `C * sqrt L + &2 <= e * L` ASSUME_TAC THENL
   [MP_TAC(SPECL [`(abs C + &2) / e`; `L:real`] RH_SCHED_SQRT_BOUND) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[real_div; GSYM REAL_MUL_ASSOC] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(abs C + &2) * sqrt L <= e * L` MP_TAC THENL
     [SUBGOAL_THEN `(abs C + &2) * sqrt L =
                    e * ((abs C + &2) * inv e * sqrt L)` SUBST1_TAC THENL
       [UNDISCH_TAC `&0 < e` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
      ASM_SMT_TAC[REAL_LE_LMUL];
      ALL_TAC] THEN
    SUBGOAL_THEN `C * sqrt L <= abs C * sqrt L` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LDIV_EQ];
    SUBGOAL_THEN `(Iv * (c * L)) / d = &2 * e * L` SUBST1_TAC THENL
     [EXPAND_TAC "e" THEN UNDISCH_TAC `&0 < d` THEN CONV_TAC REAL_FIELD;
      ASM_REAL_ARITH_TAC];
    REWRITE_TAC[REAL_EXP_NEG] THEN
    SUBGOAL_THEN `&0 < exp((e * L) / &2)` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_EXP_POS_LT]; ALL_TAC] THEN
    SUBGOAL_THEN `&n * (&9 * inv(exp((e * L) / &2))) =
                  (&9 * &n) / exp((e * L) / &2)` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < exp((e * L) / &2)` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_MUL_LID] THEN
    TRANS_TAC REAL_LE_TRANS `((e * L) / &2) pow 2 / &4` THEN CONJ_TAC THENL
     [ALL_TAC;
      ASM_SMT_TAC[RH_SCHED_EXP_QUAD; REAL_LE_MUL]] THEN
    SUBGOAL_THEN `&144 * (A + &1) <= L * e pow 2` ASSUME_TAC THENL
     [ASM_SMT_TAC[REAL_LE_LDIV_EQ; REAL_POW_LT];
      ALL_TAC] THEN
    SUBGOAL_THEN `(&144 * (A + &1)) * L <= (L * e pow 2) * L` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SMT_TAC[];
    SUBGOAL_THEN `(Iv * &n) / d >= &9 * L` MP_TAC THENL
     [ASM_SIMP_TAC[real_ge; REAL_LE_RDIV_EQ] THEN
      TRANS_TAC REAL_LE_TRANS `Iv * (A * L)` THEN
      CONJ_TAC THENL
       [EXPAND_TAC "A" THEN MATCH_MP_TAC(REAL_ARITH `x = y ==> x <= y`) THEN
        UNDISCH_TAC `&0 < Iv` THEN CONV_TAC REAL_FIELD;
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    MP_TAC(SPECL [`abs C + &2`; `L:real`] RH_SCHED_SQRT_BOUND) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `C * sqrt L <= abs C * sqrt L` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[real_ge] THEN ASM_REAL_ARITH_TAC]);;

let RH_SCHED_E3 = prove
 (`!Iv m L. &0 < Iv /\ &9 <= m /\ &2 / Iv <= m /\ exp L = m
           ==> m pow 3 * (&9 * exp(--((&8 * L) / &2))) <= &1 /\
               &2 * m pow 2 / m pow 3 <= Iv`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP RH_SCHED_EXP_M4) THEN
  SUBGOAL_THEN `&0 < m` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `m pow 3 * (&9 * inv(m pow 4)) = &9 / m` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < m` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN `&2 * m pow 2 / m pow 3 = &2 / m` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < m` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    ASM_SMT_TAC[REAL_LE_LDIV_EQ]]);;

let RH_SCHED_LARGE = prove
 (`!q P C d.
        0 < d
        ==> ?N. !s. rh_primes_scale q P s /\ N <= rh_primes_scale_b s
                ==> (&2 <= &8 * log(&(rh_primes_scale_m s)) /\
                     C * sqrt(log(&(rh_primes_scale_m s))) +
                     &8 * log(&(rh_primes_scale_m s)) <=
                     &(rh_primes_scale_b s) /\
                     ((&8 * exp(--((&8 * log(&(rh_primes_scale_m s))) / &2))) *
                      &(rh_primes_band_card (rh_primes_scale_h s))) *
                     &(rh_primes_scale_b s) pow 2 <= &1 / &2) /\
                    (?gain n.
                       &2 <= gain /\
                       C * sqrt(log(&(rh_primes_scale_m s))) + gain + &2 <=
                       (rh_activation_high_radius_inner
                          (rh_activation_high_scale_radius P) *
                        (rh_primes_scale_params_c P *
                         log(&(rh_primes_scale_m s)))) / &d /\
                       &n * (&9 * exp(--(gain / &2))) <= &1 /\
                       C * sqrt(log(&(rh_primes_scale_m s))) +
                       &8 * log(&(rh_primes_scale_m s)) + &2 <=
                       (rh_activation_high_radius_inner
                          (rh_activation_high_scale_radius P) * &n) / &d) /\
                    (&(rh_primes_scale_m s) pow 3 *
                     (&9 * exp(--((&8 * log(&(rh_primes_scale_m s))) / &2))) <=
                     &1 /\
                     &2 * &(rh_primes_scale_m s) pow 2 /
                     &(rh_primes_scale_m s) pow 3 <=
                     rh_activation_high_radius_inner
                       (rh_activation_high_scale_radius P))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `rh_primes_scale_params P` THENL
   [ALL_TAC; EXISTS_TAC `0` THEN ASM_REWRITE_TAC[rh_primes_scale]] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [rh_primes_scale_params]) THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_ACTIVATION_HIGH_RADIUS_INNER_POS o
    MATCH_MP RH_ACTIVATION_HIGH_SCALE_RADIUS) THEN
  ABBREV_TAC `c = rh_primes_scale_params_c P` THEN
  ABBREV_TAC `Iv = rh_activation_high_radius_inner
                     (rh_activation_high_scale_radius P)` THEN
  ABBREV_TAC `J = &(rh_primes_scale_params_j P)` THEN
  SUBGOAL_THEN `&0 < &d` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_LT]; ALL_TAC] THEN
  ABBREV_TAC `e = Iv * c / (&2 * &d)` THEN
  ABBREV_TAC
   `L0 = &1 + &2 / e + ((abs C + &2) / e) pow 2 +
         &144 * (&9 * &d / Iv + &1) / e pow 2 + (abs C + &2) pow 2` THEN
  SUBGOAL_THEN
   `&1 <= L0 /\ &2 / e <= L0 /\ ((abs C + &2) / e) pow 2 <= L0 /\
    &144 * (&9 * &d / Iv + &1) / e pow 2 <= L0 /\ (abs C + &2) pow 2 <= L0`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_POW_2; REAL_LE_DIV; REAL_LT_MUL; REAL_LT_DIV];
    ALL_TAC] THEN
  ABBREV_TAC `M0 = &16 / c + &9 + &2 / Iv` THEN
  SUBGOAL_THEN
    `&16 / c <= M0 /\ &9 <= M0 /\ &2 / Iv <= M0` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_DIV];
    ALL_TAC] THEN
  ABBREV_TAC `B0 = (&2 * J * (abs C + &8)) pow 2` THEN
  MP_TAC(SPEC `exp L0 + M0 + B0 + &2` REAL_ARCH_LT) THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `N:num` THEN
  X_GEN_TAC `s:rh_scale` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [rh_primes_scale]) THEN
  REWRITE_TAC[rh_primes_regular_h] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&(rh_primes_scale_m s) =
                &(rh_primes_scale_b s) pow rh_primes_scale_params_j P`
  ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_EQ] THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `b = &(rh_primes_scale_b s)` THEN
  ABBREV_TAC `m = &(rh_primes_scale_m s)` THEN
  SUBGOAL_THEN `B0 <= b /\ M0 <= b /\ exp L0 <= b /\ &2 <= b` STRIP_ASSUME_TAC
  THENL
   [ASM_SMT_TAC[REAL_LE_POW_2; REAL_EXP_POS_LT];
    ALL_TAC] THEN

  SUBGOAL_THEN `b <= m` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC LAND_CONV [GSYM REAL_POW_1] THEN
    MATCH_MP_TAC REAL_POW_MONO THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < m /\ &0 < b` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `log m = J * log b` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LOG_POW] THEN EXPAND_TAC "J" THEN REFL_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `L0 <= log b` ASSUME_TAC THENL
   [MP_TAC(SPECL [`exp L0`; `b:real`] LOG_MONO_LE_IMP) THEN
    ASM_REWRITE_TAC[REAL_EXP_POS_LT; LOG_EXP];
    ALL_TAC] THEN
  SUBGOAL_THEN `L0 <= log m` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `&1 * log b` THEN ASM_SMT_TAC[REAL_LE_RMUL];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RH_SCHED_E1; RH_SCHED_E0; EXP_LOG];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_SCHED_E2 THEN ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC;
    ASM_SMT_TAC[RH_SCHED_E3; EXP_LOG]]);;

let RH_ACTIVATION_HIGH_EVENTUALLY_SCHEDULES = prove
 (`!(q:num) (P:num#real) (C:real) (d:num).
        0 < d
        ==> rh_primes_scale_large q P
              (\s. rh_activation_high_schedules q P s d C)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_SCHED_LARGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  REWRITE_TAC[rh_primes_scale_large] THEN EXISTS_TAC `N:num` THEN
  X_GEN_TAC `s:rh_scale` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:rh_scale`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "h1")
    (CONJUNCTS_THEN2 (LABEL_TAC "h2") (LABEL_TAC "h3"))) THEN
  SUBGOAL_THEN `rh_primes_scale_params P` ASSUME_TAC THENL
   [ASM_MESON_TAC[rh_primes_scale]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_ACTIVATION_HIGH_SCALE_RADIUS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_ACTIVATION_HIGH_RADIUS_INNER_POS) THEN
  REWRITE_TAC[rh_activation_high_schedules] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `cost:(rh_activation_high_batch list)list->real` THEN
  DISCH_TAC THEN X_GEN_TAC `ell:real` THEN STRIP_TAC THEN
  (* Stage 1 *)
  MP_TAC(SPECL [`q:num`; `P:num#real`; `s:rh_scale`; `wa:num->real`;
                `wb:num->real`; `d:num`; `C:real`;
                `&8 * log(&(rh_primes_scale_m s))`;
                `cost:(rh_activation_high_batch list)list->real`]
    RH_ACTIVATION_HIGH_SEED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "h1" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `cap:real`
   (X_CHOOSE_THEN `hist1:(rh_activation_high_batch list)list`
     (X_CHOOSE_THEN `centers1:real->bool` STRIP_ASSUME_TAC))) THEN
  (* Stage 2 *)
  REMOVE_THEN "h2" (X_CHOOSE_THEN `gain:real`
    (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`q:num`; `P:num#real`; `s:rh_scale`; `cap:real`;
                `rh_activation_high_stage_first`;
                `rh_activation_high_stage_second`;
                `hist1:(rh_activation_high_batch list)list`;
                `centers1:real->bool`; `d:num`; `wa:num->real`;
                `wb:num->real`;
                `cost:(rh_activation_high_batch list)list->real`;
                `C:real`; `gain:real`]
    RH_ACTIVATION_HIGH_POOL_PROPAGATE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RH_ACTIVATION_HIGH_STAGE_FIRST_CAN_BACK] THEN
    TRANS_TAC REAL_LE_TRANS `(rh_activation_high_radius_inner
      (rh_activation_high_scale_radius P) * (rh_primes_scale_params_c P *
      log(&(rh_primes_scale_m s)))) / &d` THEN
    ASM_SMT_TAC[REAL_LE_DIV2_EQ; REAL_LE_LMUL];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`cost:(rh_activation_high_batch list)list->real`;
                `hist1:(rh_activation_high_batch list)list`;
                `rh_activation_high_stage_second`;
                `&9 * exp(--(gain / &2))`;
                `rh_activation_high_scale_radius P`; `cap:real`; `n:num`]
    RH_ACTIVATION_HIGH_GROW_POOL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `hist2:(rh_activation_high_batch list)list`
    (X_CHOOSE_THEN `centers2:real->bool` STRIP_ASSUME_TAC)) THEN
  (* Stage 3 *)
  MP_TAC(SPECL [`q:num`; `P:num#real`; `s:rh_scale`; `cap:real`;
                `rh_activation_high_stage_second`;
                `rh_activation_high_stage_third`;
                `hist2:(rh_activation_high_batch list)list`;
                `centers2:real->bool`; `d:num`; `wa:num->real`;
                `wb:num->real`;
                `cost:(rh_activation_high_batch list)list->real`;
                `C:real`; `&8 * log(&(rh_primes_scale_m s))`]
    RH_ACTIVATION_HIGH_POOL_PROPAGATE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RH_ACTIVATION_HIGH_STAGE_SECOND_CAN_BACK] THEN
    USE_THEN "h1" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`cost:(rh_activation_high_batch list)list->real`;
                `hist2:(rh_activation_high_batch list)list`;
                `rh_activation_high_stage_third`;
                `&9 * exp(--((&8 * log(&(rh_primes_scale_m s))) / &2))`;
                `rh_activation_high_scale_radius P`; `ell:real`;
                `rh_primes_scale_m s EXP 3`]
    RH_ACTIVATION_HIGH_GROW_COVERS) THEN
  SUBGOAL_THEN `0 < rh_primes_scale_m s` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_PRIMES_SCALE_B_POS; RH_PRIMES_SCALE_B_LE_M];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[EXP_EQ_0; ARITH_RULE `0 < n <=> ~(n = 0)`] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_POW] THEN
    TRANS_TAC REAL_LE_TRANS `&2 * &(rh_primes_scale_m s) pow 2 /
      &(rh_primes_scale_m s) pow 3` THEN
    REMOVE_THEN "h3" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[real_div; REAL_MUL_ASSOC] THEN
    REWRITE_TAC[GSYM real_div] THEN ASM_SIMP_TAC[REAL_LE_DIV2_EQ; REAL_POW_LT;
      REAL_OF_NUM_LT];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `hist3:(rh_activation_high_batch list)list`
    STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `hist3:(rh_activation_high_batch list)list` THEN
  ASM_SMT_TAC[REAL_OF_NUM_POW]);;
