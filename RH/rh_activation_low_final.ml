(* ========================================================================= *)
(* Low sensors: conclusion. The low sensors give coverage and, through the   *)
(* transfer theorem, the initial activation tags (tag m certificates) used   *)
(* by the high sensors; installation cost and archimedean expenses satisfy   *)
(* the promised bounds by tuning the resolution.                             *)
(*                                                                           *)
(*   RH_ACTIVATION_LOW_SENSORS_LAW       the low sensor law (no constant     *)
(*                                       names its statement)                *)
(*                                                                           *)
(* Encoding (K = Q; RH/rh_activation_low_statement.ml,                       *)
(* RH/rh_activation_transfer_statement.ml). The transfer theorem is no       *)
(* hypothesis: the proof of RH_ACTIVATION_LOW_FINAL_ELIGIBLE cites the       *)
(* theorem RH_TRANSFER_TRANSFER (RH/rh_activation_transfer_main.ml, which    *)
(* this file also needs) at the ring Z (integer_ring, type :int) with the    *)
(* residue fields Z/p (integer_mod_ring p, carrier type :int). The phantom   *)
(* types of the low sensor law (those of the spectral algebras of            *)
(* rh_admissible) are then: the field type int of the residue fields and     *)
(* the carrier type of the spectral algebras produced by the transfer        *)
(* theorem,                                                                  *)
(*   (num#((real^2#real)->bool)#((idx->int)->bool)                           *)
(*      ->idx->(idx->num)->int)->bool                                        *)
(* (RH_TRANSFER_COMPACTNESS of RH/rh_activation_transfer_compactness.ml at   *)
(* labels idx, coefficients int and the stage type of the signals):          *)
(* rh_admissible quantifies over all fields and spectral algebras of the     *)
(* types of its two phantom arguments, and the proof (through                *)
(* RH_ACTIVATION_LOW_SENSORS_PASS of RH/rh_activation_low_test.ml) applies   *)
(* it to the spectral algebras of the transfer theorem, so the statement     *)
(* holds at these phantom types.                                             *)
(* Lemmas: RH_ACTIVATION_LOW_FINAL_TO_REAL (continuity of lib_ereal_to_real  *)
(* on finite values), _ELIGIBLE (rh_activation_high_eligible for the outputs *)
(* y j, by the transfer theorem), _AMPLE (an inequality of real arithmetic). *)
(* The validity of the sensor Bose system, RH_ACTIVATION_LOW_FINAL_BOSE,     *)
(* stands in RH/rh_activation_sensor_defs.ml.                                *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_activation_low_statement.ml";;
needs "RH/rh_activation_transfer_statement.ml";;
needs "RH/rh_pressure_mask_law.ml";;
needs "RH/rh_activation_low_expense.ml";;
needs "RH/rh_activation_low_test.ml";;
needs "RH/rh_activation_transfer_main.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_ACTIVATION_LOW_FINAL_TO_REAL = prove
 (`!(top:A topology) (f:A->lib_ereal) s.
        continuous_map (top,lib_ereal_topology) f /\
        (!x. x IN s ==> ?r. f x = lib_ereal r)
        ==> continuous_map (subtopology top s,euclideanreal)
                           (\x. lib_ereal_to_real (f x))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CONTINUOUS_MAP_ATPOINTOF] THEN
  X_GEN_TAC `a:A` THEN REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; IN_INTER] THEN
  STRIP_TAC THEN
  REWRITE_TAC[GSYM tendsto_real_def; GSYM LIB_EREAL_LIMIT_COE] THEN
  SUBGOAL_THEN `!x. x IN s
                    ==> lib_ereal (lib_ereal_to_real ((f:A->lib_ereal) x)) = f x`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[lib_ereal_to_real];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC LIMIT_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC `f:A->lib_ereal` THEN ASM_SMT_TAC[EVENTUALLY_ATPOINTOF; OPEN_IN_TOPSPACE;
    TOPSPACE_SUBTOPOLOGY; CONTINUOUS_MAP_FROM_SUBTOPOLOGY;
    CONTINUOUS_MAP_ATPOINTOF]);;

let RH_ACTIVATION_LOW_FINAL_ELIGIBLE = prove
 (`!(q:num) (sa:num#real) (s:rh_scale) (C:num) (V:(real^2)view) (J:idx->bool)
    (lows:idx->rh_low) (n:num) (y:num->idx->int)
    (S:rh_int_sensors) (rho:real) (j:num).
     rh_digit_prime q /\ rh_primes_scale q sa s /\
     FINITE (rh_view_carrier V) /\ FINITE J /\
     (!i. i IN J ==> rh_low q (rh_view_carrier V) (lows i)) /\
     rh_admissible q s C V J lows n y (:int)
       (:(num#((real^2#real)->bool)#((idx->int)->bool)->idx->(idx->num)->int)
         ->bool) /\
     &0 < rho /\
     (!i. i IN J ==> rh_activation_low_sensors_reaches S (lows i) rho) /\
     j < n
     ==> rh_activation_high_eligible s V S (y j)`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[rh_activation_high_eligible] THEN
  X_GEN_TAC `T':rh_int_sensors` THEN STRIP_TAC THEN
  EXISTS_TAC `rho:real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `v:num` THEN STRIP_TAC THEN X_GEN_TAC `x:real` THEN STRIP_TAC) THEN
  (SUBGOAL_THEN `prime v` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_primes_is_frob]; ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `T':rh_int_sensors`;
                 `V:(real^2)view`] RH_ACTIVATION_LOW_FINAL_BOSE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[rh_activation_sensors_over; INTEGER_RING; IN_UNIV];
    STRIP_TAC]) THEN
  (ABBREV_TAC `D = {P | P IN topspace rh_momentum_topology /\
                       rh_momentum_s P IN
                       IMAGE lib_ereal
                         (real_interval[exp(log x - rho),exp(log x + rho)])}`) THEN
  (MATCH_MP_TAC RH_BOSE_VTAG_MONO THEN
  EXISTS_TAC `\f. !P. P IN D
                      ==> lib_ereal_lt
                            (lib_ereal (lib_ereal_to_real (rh_momentum_s P) *
                                        (&3 / &4)))
                            (rh_pl_eval f P)` THEN
  CONJ_TAC) THENL
  [(MP_TAC(SPECL
   [`integer_ring`; `integer_mod_ring v`;
    `rh_activation_sensors_bose integer_ring T' V`;
    `ring_of_int (integer_mod_ring v)`; `v:num`; `rh_primes_scale_m s`;
    `(y:num->idx->int) j`; `rh_primes_scale_m s`; `D:momentum->bool`;
    `\P. lib_ereal_to_real (rh_momentum_s P) * (&3 / &4)`]
    (INST_TYPE [`:int`,`:A`; `:int`,`:K`] RH_TRANSFER_TRANSFER)) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; RING_HOMOMORPHISM_INTEGER_RING_OF_INT;
                  INTEGER_RING; IN_UNIV; LE_REFL]) THEN (SUBGOAL_THEN `0 < v` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `w:int` THEN ASM_SIMP_TAC[INTEGER_MOD_RING; IN_ELIM_THM] THEN
    ASM_SMT_TAC[INTEGER_MOD_RING_OF_INT; INT_REM_LT];
    REWRITE_TAC[INTEGER_MOD_RING_OF_INT; INTEGER_MOD_RING; INTEGER_RING_DIVIDES;
                INTEGER_RING_OF_NUM; INT_REM_EQ_0];
    (EXPAND_TAC "D" THEN MATCH_MP_TAC CLOSED_IN_COMPACT_SPACE THEN
  REWRITE_TAC[RH_MOMENTUM_COMPACT_SPACE] THEN
  MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAP_PREIMAGE THEN
  EXISTS_TAC `lib_ereal_topology` THEN REWRITE_TAC[RH_MOMENTUM_CONTINUOUS_S] THEN
  MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN
  REWRITE_TAC[LIB_EREAL_HAUSDORFF_SPACE] THEN
  MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `euclideanreal` THEN
  REWRITE_TAC[RH_MOMENTUM_CONTINUOUS_LIB_EREAL;
              COMPACT_IN_EUCLIDEANREAL_INTERVAL]); (MATCH_MP_TAC CONTINUOUS_MAP_REAL_RMUL THEN
  MATCH_MP_TAC RH_ACTIVATION_LOW_FINAL_TO_REAL THEN
  REWRITE_TAC[RH_MOMENTUM_CONTINUOUS_S] THEN EXPAND_TAC "D" THEN
  REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN MESON_TAC[]); (EXPAND_TAC "D" THEN REWRITE_TAC[IN_ELIM_THM; IN_IMAGE; IN_REAL_INTERVAL] THEN
  X_GEN_TAC `P:momentum` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `u:real` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[lib_ereal_to_real] THEN
  MATCH_MP_TAC REAL_LT_MUL THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  MATCH_MP_TAC REAL_LTE_TRANS THEN
  EXISTS_TAC `exp(log x - rho)` THEN ASM_REWRITE_TAC[REAL_EXP_POS_LT]); (X_GEN_TAC `P:momentum` THEN EXPAND_TAC "D" THEN
  REWRITE_TAC[IN_ELIM_THM; IN_IMAGE; IN_REAL_INTERVAL] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `u:real` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[lib_ereal_to_real] THEN
  SUBGOAL_THEN `&0 < u` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_EXP_POS_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(log(&v * u) - log(x * &v)) <= rho` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LOG_MUL; REAL_OF_NUM_LT] THEN
    SUBGOAL_THEN `log(exp(log x - rho)) <= log u /\ log u <= log(exp(log x + rho))`
    MP_TAC THENL
     [ASM_SMT_TAC[LOG_MONO_LE_IMP; REAL_EXP_POS_LT];
      REWRITE_TAC[LOG_EXP] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  INTRO_TAC "![A/sa] [ph/phi] *" THEN
  STRIP_TAC THEN MATCH_MP_TAC RH_ACTIVATION_LOW_SENSORS_PASS THEN
  MAP_EVERY EXISTS_TAC [`q:num`; `sa:num#real`; `T':rh_int_sensors`; `u:real`;
    `x * &v`; `rho:real`; `C:num`; `J:idx->bool`; `lows:idx->rh_low`; `n:num`;
    `A:((num#((real^2#real)->bool)#((idx->int)->bool)->idx->(idx->num)->int)
         ->bool)ring`;
    `alg:int->(num#((real^2#real)->bool)#((idx->int)->bool)->idx->(idx->num)->int)
         ->bool`] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
  MATCH_MP_TAC RH_ACTIVATION_LOW_SENSORS_REACHES_MONO THEN
  EXISTS_TAC `S:rh_int_sensors` THEN ASM_SIMP_TAC[])]);
   (X_GEN_TAC `f:pl` THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  X_GEN_TAC `Y:real^2` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `rh_momentum_of Y`) THEN
  REWRITE_TAC[RH_MOMENTUM_OF_S; RH_PL_EVAL_OF; lib_ereal_to_real;
              LIB_EREAL_LT] THEN
  ANTS_TAC THENL
   [EXPAND_TAC "D" THEN
    ASM_SMT_TAC[IN_IMAGE; RH_MOMENTUM_TOPOLOGY_TOPSPACE; RH_MOMENTUM_OF_S;
      IN_REAL_INTERVAL; EXP_LOG; REAL_EXP_MONO_LE];
    REAL_ARITH_TAC])]);;

let RH_ACTIVATION_LOW_FINAL_AMPLE = prove
 (`!n m b. &0 <= n /\ &1 <= m /\ &2 <= b
           ==> b pow 2 * (n * (m pow 2 * b pow 50)) + n <=
               n * (m pow 2 * b pow 60)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= m pow 2 * b pow 52` ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SMT_TAC[REAL_POW_LE_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `&2 <= b pow 8` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `&2 pow 8` THEN CONJ_TAC THENL
     [CONV_TAC REAL_RAT_REDUCE_CONV;
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `b pow 2 * (n * (m pow 2 * b pow 50)) + n =
                n * (m pow 2 * b pow 52 + &1) /\
                n * (m pow 2 * b pow 60) = n * ((m pow 2 * b pow 52) * b pow 8)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  TRANS_TAC REAL_LE_TRANS `(m pow 2 * b pow 52) * &2` THEN ASM_SMT_TAC[REAL_LE_LMUL]);;

let RH_ACTIVATION_LOW_SENSORS_LAW = prove
 (`!(q:num) (sa:num#real) (C:num).
      rh_digit_prime q
      ==> rh_primes_scale_large q sa
            (\s. !(a:A ring)
                  (pr:(A->real)#(plane_price#
                       (int->A)))
                  (V:(real^2)view) (J:idx->bool) (lows:idx->rh_low) (n:num)
                  (y:num->idx->int).
                   rh_pricing integer_ring a pr /\
                   FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
                   FINITE J /\
                   (!i. i IN J ==> rh_low q (rh_view_carrier V) (lows i)) /\
                   rh_admissible q s C V J lows n y (:int)
                     (:(num#((real^2#real)->bool)#((idx->int)->bool)->idx->
                        (idx->num)->int)->bool)
                   ==> ?S:rh_int_sensors.
                         rh_activation_sensors S /\
                         rh_activation_sensors_bar integer_ring a S V pr <=
                         rh_price_center a (rh_pricing_price pr) V +
                         rh_charge q J lows + &n /\
                         rh_activation_sensors_charged a S V pr
                           (&n * (&(rh_primes_scale_m s) pow 2 *
                                  &(rh_primes_scale_b s) pow 60)) /\
                         (!i. i IN J
                              ==> rh_activation_sensors_covers S
                                    (rh_low_x (lows i)) q
                                    (rh_low_v (lows i))) /\
                         (!j. j < n
                              ==> rh_activation_high_eligible s V S (y j)))`,
  (REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`log(&q)`; `rh_primes_scale_params_j sa * C`]
    RH_ACTIVATION_LOW_SENSORS_RESOLUTION_EVENTUALLY_TUNED) THEN
  DISCH_THEN(X_CHOOSE_TAC `b0:real`) THEN
  MATCH_MP_TAC RH_PRIMES_SCALE_LARGE_MONO THEN
  EXISTS_TAC `\s. b0 <= &(rh_primes_scale_b s)` THEN
  REWRITE_TAC[RH_PRIMES_SCALE_TENDSTO_B_REAL] THEN
  X_GEN_TAC `s:rh_scale` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `&(rh_primes_scale_b s)`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `eta_r:real` STRIP_ASSUME_TAC) THEN
  INTRO_TAC "!a pr V J lows n y" THEN STRIP_TAC THEN
  EXISTS_TAC `rh_activation_low_sensors_resolution_sensors eta_r J lows`) THEN
  (SUBGOAL_THEN `&(rh_primes_scale_m s) pow C =
                &(rh_primes_scale_b s) pow (rh_primes_scale_params_j sa * C)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_primes_scale; REAL_OF_NUM_POW; REAL_POW_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `rh_low_ok V n (J:idx->bool) (lows:idx->rh_low)
                 (&(rh_primes_scale_m s) pow 2 * &(rh_primes_scale_b s) pow 50)
                 (&(rh_primes_scale_m s) pow C)` ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [rh_admissible]);
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < eta_r` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_activation_low_sensors_resolution]; ALL_TAC]) THEN
  (SUBGOAL_THEN `rh_activation_low_sensors_resolution_tuned eta_r (log(&q))
                  (&(rh_primes_scale_m s) pow C) (&(rh_primes_scale_b s))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RH_ACTIVATION_LOW_SENSORS_RESOLUTION_SENSORS];
    ASM_SIMP_TAC[RH_ACTIVATION_LOW_SENSORS_RESOLUTION_COST];
    ASM_SMT_TAC[RH_ACTIVATION_LOW_SENSORS_RESOLUTION_CHARGED; RH_ACTIVATION_LOW_FINAL_AMPLE;
      RH_PRIMES_SCALE_M_GE; rh_primes_scale];
    ASM_SMT_TAC[RH_ACTIVATION_LOW_SENSORS_REACHES_COVERS; REAL_LE_POW_2;
      RH_ACTIVATION_LOW_SENSORS_RESOLUTION_REACHES];
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC RH_ACTIVATION_LOW_FINAL_ELIGIBLE THEN
    MAP_EVERY EXISTS_TAC
     [`q:num`; `sa:num#real`; `C:num`; `J:idx->bool`; `lows:idx->rh_low`;
      `n:num`; `eta_r pow 2`] THEN
    ASM_SMT_TAC[REAL_POW_LT; RH_ACTIVATION_LOW_SENSORS_RESOLUTION_REACHES]]));;
