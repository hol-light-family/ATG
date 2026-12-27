(* ========================================================================= *)
(* Low sensors: conclusion (general number field K). The low sensors give    *)
(* coverage and, through the transfer theorem, the initial activation tags   *)
(* (tag m certificates for the conjugate outputs) used by the high sensors;  *)
(* installation cost and archimedean expenses satisfy the promised bounds    *)
(* by tuning the resolution.                                                 *)
(*                                                                           *)
(* General version of RH/rh_activation_low_final.ml.                         *)
(*                                                                           *)
(*   ERH_ACTIVATION_LOW_SENSORS_LAW      the low sensor law (no constant     *)
(*                                       names its statement)                *)
(*                                                                           *)
(* Encoding (RH/erh_activation_low_statement.ml,                             *)
(* RH/rh_activation_transfer_statement.ml). The transfer theorem is no       *)
(* hypothesis: the proof of ERH_ACTIVATION_LOW_FINAL_ELIGIBLE cites the      *)
(* theorem RH_TRANSFER_TRANSFER (RH/rh_activation_transfer_main.ml, which    *)
(* this file also needs) at the types of its use in the proof: the           *)
(* coefficient type N of the local integers tr_arith_fin_place_whole kh v    *)
(* with the residue fields tr_arith_fin_place_residue_field kh v (carrier    *)
(* type N->bool: cosets). The phantom types of the low sensor law are then:  *)
(* the number field type N, the pricing field type A, the field type         *)
(* N->bool of the residue fields and the carrier type of the spectral        *)
(* algebras of the transfer theorem,                                         *)
(*   (num#((real^2#real)->bool)#((idx->N)->bool)->idx->(idx->num)->N)->bool  *)
(* (coefficients N): erh_admissible quantifies over all fields and spectral  *)
(* algebras of the types of its two phantom arguments, and the proof         *)
(* (through ERH_ACTIVATION_LOW_SENSORS_PASS of                               *)
(* RH/erh_activation_low_test.ml) applies it to the spectral algebras of     *)
(* the transfer theorem, so the statement holds at these phantom types.      *)
(* The lemma ERH_ACTIVATION_LOW_FINAL_ELIGIBLE is internal (the transfer     *)
(* theorem at the local integers of the place, unramified by                 *)
(* erh_primes_is_frob, with the residue map; surjectivity of the residue     *)
(* map is ERH_ACTIVATION_LOW_FINAL_RESIDUE_SURJ).                            *)
(* RH_ACTIVATION_LOW_FINAL_BOSE (Bose validity), _TO_REAL (continuity of     *)
(* lib_ereal_to_real) and _AMPLE of RH/rh_activation_low_final.ml do not     *)
(* depend on K and are used here.                                            *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/erh_activation_low_statement.ml";;
needs "RH/rh_activation_transfer_statement.ml";;
needs "RH/rh_pressure_mask_law.ml";;
needs "RH/erh_activation_low_expense.ml";;
needs "RH/erh_activation_low_test.ml";;
needs "RH/rh_activation_low_final.ml";;
needs "RH/rh_activation_transfer_main.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ERH_ACTIVATION_LOW_FINAL_RESIDUE_SURJ = prove
 (`!(kh:N ring) v.
        number_field kh /\ v IN tr_arith_fin_place kh
        ==> !c. c IN ring_carrier (tr_arith_fin_place_residue_field kh v)
                ==> ?w. w IN ring_carrier (tr_arith_fin_place_whole kh v) /\
                        tr_arith_fin_place_residue kh v w = c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`kh:N ring`; `v:N->bool`] TR_ARITH_FIN_PLACE_WHOLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[tr_arith_fin_place_residue_field;
              tr_arith_fin_place_residue] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP QUOTIENT_RING_CARRIER
                  (MATCH_MP MAXIMAL_IMP_RING_IDEAL th)]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]);;

let ERH_ACTIVATION_LOW_FINAL_ELIGIBLE = prove
 (`!(kh:N ring) (Q:(N)erh_digit_prime_data) (sa:num#real) (s:rh_scale)
    (C:num) (V:(real^2)view) (J:idx->bool) (lows:idx->(N)erh_low) (n:num)
    (y:num->idx->N) (S:(idx,N)rh_activation_sensors) (rho:real) (h:N->N)
    (j:num).
     erh_digit_prime kh Q /\ rh_primes_scale (erh_digit_prime_q Q) sa s /\
     FINITE (rh_view_carrier V) /\ FINITE J /\
     (!i. i IN J ==> erh_low kh Q (rh_view_carrier V) (lows i)) /\
     erh_admissible kh Q s C V J lows n y (:N->bool)
       (:(num#((real^2#real)->bool)#((idx->N)->bool)->idx->(idx->num)->N)
         ->bool) /\
     &0 < rho /\
     (!i. i IN J ==> erh_activation_low_sensors_reaches S (lows i) rho) /\
     h IN group_carrier(galois_group(subfield_generated kh {},kh) I) /\
     j < n
     ==> erh_activation_high_eligible kh s
           (group_inv(galois_group(subfield_generated kh {},kh) I) h)
           V S (\e. h (y j e))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ERH_DIGIT_PRIME_NUMBER_FIELD) THEN
  REWRITE_TAC[erh_activation_high_eligible] THEN
  X_GEN_TAC `T':(idx,N)rh_activation_sensors` THEN STRIP_TAC THEN
  EXISTS_TAC `rho:real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `v:N->bool` THEN STRIP_TAC THEN
  X_GEN_TAC `x:real` THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [erh_primes_is_frob]) THEN
  SUBGOAL_THEN `0 < tr_arith_fin_place_res_prime (kh:N ring) v`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`kh:N ring`; `v:N->bool`] TR_ARITH_FIN_PLACE_WHOLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `rh_activation_sensors_over (tr_arith_fin_place_whole (kh:N ring) v)
      (rh_view_carrier (V:(real^2)view)) (T':(idx,N)rh_activation_sensors)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_activation_sensors_over;
     TR_ARITH_FIN_PLACE_INTEGERS_IN_WHOLE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`tr_arith_fin_place_whole (kh:N ring) v`;
                 `T':(idx,N)rh_activation_sensors`; `V:(real^2)view`]
    RH_ACTIVATION_LOW_FINAL_BOSE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!e. e IN rh_view_carrier (V:(real^2)view)
        ==> (h:N->N) ((y:num->idx->N) j e) IN
            ring_carrier (tr_arith_fin_place_whole kh v)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_ARITH_FIN_PLACE_INTEGERS_IN_WHOLE;
     ERH_ACTIVATION_LOW_TEST_GALOIS_INTEGERS; erh_admissible; erh_width_le];
    ALL_TAC] THEN
  ABBREV_TAC `D = {P | P IN topspace rh_momentum_topology /\
                       rh_momentum_s P IN
                       IMAGE lib_ereal
                         (real_interval[exp(log x - rho),
                                        exp(log x + rho)])}` THEN
  MATCH_MP_TAC RH_BOSE_VTAG_MONO THEN
  EXISTS_TAC `\f. !P. P IN D
                      ==> lib_ereal_lt
                            (lib_ereal (lib_ereal_to_real (rh_momentum_s P) *
                                        (&3 / &4)))
                            (rh_pl_eval f P)` THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL
     [`tr_arith_fin_place_whole (kh:N ring) v`;
      `tr_arith_fin_place_residue_field (kh:N ring) v`;
      `rh_activation_sensors_bose (tr_arith_fin_place_whole (kh:N ring) v)
         (T':(idx,N)rh_activation_sensors) V`;
      `tr_arith_fin_place_residue (kh:N ring) v`;
      `tr_arith_fin_place_res_prime (kh:N ring) v`; `rh_primes_scale_m s`;
      `\e. (h:N->N) ((y:num->idx->N) j e)`; `rh_primes_scale_m s`;
      `D:momentum->bool`;
      `\P. lib_ereal_to_real (rh_momentum_s P) * (&3 / &4)`]
      (INST_TYPE [`:N`,`:A`; `:N->bool`,`:K`] RH_TRANSFER_TRANSFER)) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[LE_REFL] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC ERH_ACTIVATION_LOW_FINAL_RESIDUE_SURJ THEN
      ASM_REWRITE_TAC[];
      ASM_SMT_TAC[TR_ARITH_FIN_PLACE_RES_PRIME_DVD_WHOLE];
      EXPAND_TAC "D" THEN MATCH_MP_TAC CLOSED_IN_COMPACT_SPACE THEN
      REWRITE_TAC[RH_MOMENTUM_COMPACT_SPACE] THEN
      MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAP_PREIMAGE THEN
      ASM_SMT_TAC[RH_MOMENTUM_CONTINUOUS_S; COMPACT_IN_IMP_CLOSED_IN;
        LIB_EREAL_HAUSDORFF_SPACE; IMAGE_COMPACT_IN;
        RH_MOMENTUM_CONTINUOUS_LIB_EREAL; COMPACT_IN_EUCLIDEANREAL_INTERVAL];
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_RMUL THEN
      MATCH_MP_TAC RH_ACTIVATION_LOW_FINAL_TO_REAL THEN
      REWRITE_TAC[RH_MOMENTUM_CONTINUOUS_S] THEN EXPAND_TAC "D" THEN
      REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN MESON_TAC[];
      EXPAND_TAC "D" THEN
      REWRITE_TAC[IN_ELIM_THM; IN_IMAGE; IN_REAL_INTERVAL] THEN
      ASM_SMT_TAC[lib_ereal_to_real; REAL_EXP_POS_LT];
      X_GEN_TAC `P:momentum` THEN EXPAND_TAC "D" THEN
      REWRITE_TAC[IN_ELIM_THM; IN_IMAGE; IN_REAL_INTERVAL] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `u:real` STRIP_ASSUME_TAC)) THEN
      ASM_REWRITE_TAC[lib_ereal_to_real] THEN
      SUBGOAL_THEN `&0 < u` ASSUME_TAC THENL
       [ASM_SMT_TAC[REAL_EXP_POS_LT];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `abs(log(&(tr_arith_fin_place_res_prime (kh:N ring) v) * u) -
            log(x * &(tr_arith_fin_place_res_prime kh v))) <= rho`
      ASSUME_TAC THENL
       [ASM_SIMP_TAC[LOG_MUL; REAL_OF_NUM_LT] THEN
        SUBGOAL_THEN
         `log(exp(log x - rho)) <= log u /\ log u <= log(exp(log x + rho))`
        MP_TAC THENL
         [ASM_SMT_TAC[LOG_MONO_LE_IMP; REAL_EXP_POS_LT];
          REWRITE_TAC[LOG_EXP] THEN REAL_ARITH_TAC];
        ALL_TAC] THEN
      INTRO_TAC "![A/sa] [ph/phi] *" THEN
      STRIP_TAC THEN MATCH_MP_TAC ERH_ACTIVATION_LOW_SENSORS_PASS THEN
      ASM_SMT_TAC[ERH_ACTIVATION_LOW_SENSORS_REACHES_MONO]];
    X_GEN_TAC `f:pl` THEN REWRITE_TAC[] THEN DISCH_TAC THEN
    X_GEN_TAC `Y:real^2` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `rh_momentum_of Y`) THEN
    REWRITE_TAC[RH_MOMENTUM_OF_S; RH_PL_EVAL_OF; lib_ereal_to_real;
                LIB_EREAL_LT] THEN
    ANTS_TAC THENL
     [EXPAND_TAC "D" THEN
      ASM_SMT_TAC[IN_IMAGE; RH_MOMENTUM_TOPOLOGY_TOPSPACE; RH_MOMENTUM_OF_S;
        IN_REAL_INTERVAL; EXP_LOG;
        REAL_EXP_MONO_LE];
      REAL_ARITH_TAC]]);;

let ERH_ACTIVATION_LOW_SENSORS_LAW = prove
 (`!(kh:N ring) (Q:(N)erh_digit_prime_data) (sa:num#real) (C:num).
      erh_digit_prime kh Q
      ==> rh_primes_scale_large (erh_digit_prime_q Q) sa
            (\s. !(a:A ring)
                  (pr:(A->real)#(plane_price#
                       (N->A)))
                  (V:(real^2)view) (J:idx->bool) (lows:idx->(N)erh_low)
                  (n:num) (y:num->idx->N).
                   rh_pricing (ring_of_integers kh) a pr /\
                   FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
                   FINITE J /\
                   (!i. i IN J
                        ==> erh_low kh Q (rh_view_carrier V) (lows i)) /\
                   erh_admissible kh Q s C V J lows n y (:N->bool)
                     (:(num#((real^2#real)->bool)#((idx->N)->bool)->idx->
                        (idx->num)->N)->bool)
                   ==> ?S:(idx,N)rh_activation_sensors.
                         rh_activation_sensors_over (ring_of_integers kh)
                           (rh_view_carrier V) S /\
                         rh_activation_sensors_bar (ring_of_integers kh) a S V
                           pr <=
                         rh_price_center a (rh_pricing_price pr) V +
                         erh_charge Q J lows + &n /\
                         erh_activation_sensors_charged kh a S V pr
                           (&n * (&(rh_primes_scale_m s) pow 2 *
                                  &(rh_primes_scale_b s) pow 60)) /\
                         (!i. i IN J
                              ==> rh_activation_sensors_covers S
                                    (erh_low_x (lows i)) (erh_digit_prime_q Q)
                                    (erh_low_v (lows i))) /\
                         (!h j. h IN group_carrier
                                       (galois_group
                                          (subfield_generated kh {},kh) I) /\
                                j < n
                                ==> erh_activation_high_eligible kh s
                                      (group_inv
                                         (galois_group
                                            (subfield_generated kh {},kh) I)
                                         h)
                                      V S (\e. h (y j e))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL
   [`log(&(erh_digit_prime_q (Q:(N)erh_digit_prime_data)))`;
    `rh_primes_scale_params_j sa * C`]
    RH_ACTIVATION_LOW_SENSORS_RESOLUTION_EVENTUALLY_TUNED) THEN
  DISCH_THEN(X_CHOOSE_TAC `b0:real`) THEN
  MATCH_MP_TAC RH_PRIMES_SCALE_LARGE_MONO THEN
  EXISTS_TAC `\s. b0 <= &(rh_primes_scale_b s)` THEN
  REWRITE_TAC[RH_PRIMES_SCALE_TENDSTO_B_REAL] THEN
  X_GEN_TAC `s:rh_scale` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `&(rh_primes_scale_b s)`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `eta_r:real` STRIP_ASSUME_TAC) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC `erh_activation_low_sensors_resolution_sensors eta_r
                (J:idx->bool) (lows:idx->(N)erh_low)` THEN
  SUBGOAL_THEN `&(rh_primes_scale_m s) pow C =
                &(rh_primes_scale_b s) pow (rh_primes_scale_params_j sa * C)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_primes_scale; REAL_OF_NUM_POW; REAL_POW_POW];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [erh_admissible]) THEN
  SUBGOAL_THEN `&0 < eta_r` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_activation_low_sensors_resolution]; ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_activation_low_sensors_resolution_tuned eta_r
      (log(&(erh_digit_prime_q (Q:(N)erh_digit_prime_data))))
      (&(rh_primes_scale_m s) pow C) (&(rh_primes_scale_b s))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[ERH_ACTIVATION_LOW_SENSORS_RESOLUTION_SENSORS];
    ASM_SIMP_TAC[ERH_ACTIVATION_LOW_SENSORS_RESOLUTION_COST];
    ASM_SMT_TAC[ERH_ACTIVATION_LOW_SENSORS_RESOLUTION_CHARGED;
      RH_ACTIVATION_LOW_FINAL_AMPLE; RH_PRIMES_SCALE_M_GE; rh_primes_scale];
    ASM_SMT_TAC[ERH_ACTIVATION_LOW_SENSORS_REACHES_COVERS; REAL_LE_POW_2;
      ERH_ACTIVATION_LOW_SENSORS_RESOLUTION_REACHES];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC ERH_ACTIVATION_LOW_FINAL_ELIGIBLE THEN
    MAP_EVERY EXISTS_TAC
     [`Q:(N)erh_digit_prime_data`; `sa:num#real`; `C:num`; `J:idx->bool`;
      `lows:idx->(N)erh_low`; `n:num`; `eta_r pow 2`] THEN
    ASM_SMT_TAC[REAL_POW_LT; ERH_ACTIVATION_LOW_SENSORS_RESOLUTION_REACHES]]);;
