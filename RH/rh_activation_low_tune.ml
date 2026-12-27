(* ========================================================================= *)
(* Choosing the low sensor resolution eta_r = exp(-b) at the archimedean     *)
(* scale 3 b: sufficient inequalities                                        *)
(* (rh_activation_low_sensors_resolution_tuned) and their eventual validity. *)
(*                                                                           *)
(* Encoding. A resolution is the bare real eta_r with the predicate          *)
(* rh_activation_low_sensors_resolution (0 < eta_r <= 1/16); that it is      *)
(* tuned is rh_activation_low_sensors_resolution_tuned eta_r L B b, the      *)
(* conjunction of five conditions: b is large, B is positive, and the        *)
(* inequalities for the cost error, the entropy and the length. The          *)
(* eventual validity (RH_ACTIVATION_LOW_SENSORS_RESOLUTION_EVENTUALLY_TUNED) *)
(* is stated with an explicit threshold b0, for B = b pow d.                 *)
(*                                                                           *)
(* Priority: prioritize_real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Multivariate/transcendentals.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_activation_low_sensors_resolution = new_definition
 `rh_activation_low_sensors_resolution (eta_r:real) <=>
        &0 < eta_r /\ eta_r <= &1 / &16`;;

let rh_activation_low_sensors_resolution_tuned = new_definition
 `rh_activation_low_sensors_resolution_tuned (eta_r:real) (L:real) (B:real)
                                             (b:real) <=>
        &2 <= b /\
        &0 < B /\
        (L + B * (&8 * eta_r)) * (&4 * eta_r * B) + (B * (&8 * eta_r)) * B
        <= &1 / B /\
        &4 * (L / eta_r pow 2 + B) * (exp(--(&3 * b)) * (&2 * B)) <= &1 / B /\
        (L + B * (&8 * eta_r)) * &12 <= b`;;

let RH_ACTIVATION_LOW_TUNE_POW_LE_EXP = prove
 (`!n x. &0 <= x ==> x pow (n + 1) <= &(n + 1) pow (n + 1) * exp x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `exp x = exp(x / &(n + 1)) pow (n + 1)` SUBST1_TAC THENL
   [ASM_SMT_TAC[REAL_EXP_N; REAL_DIV_LMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `x pow (n + 1) = &(n + 1) pow (n + 1) * (x / &(n + 1)) pow (n + 1)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[REAL_POW_DIV; REAL_DIV_LMUL; REAL_POW_EQ_0];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_LMUL; REAL_POW_LE; REAL_POW_LE2; REAL_LE_DIV;
    REAL_EXP_LE_X]);;

let RH_ACTIVATION_LOW_TUNE_ALGEBRA = prove
 (`!l B E. &0 <= l /\ &1 <= B /\ &1 <= E /\ (&8 * l + &200) * B pow 3 <= E
           ==> &4 * l * B pow 2 * E + &32 * B pow 3 + &8 * B pow 3 * E
               <= E pow 2 /\
               &8 * l * B pow 2 * E pow 2 + &8 * B pow 3 <= E pow 3 /\
               B <= E`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `B pow 2 <= B pow 3 /\ B pow 1 <= B pow 3 /\ &1 <= E pow 2`
  MP_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC REAL_POW_MONO) THEN
    TRY(MATCH_MP_TAC REAL_POW_LE_1) THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    REWRITE_TAC[REAL_POW_1] THEN STRIP_TAC] THEN
  MP_TAC(SPECL [`l * E:real`; `B pow 2`; `B pow 3`] REAL_LE_LMUL) THEN
  MP_TAC(SPECL [`l * E pow 2`; `B pow 2`; `B pow 3`] REAL_LE_LMUL) THEN
  MP_TAC(SPECL [`(&8 * l + &200) * B pow 3`; `E:real`; `E:real`] REAL_LE_RMUL) THEN
  MP_TAC(SPECL [`(&8 * l + &200) * B pow 3`; `E:real`; `E pow 2`] REAL_LE_RMUL) THEN
  MP_TAC(SPECL [`B pow 3`; `&1`; `E:real`] REAL_LE_LMUL) THEN
  MP_TAC(SPECL [`B pow 3`; `&1`; `E pow 2`] REAL_LE_LMUL) THEN
  MP_TAC(SPECL [`l:real`; `E:real`] REAL_LE_MUL) THEN
  MP_TAC(SPECL [`l:real`; `E pow 2`] REAL_LE_MUL) THEN
  MP_TAC(SPECL [`l:real`; `B pow 3`] REAL_LE_MUL) THEN
  ASM_SMT_TAC[]);;

let RH_ACTIVATION_LOW_TUNE_FINAL = prove
 (`!L B E b.
        &15 <= b /\ &12 * abs L + &96 <= b /\ &16 <= E /\ &1 <= B /\
        &4 * abs L * B pow 2 * E + &32 * B pow 3 + &8 * B pow 3 * E
        <= E pow 2 /\
        &8 * abs L * B pow 2 * E pow 2 + &8 * B pow 3 <= E pow 3 /\
        B <= E
        ==> &0 < inv E /\ inv E <= &1 / &16 /\ &2 <= b /\ &0 < B /\
            (L + B * (&8 * inv E)) * (&4 * inv E * B) +
            (B * (&8 * inv E)) * B <= &1 / B /\
            &4 * (L / inv E pow 2 + B) * (inv(E pow 3) * (&2 * B)) <= &1 / B /\
            (L + B * (&8 * inv E)) * &12 <= b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < E /\ &0 < B /\ ~(E = &0) /\ ~(B = &0)` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= B pow 2 * E /\ &0 <= B pow 2 * E pow 2 /\
                &0 < E pow 2 /\ &0 < E pow 3`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; REAL_POW_LT];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_INV];
    REWRITE_TAC[real_div; REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
    ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
    ONCE_REWRITE_TAC[GSYM(MATCH_MP REAL_LE_RMUL_EQ
                           (ASSUME `&0 < E pow 2`))] THEN
    W(fun (_,w) -> SUBGOAL_THEN (mk_eq(lhand w,
      `&4 * L * B pow 2 * E + &32 * B pow 3 + &8 * B pow 3 * E`)) SUBST1_TAC
      THENL [UNDISCH_TAC `~(E = &0)` THEN CONV_TAC REAL_FIELD; ALL_TAC]) THEN
    MP_TAC(SPECL [`abs L - L`; `B pow 2 * E`] REAL_LE_MUL) THEN
    ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
    ONCE_REWRITE_TAC[GSYM(MATCH_MP REAL_LE_RMUL_EQ
                           (ASSUME `&0 < E pow 3`))] THEN
    W(fun (_,w) -> SUBGOAL_THEN (mk_eq(lhand w,
      `&8 * L * B pow 2 * E pow 2 + &8 * B pow 3`)) SUBST1_TAC
      THENL [UNDISCH_TAC `~(E = &0)` THEN CONV_TAC REAL_FIELD; ALL_TAC]) THEN
    MP_TAC(SPECL [`abs L - L`; `B pow 2 * E pow 2`] REAL_LE_MUL) THEN
    ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN `B * inv E <= &1` MP_TAC THENL
     [ASM_SMT_TAC[real_div; REAL_LE_LDIV_EQ];
      ASM_REAL_ARITH_TAC]]);;

let RH_ACTIVATION_LOW_SENSORS_RESOLUTION_EVENTUALLY_TUNED = prove
 (`!L d. ?b0. !b. b0 <= b
                  ==> ?eta_r. rh_activation_low_sensors_resolution eta_r /\
                            rh_activation_low_sensors_resolution_tuned
                              eta_r L (b pow d) b`,
  REPEAT GEN_TAC THEN
  EXISTS_TAC `&15 + &12 * abs L + &96 +
              (&8 * abs L + &200) * &(3 * d + 1) pow (3 * d + 1)` THEN
  X_GEN_TAC `b:real` THEN DISCH_TAC THEN EXISTS_TAC `exp(--b)` THEN
  SUBGOAL_THEN `&0 <= abs L /\ &1 <= &(3 * d + 1) pow (3 * d + 1)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [REAL_ARITH_TAC; MATCH_MP_TAC REAL_POW_LE_1] THEN
    REWRITE_TAC[REAL_OF_NUM_LE] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&15 <= b /\ &12 * abs L + &96 <= b /\
                (&8 * abs L + &200) * &(3 * d + 1) pow (3 * d + 1) <= b`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `&16 <= exp b` ASSUME_TAC THENL
   [MP_TAC(SPEC `b:real` REAL_EXP_LE_X) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= b pow d` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(&8 * abs L + &200) * (b pow d) pow 3 <= exp b` ASSUME_TAC THENL
   [MP_TAC(SPECL [`3 * d`; `b:real`] RH_ACTIVATION_LOW_TUNE_POW_LE_EXP) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `b pow (3 * d + 1) = b pow (3 * d) * b` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_POW_ADD; REAL_POW_1]; ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_POW] THEN
    ONCE_REWRITE_TAC[ARITH_RULE `d * 3 = 3 * d`] THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 <= b pow (3 * d)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`(&8 * abs L + &200) * &(3 * d + 1) pow (3 * d + 1)`;
                  `b:real`; `b pow (3 * d)`] REAL_LE_RMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC REAL_LE_LCANCEL_IMP THEN
    EXISTS_TAC `&(3 * d + 1) pow (3 * d + 1)` THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_ACTIVATION_LOW_TUNE_ALGEBRA; rh_activation_low_sensors_resolution;
    rh_activation_low_sensors_resolution_tuned; REAL_EXP_NEG; REAL_EXP_N;
    RH_ACTIVATION_LOW_TUNE_FINAL]);;
