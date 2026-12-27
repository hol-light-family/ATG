(* ========================================================================= *)
(* The straight sensor centered at one scale, used for low and high          *)
(* sensors: its positive part reaches slope near a about the scale S and     *)
(* falls steeply to zero on either side.                                     *)
(*                                                                           *)
(* Encoding. Tents are those of RH/rh_activation_sensor_tent.ml. The tent    *)
(* rh_activation_tent_near a C S is built by rh_activation_tent_straight     *)
(* from the lines (a + C, -(C S)) and (a - C, C S); it is a tent when        *)
(* 0 < a, a < C and 0 < S (RH_ACTIVATION_TENT_NEAR). Its lemmas are          *)
(* RH_ACTIVATION_TENT_F_NEAR, _G_NEAR, _W_NEAR, _NEAR_LEFT, ...              *)
(*                                                                           *)
(* The lemmas assume 0 < a, a < C and 0 < S, except                          *)
(* RH_ACTIVATION_TENT_F_NEAR and _G_NEAR, which hold for all values.         *)
(* RH_ACTIVATION_TENT_NEAR_SMALL is stated for indices in the index sets of  *)
(* the tent.                                                                 *)
(*                                                                           *)
(* Priority: prioritize_real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_activation_log_interval.ml";;
needs "RH/rh_activation_sensor_tent.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_activation_tent_near = new_definition
 `rh_activation_tent_near (a:real) (C:real) (S:real) =
        rh_activation_tent_straight (a + C,--(C * S)) (a - C,C * S)`;;

let RH_ACTIVATION_TENT_NEAR = prove
 (`!a C S. &0 < a /\ a < C /\ &0 < S
           ==> rh_activation_tent (rh_activation_tent_near a C S)`,
  ASM_SMT_TAC[rh_activation_tent_near; RH_ACTIVATION_TENT_STRAIGHT;
    REAL_LT_MUL]);;

let RH_ACTIVATION_TENT_F_NEAR = prove
 (`!a C S s. rh_activation_tent_f (rh_activation_tent_near a C S) s =
             a * s + C * (s - S)`,
  ASM_SMT_TAC[rh_activation_tent_near; RH_ACTIVATION_TENT_F_STRAIGHT;
    rh_activation_line_eval]);;

let RH_ACTIVATION_TENT_G_NEAR = prove
 (`!a C S s. rh_activation_tent_g (rh_activation_tent_near a C S) s =
             a * s - C * (s - S)`,
  ASM_SMT_TAC[rh_activation_tent_near; RH_ACTIVATION_TENT_G_STRAIGHT;
    rh_activation_line_eval]);;

let RH_ACTIVATION_TENT_W_NEAR = prove
 (`!a C S s. &0 < a /\ a < C /\ &0 < S
             ==> rh_activation_tent_w (rh_activation_tent_near a C S) s =
                 a * s - C * abs(s - S)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_activation_tent_w; RH_ACTIVATION_TENT_F_NEAR;
              RH_ACTIVATION_TENT_G_NEAR] THEN
  SUBGOAL_THEN `C * abs(s - S) = abs(C * (s - S))` SUBST1_TAC THENL
   [ASM_SMT_TAC[REAL_ABS_MUL];
    REAL_ARITH_TAC]);;

let RH_ACTIVATION_TENT_NEAR_LEFT = prove
 (`!a C S s. &0 < a /\ a < C /\ &0 < S /\ s < S
             ==> rh_activation_tent_f (rh_activation_tent_near a C S) s <
                 rh_activation_tent_g (rh_activation_tent_near a C S) s`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[RH_ACTIVATION_TENT_F_NEAR; RH_ACTIVATION_TENT_G_NEAR] THEN
  SUBGOAL_THEN `&0 < C * (S - s)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]);;

let RH_ACTIVATION_TENT_NEAR_RIGHT = prove
 (`!a C S s. &0 < a /\ a < C /\ &0 < S /\ S < s
             ==> rh_activation_tent_g (rh_activation_tent_near a C S) s <
                 rh_activation_tent_f (rh_activation_tent_near a C S) s`,
  ASM_SMT_TAC[RH_ACTIVATION_TENT_F_NEAR; RH_ACTIVATION_TENT_G_NEAR;
    REAL_LT_MUL]);;

let RH_ACTIVATION_TENT_NEAR_PEAK = prove
 (`!a C S s. &0 < a /\ a < C /\ &0 < S
             ==> rh_activation_tent_w (rh_activation_tent_near a C S) s <= a * S`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_ACTIVATION_TENT_W_NEAR] THEN
  SUBGOAL_THEN `a * (s - S) <= a * abs(s - S) /\
                a * abs(s - S) <= C * abs(s - S)`
  MP_TAC THENL
   [ASM_SMT_TAC[REAL_LE_RMUL];
    REAL_ARITH_TAC]);;

let RH_ACTIVATION_TENT_NEAR_VALID_CUT = prove
 (`!a C S s. &0 < a /\ a < C /\ &0 < S /\ &0 < s /\ s <= S / &2
             ==> rh_activation_tent_valid_cut (rh_activation_tent_near a C S) s`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[rh_activation_tent_valid_cut] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[RH_ACTIVATION_TENT_F_NEAR] THEN
    SUBGOAL_THEN `C * (s - S) <= C * --s /\ a * s < C * s` MP_TAC THENL
     [ASM_SMT_TAC[REAL_LE_LMUL; REAL_LT_RMUL];
      REAL_ARITH_TAC];
    ASM_SMT_TAC[RH_ACTIVATION_TENT_NEAR_LEFT]]);;

let RH_ACTIVATION_TENT_NEAR_REACH = prove
 (`!a C S s r. &0 < a /\ a < C /\ &0 < S /\
               &0 < s /\ r <= &1 /\ abs(log s - log S) <= r
               ==> (a - C * (&2 * r)) * s <=
                   rh_activation_tent_w (rh_activation_tent_near a C S) s`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_ACTIVATION_TENT_W_NEAR] THEN
  MP_TAC(SPECL [`s:real`; `S:real`; `r:real`]
    RH_ACTIVATION_ABS_SUB_LE_OF_LOG_CLOSE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `C * abs(s - S) <= C * (&2 * r * s)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]);;

let RH_ACTIVATION_TENT_NEAR_SUPPORT = prove
 (`!a C S s r. &0 < a /\ a < C /\ &0 < S /\
               r <= &1 /\ &2 * a < C * r /\
               &0 <= rh_activation_tent_w (rh_activation_tent_near a C S) s
               ==> &0 < s /\ abs(log s - log S) < r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `&0 <= rh_activation_tent_w (rh_activation_tent_near a C S) s` THEN
  ASM_SIMP_TAC[RH_ACTIVATION_TENT_W_NEAR] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < s` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
    SUBGOAL_THEN `a * s <= &0 /\ &0 < C * abs(s - S)` MP_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[REAL_ARITH `a * s <= &0 <=> &0 <= a * --s`] THEN
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC];
      ASM_REAL_ARITH_TAC];
    ASM_REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`s:real`; `S:real`; `r:real`]
      RH_ACTIVATION_LE_ABS_SUB_OF_LOG_FAR) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `C * (r * s) <= C * (&2 * abs(s - S)) /\
                  (&2 * a) * s < (C * r) * s`
    MP_TAC THENL
     [ASM_SMT_TAC[REAL_LE_LMUL; REAL_LT_RMUL];
      ASM_REAL_ARITH_TAC]]);;

let RH_ACTIVATION_TENT_NEAR_SMALL = prove
 (`!a C S. &0 < a /\ a < C /\ &0 < S
           ==> abs(FST(rh_activation_tent_row (rh_activation_tent_near a C S)))
               <= &2 * C /\
               (!i. i IN rh_activation_tent_i (rh_activation_tent_near a C S)
                    ==> abs(FST(rh_activation_tent_head
                                  (rh_activation_tent_near a C S) i))
                        <= &2 * C) /\
               (!j. j IN rh_activation_tent_j (rh_activation_tent_near a C S)
                    ==> abs(FST(rh_activation_tent_side
                                  (rh_activation_tent_near a C S) j))
                        <= &2 * C)`,
  ASM_SMT_TAC[rh_activation_tent_near; rh_activation_tent_straight;
    rh_activation_tent_head;
    rh_activation_tent_row; rh_activation_tent_side]);;
