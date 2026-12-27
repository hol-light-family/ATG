(* ========================================================================= *)
(* Allowances for realizing a clock job: the fan-splitting parameter Q, the  *)
(* split overhead, the charge of a formula (log mass plus split and letter   *)
(* charges along worst-case paths) with its algebra, and the width budget    *)
(* of a correction formula.                                                  *)
(*                                                                           *)
(* Encoding. Clock parameters are those of RH/rh_clock_params.ml             *)
(* (p:rh_clock_params with rh_clock_params p; B, m, d, Z are                 *)
(* rh_clock_params_big_b p, _m p, _d p, _z p), formulas, letters and         *)
(* correction formulas those of RH/rh_clock_formula_expr.ml,                 *)
(* RH/rh_clock_window_api.ml and RH/rh_clock_formula_api.ml: a formula is    *)
(* f:(C,rh_clock_letter)rh_clock_expr, its mass and its degree with weights  *)
(* w are rh_clock_expr_mass f, rh_clock_expr_deg w f, the cost of a letter   *)
(* is rh_clock_letter_cost, and a correction formula is                      *)
(* rh_clock_is_correction p c t f (:R) for a cell set c and a ring type R    *)
(* (the phantom argument of RH/rh_clock_formula_api.ml).                     *)
(*  - Q, the split overhead, the split charge and the charge of f are        *)
(*    rh_clock_realization_q p, _overhead p, _split_charge p eta_r f,        *)
(*    _charge p eta_r f.                                                     *)
(*  - In RH_CLOCK_REALIZATION_CHARGE_DIAG the integer                        *)
(*    (if keep i then z else &0) is cast by real_of_int.                     *)
(*                                                                           *)
(* The theorems on Q and the widths assume rh_clock_params p;                *)
(* RH_CLOCK_REALIZATION_WIDTH_WITH_CHARGE holds for every cell set c (it     *)
(* need not be finite) and every ring type R of the correction predicate.    *)
(* RH_CLOCK_REALIZATION_BIRTH is used in                                     *)
(* RH/rh_clock_integer_realization.ml.                                       *)
(*                                                                           *)
(* Priority: prioritize_real; naturals are typed.                            *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_clock_formula_api.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The splitting parameter Q and the split overhead.                         *)
(* ------------------------------------------------------------------------- *)

let rh_clock_realization_q = new_definition
 `rh_clock_realization_q (p:rh_clock_params) =
        exp(&(rh_clock_params_big_b p) pow 50)`;;

let rh_clock_realization_overhead = new_definition
 `rh_clock_realization_overhead (p:rh_clock_params) =
        &10000 * log(rh_clock_realization_q p) pow 2`;;

let RH_CLOCK_REALIZATION_PARAMS = prove
 (`!p. rh_clock_params p
       ==> &1000000 <= &(rh_clock_params_big_b p) /\
           &1 <= &(rh_clock_params_m p) /\
           &(rh_clock_params_m p) <= exp(&(rh_clock_params_big_b p)) /\
           &0 <= rh_clock_params_big_m p /\
           rh_clock_params_big_m p <= exp(&(rh_clock_params_big_b p)) /\
           &(rh_clock_params_m p) <= &(rh_clock_params_d p) /\
           &(rh_clock_params_d p) =
           &2 * &(rh_clock_params_m p) * &(rh_clock_params_big_b p) /\
           &(rh_clock_params_k p) =
           &4 * &(rh_clock_params_m p) * &(rh_clock_params_big_b p)`,
  GEN_TAC THEN REWRITE_TAC[rh_clock_params; rh_clock_params_d;
                           rh_clock_params_k] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
  SUBGOAL_THEN `1000000 <= rh_clock_params_big_b p` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `1 <= rh_clock_params_m p` ASSUME_TAC THENL
   [ASM_SMT_TAC[EXP_EQ_0];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LE];
    ASM_REWRITE_TAC[REAL_OF_NUM_LE];
    ASM_SMT_TAC[];
    REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_LE] THEN
    SUBGOAL_THEN `rh_clock_params_m p * 1 <=
                  rh_clock_params_m p * (2 * rh_clock_params_big_b p)`
    MP_TAC THENL
     [REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC; ARITH_TAC]]);;

let RH_CLOCK_REALIZATION_X_LE_EXP = prove
 (`!x. x <= exp x`,
  GEN_TAC THEN MP_TAC(SPEC `x:real` REAL_EXP_LE_X) THEN REAL_ARITH_TAC);;

let RH_CLOCK_REALIZATION_POW_MONO = prove
 (`!x m n. &1000000 <= x /\ m <= n ==> x pow m <= x pow n`,
  ASM_SMT_TAC[REAL_POW_MONO]);;

let RH_CLOCK_REALIZATION_POW_LE_EXP = prove
 (`!x n. &0 < x ==> x pow n <= exp(&n * x)`,
  ASM_SMT_TAC[EXP_LOG; REAL_EXP_N; REAL_EXP_MONO_LE; REAL_LE_LMUL;
    REAL_EXP_LE_X]);;

let RH_CLOCK_REALIZATION_BASE_LE_Q = prove
 (`!p. rh_clock_params p
       ==> &(rh_clock_params_big_b p) <= rh_clock_realization_q p`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP RH_CLOCK_REALIZATION_PARAMS) THEN
  REWRITE_TAC[rh_clock_realization_q] THEN
  SPEC_TAC(`&(rh_clock_params_big_b p)`,`x:real`) THEN REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `x pow 50` THEN
  REWRITE_TAC[RH_CLOCK_REALIZATION_X_LE_EXP] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_POW_1] THEN
  MATCH_MP_TAC RH_CLOCK_REALIZATION_POW_MONO THEN ASM_REWRITE_TAC[] THEN
  ARITH_TAC);;

let RH_CLOCK_REALIZATION_CELLS_LE_Q = prove
 (`!p. rh_clock_params p
       ==> exp(&(rh_clock_params_big_b p) pow 4) <= rh_clock_realization_q p`,
  ASM_SMT_TAC[RH_CLOCK_REALIZATION_PARAMS; rh_clock_realization_q;
    REAL_EXP_MONO_LE; RH_CLOCK_REALIZATION_POW_MONO]);;

let RH_CLOCK_REALIZATION_WALLS_LE_Q = prove
 (`!p. rh_clock_params p
       ==> rh_clock_params_z p <= rh_clock_realization_q p`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_REALIZATION_PARAMS) THEN
  REWRITE_TAC[rh_clock_params_z; rh_clock_realization_q] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `exp(&(rh_clock_params_big_b p)) pow 120` THEN CONJ_TAC THENL
   [REWRITE_TAC[ARITH_RULE `120 = 2 * 60`; GSYM REAL_POW_POW] THEN
    ASM_SMT_TAC[REAL_POW_LE2; REAL_LE_MUL; REAL_POW_2; REAL_LE_MUL2];
    REWRITE_TAC[GSYM REAL_EXP_N; REAL_EXP_MONO_LE] THEN
    TRANS_TAC REAL_LE_TRANS `&(rh_clock_params_big_b p) pow 2` THEN CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_POW_2; REAL_LE_RMUL];
      MATCH_MP_TAC RH_CLOCK_REALIZATION_POW_MONO THEN ASM_REWRITE_TAC[] THEN
      ARITH_TAC]]);;

let RH_CLOCK_REALIZATION_OVERHEAD_NONNEG = prove
 (`!p. &0 <= rh_clock_realization_overhead p`,
  ASM_SMT_TAC[rh_clock_realization_overhead; REAL_LE_POW_2]);;

let RH_CLOCK_REALIZATION_BIRTH = prove
 (`!p n. rh_clock_params p /\ &n <= exp(&(rh_clock_params_big_b p) pow 30)
         ==> &1 / rh_clock_realization_q p +
             &n * (&1 / rh_clock_realization_q p) <= rh_clock_params_tol p`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP RH_CLOCK_REALIZATION_PARAMS) THEN
  UNDISCH_TAC `&n <= exp(&(rh_clock_params_big_b p) pow 30)` THEN
  REWRITE_TAC[rh_clock_realization_q; rh_clock_params_tol] THEN
  SPEC_TAC(`&(rh_clock_params_big_b p)`,`x:real`) THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&1 / exp(x pow 50) + &n * (&1 / exp(x pow 50)) =
                (&1 + &n) * exp(--(x pow 50))` SUBST1_TAC THENL
   [REWRITE_TAC[REAL_EXP_NEG; real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&1 + &n <= exp(&1 + x pow 30)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_EXP_ADD] THEN
    MP_TAC(SPEC `&1` REAL_EXP_LE_X) THEN
    MP_TAC(SPEC `x pow 30` REAL_EXP_LE_X) THEN
    SUBGOAL_THEN `&0 <= x pow 30` MP_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `&n <= exp(x pow 30)` THEN
    SPEC_TAC(`exp(x pow 30)`,`u:real`) THEN
    SPEC_TAC(`exp(&1)`,`v:real`) THEN REPEAT STRIP_TAC THEN
    TRANS_TAC REAL_LE_TRANS `&2 * u` THEN
    ASM_SMT_TAC[REAL_LE_RMUL];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `exp(&1 + x pow 30) * exp(--(x pow 50))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_EXP_ADD; REAL_EXP_MONO_LE] THEN
  SUBGOAL_THEN `&1 <= x pow 30 /\ x pow 30 <= x pow 40 /\
                &3 * x pow 40 <= x pow 50` MP_TAC THENL
   [ALL_TAC; REAL_ARITH_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC RH_CLOCK_REALIZATION_POW_MONO THEN ASM_REWRITE_TAC[] THEN
    ARITH_TAC;
    REWRITE_TAC[ARITH_RULE `50 = 10 + 40`; REAL_POW_ADD] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `x pow 1` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[REAL_POW_1] THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC RH_CLOCK_REALIZATION_POW_MONO THEN
        ASM_REWRITE_TAC[] THEN ARITH_TAC];
      MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The charge of a formula.                                                  *)
(* ------------------------------------------------------------------------- *)

let rh_clock_realization_split_charge = new_definition
 `rh_clock_realization_split_charge (p:rh_clock_params) (eta_r:real)
                                    (f:(C,rh_clock_letter)rh_clock_expr) =
        &(rh_clock_expr_deg (\l. 1) f) *
        (&(rh_clock_params_big_b p) pow 3 + rh_clock_realization_overhead p) +
        &(rh_clock_expr_deg rh_clock_letter_cost f) * eta_r`;;

let rh_clock_realization_charge = new_definition
 `rh_clock_realization_charge (p:rh_clock_params) (eta_r:real)
                              (f:(C,rh_clock_letter)rh_clock_expr) =
        log(&(rh_clock_expr_mass f)) +
        rh_clock_realization_split_charge p eta_r f`;;

let RH_CLOCK_REALIZATION_MASS_GE = prove
 (`!f:(C,L)rh_clock_expr. &1 <= &(rh_clock_expr_mass f) /\
                          &0 < &(rh_clock_expr_mass f)`,
  ASM_SMT_TAC[RH_CLOCK_EXPR_MASS_POS]);;

let RH_CLOCK_REALIZATION_CHARGE_NONNEG = prove
 (`!p eta_r (f:(C,rh_clock_letter)rh_clock_expr).
        &0 <= eta_r ==> &0 <= rh_clock_realization_charge p eta_r f`,
  ASM_SMT_TAC[rh_clock_realization_charge; rh_clock_realization_split_charge;
    LOG_POS; RH_CLOCK_REALIZATION_MASS_GE; REAL_LE_MUL;
      RH_CLOCK_REALIZATION_OVERHEAD_NONNEG; REAL_POW_LE]);;

let RH_CLOCK_REALIZATION_CHARGE_DIAG = prove
 (`!p eta_r (z:int) (keep:C->bool) (i:C).
        abs(real_of_int(if keep i then z else &0)) <=
        exp(rh_clock_realization_charge p eta_r
              (rh_clock_expr_diag z keep:(C,rh_clock_letter)rh_clock_expr))`,
  ASM_SMT_TAC[rh_clock_realization_charge; rh_clock_realization_split_charge;
    rh_clock_expr_mass; rh_clock_expr_deg; EXP_LOG]);;

let RH_CLOCK_REALIZATION_CHARGE_BLOCK = prove
 (`!p eta_r (i:C) (j:C) l.
        rh_clock_realization_charge p eta_r (rh_clock_expr_block i j l) =
        (&(rh_clock_params_big_b p) pow 3 + &(rh_clock_letter_cost l) * eta_r) +
        rh_clock_realization_overhead p`,
  ASM_SMT_TAC[rh_clock_realization_charge; rh_clock_realization_split_charge;
    rh_clock_expr_mass; rh_clock_expr_deg; LOG_1]);;

let RH_CLOCK_REALIZATION_CHARGE_MUL = prove
 (`!p eta_r (f:(C,rh_clock_letter)rh_clock_expr) g.
        rh_clock_realization_charge p eta_r (rh_clock_expr_mul f g) =
        rh_clock_realization_charge p eta_r f +
        rh_clock_realization_charge p eta_r g`,
  ASM_SMT_TAC[rh_clock_realization_charge; rh_clock_realization_split_charge;
    rh_clock_expr_mass; rh_clock_expr_deg; REAL_OF_NUM_MUL; LOG_MUL;
      RH_CLOCK_REALIZATION_MASS_GE]);;

let RH_CLOCK_REALIZATION_CHARGE_ADD = prove
 (`!p eta_r h (f:(C,rh_clock_letter)rh_clock_expr) g.
        &0 <= eta_r
        ==> exp(h + rh_clock_realization_charge p eta_r f) +
            exp(h + rh_clock_realization_charge p eta_r g) <=
            exp(h + rh_clock_realization_charge p eta_r (rh_clock_expr_add f g))`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[rh_clock_realization_charge; REAL_EXP_ADD; EXP_LOG;
    RH_CLOCK_REALIZATION_MASS_GE] THEN
  REWRITE_TAC[rh_clock_expr_mass; GSYM REAL_OF_NUM_ADD] THEN
  SUBGOAL_THEN
   `rh_clock_realization_split_charge p eta_r
      (f:(C,rh_clock_letter)rh_clock_expr) <=
    rh_clock_realization_split_charge p eta_r (rh_clock_expr_add f g) /\
    rh_clock_realization_split_charge p eta_r g <=
    rh_clock_realization_split_charge p eta_r (rh_clock_expr_add f g)`
  MP_TAC THENL
   [ASM_SMT_TAC[rh_clock_realization_split_charge; rh_clock_expr_deg;
     RH_CLOCK_REALIZATION_OVERHEAD_NONNEG; REAL_POW_LE; REAL_LE_ADD2;
     REAL_LE_RMUL];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN
    (ASSUME_TAC o ONCE_REWRITE_RULE[GSYM REAL_EXP_MONO_LE])) THEN
  MATCH_MP_TAC(REAL_ARITH
   `e * a * u <= e * a * w /\ e * b * v <= e * b * w
    ==> e * a * u + e * b * v <= e * (a + b) * w`) THEN
  ASM_SIMP_TAC[REAL_LE_LMUL; REAL_EXP_POS_LE; REAL_POS]);;

(* ------------------------------------------------------------------------- *)
(* The width budget of a correction formula.                                 *)
(* ------------------------------------------------------------------------- *)

let RH_CLOCK_REALIZATION_POLY = prove
 (`!X M. &1000000 <= X /\ &1 <= M
         ==> X + &10000 * X pow 100 + M * X pow 30 +
             (&8 * M * X) * (X pow 3 + &10000 * X pow 100) + X pow 4 <=
             M * X pow 200`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `X pow 1 <= X pow 101 /\ X pow 4 <= X pow 101 /\
                X pow 30 <= X pow 101 /\ X pow 100 <= X pow 101`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    MATCH_MP_TAC RH_CLOCK_REALIZATION_POW_MONO THEN ASM_REWRITE_TAC[] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[REAL_POW_1]) THEN
  SUBGOAL_THEN `&0 <= X pow 101` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `M * X pow 30 <= M * X pow 101 /\ M * X pow 4 <= M * X pow 101 /\
    &1 * X pow 101 <= M * X pow 101`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_RMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `&90011 * X pow 101 <= X pow 200` ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `200 = 99 + 101`; REAL_POW_ADD] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS `X pow 1` THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_POW_1] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC RH_CLOCK_REALIZATION_POW_MONO THEN ASM_REWRITE_TAC[] THEN
      ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `M * &90011 * X pow 101 <= M * X pow 200` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let RH_CLOCK_REALIZATION_WIDTH_WITH_CHARGE = prove
 (`!p (c:C->bool) t eta_r (f:(C,rh_clock_letter)rh_clock_expr).
        rh_clock_params p /\ &0 <= eta_r /\ rh_clock_is_correction p c t f (:R)
        ==> &(rh_clock_params_big_b p) + rh_clock_realization_overhead p +
            rh_clock_realization_charge p eta_r f +
            &(rh_clock_params_big_b p) pow 4 <=
            (&(rh_clock_params_d p) - &(rh_clock_params_m p)) * eta_r +
            &(rh_clock_params_m p) * &(rh_clock_params_big_b p) pow 200`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_REALIZATION_PARAMS) THEN
  UNDISCH_TAC `rh_clock_is_correction p (c:C->bool) t
                 (f:(C,rh_clock_letter)rh_clock_expr) (:R)` THEN
  REWRITE_TAC[rh_clock_is_correction] THEN STRIP_TAC THEN
  REWRITE_TAC[rh_clock_realization_charge; rh_clock_realization_split_charge;
              rh_clock_realization_overhead; rh_clock_realization_q; LOG_EXP;
              REAL_POW_POW] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  SUBGOAL_THEN
   `log(&(rh_clock_expr_mass (f:(C,rh_clock_letter)rh_clock_expr))) <=
    &(rh_clock_params_m p) * &(rh_clock_params_big_b p) pow 30`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[LOG_EXP; LOG_MONO_LE_IMP; RH_CLOCK_REALIZATION_MASS_GE];
     ALL_TAC] THEN
  SUBGOAL_THEN
   `&(rh_clock_expr_deg (\l. 1) (f:(C,rh_clock_letter)rh_clock_expr)) *
    (&(rh_clock_params_big_b p) pow 3 +
     &10000 * &(rh_clock_params_big_b p) pow 100) <=
    (&8 * &(rh_clock_params_m p) * &(rh_clock_params_big_b p)) *
    (&(rh_clock_params_big_b p) pow 3 +
     &10000 * &(rh_clock_params_big_b p) pow 100)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_RMUL; REAL_POW_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&(rh_clock_expr_deg rh_clock_letter_cost
        (f:(C,rh_clock_letter)rh_clock_expr)) * eta_r <=
    (&(rh_clock_params_d p) - &(rh_clock_params_m p)) * eta_r`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_RMUL];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_CLOCK_REALIZATION_POLY]);;

let RH_CLOCK_REALIZATION_WIDTH_LE_Q = prove
 (`!p eta_r.
        rh_clock_params p /\ &0 <= eta_r /\
        eta_r <= &(rh_clock_params_big_b p) pow 402
        ==> (&(rh_clock_params_d p) - &(rh_clock_params_m p)) * eta_r +
            &(rh_clock_params_m p) * &(rh_clock_params_big_b p) pow 200 <=
            rh_clock_realization_q p`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_REALIZATION_PARAMS) THEN
  ASM_REWRITE_TAC[rh_clock_realization_q] THEN
  ABBREV_TAC `x = &(rh_clock_params_big_b p)` THEN
  ABBREV_TAC `m = &(rh_clock_params_m p)` THEN
  SUBGOAL_THEN `(&2 * m * x - m) * eta_r <= &2 * m * x pow 403` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `(&2 * m * x - m) * x pow 402` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[ARITH_RULE `403 = SUC 402`; real_pow] THEN
      SUBGOAL_THEN `&0 <= m * x pow 402` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `m * x pow 200 <= m * x pow 403` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC RH_CLOCK_REALIZATION_POW_MONO THEN ASM_SIMP_TAC[] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `&3 * m * x pow 403` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `exp(&2) * exp(x) * exp(&403 * x)` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_EXP_LE_X; REAL_LE_MUL; REAL_LE_MUL2;
     RH_CLOCK_REALIZATION_POW_LE_EXP; REAL_POW_LE];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_EXP_ADD; REAL_EXP_MONO_LE] THEN
  TRANS_TAC REAL_LE_TRANS `x pow 2` THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_POW_2] THEN
    SUBGOAL_THEN `&406 * x <= x * x` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC RH_CLOCK_REALIZATION_POW_MONO THEN ASM_SIMP_TAC[] THEN
    ARITH_TAC]);;
