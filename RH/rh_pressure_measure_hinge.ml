(* ========================================================================= *)
(* Hinge sums and Bose integrability. A hinge P |-> (p P)+ with negative     *)
(* intercept vanishes near zero and has an explicit Bose integral; finite    *)
(* sums of such hinges are Bose integrable and majorize every function of    *)
(* linear growth vanishing near zero (four-hinge buffers).                   *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - Pairs are real^(2,1)finite_sum with rh_pair_site, rh_pair_b,           *)
(*    rh_pair_mk and the evaluation rh_pair_eval                             *)
(*    (RH/rh_pressure_pl_pair.ml); PL functions are the type pl              *)
(*    (RH/rh_pressure_pl_basic.ml). Positive parts are max x (&0) for reals  *)
(*    and rh_pl_sup f rh_pl_zero for PL functions; the PL function of a      *)
(*    pair p is rh_pair_pl p.                                                *)
(*  - The Bose measure is the integration data rh_bose_integrable t,         *)
(*    rh_bose_integral t (RH/rh_pressure_measure_defs.ml); the potential is  *)
(*    rh_bose_measure_potential (RH/rh_pressure_measure_hyperbolic.ml).      *)
(*  - Near zero is: on some open ball around vec 0 (as in                    *)
(*    RH/rh_reflection_probes_batch.ml). Measurable f is                     *)
(*    (lift o f) measurable_on (:real^2). The basis of the plane is basis 1  *)
(*    and basis 2, the sum over it is rh_pl_sum over {1,2}. Real norms are   *)
(*    abs.                                                                   *)
(*  - The sum of the hinges of a list s of pairs is rh_hinges s, by          *)
(*    recursion on the list.                                                 *)
(*  - The sums of hinges with negative intercept are the inductive           *)
(*    predicate rh_bose_measure_is_sum (rules zero, hinge, add).             *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 34 of the 36 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_pressure_measure_projection.ml";;
needs "RH/rh_pressure_pl_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Single hinges.                                                            *)
(* ------------------------------------------------------------------------- *)

let RH_EVENTUALLY_HINGE_EQ_ZERO = prove
 (`!p:real^(2,1)finite_sum.
        rh_pair_b p < &0
        ==> ?e. &0 < e /\
                !P. norm P < e ==> max (rh_pair_eval p P) (&0) = &0`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `--(rh_pair_b (p:real^(2,1)finite_sum)) /
              (norm(rh_pair_site (p:real^(2,1)finite_sum)) + &1)` THEN
  ASM_SMT_TAC[NORM_POS_LE; REAL_LT_RDIV_EQ; rh_pair_eval;
    NORM_CAUCHY_SCHWARZ]);;

let RH_INTEGRABLE_PAIR_BOSE = prove
 (`!t (p:real^(2,1)finite_sum).
        rh_pair_b p < &0
        ==> rh_bose_integrable t (\P. max (rh_pair_eval p P) (&0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`t:real`; `rh_pair_site (p:real^(2,1)finite_sum)`;
                 `--(rh_pair_b (p:real^(2,1)finite_sum))`]
         RH_BOSE_MEASURE_INTEGRABLE_HINGE) THEN
  ASM_REWRITE_TAC[REAL_NEG_GT0; rh_pair_eval; REAL_SUB_RNEG]);;

let RH_PRESSURE_MEASURE_HINGE_LOG_DIV = prove
 (`!y. &0 < y ==> log(&1 / y) = --log y`,
  SIMP_TAC[real_div; REAL_MUL_LID; LOG_INV]);;

let RH_INTEGRAL_PAIR_BOSE = prove
 (`!t (p:real^(2,1)finite_sum).
        &0 < t /\ rh_pair_b p < &0
        ==> rh_bose_integral t (\P. max (rh_pair_eval p P) (&0)) =
            norm (rh_pair_site p) *
            log (&1 / (&1 - exp (rh_pair_b p / t / norm (rh_pair_site p))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`t:real`; `rh_pair_site (p:real^(2,1)finite_sum)`;
                 `--(rh_pair_b (p:real^(2,1)finite_sum))`]
         RH_BOSE_MEASURE_INTEGRAL_HINGE) THEN
  ASM_REWRITE_TAC[REAL_NEG_GT0; rh_pair_eval; REAL_SUB_RNEG] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_CASES_TAC `rh_pair_site (p:real^(2,1)finite_sum) = vec 0` THEN
  ASM_REWRITE_TAC[NORM_0; REAL_MUL_LZERO] THEN ASM_SMT_TAC[NORM_POS_LT;
    rh_bose_measure_potential; RH_PRESSURE_MEASURE_HINGE_LOG_DIV; REAL_SUB_LT;
    REAL_EXP_0; REAL_EXP_MONO_LT; REAL_LT_LDIV_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Sums of hinges.                                                           *)
(* ------------------------------------------------------------------------- *)

let rh_hinges = define
 `(rh_hinges ([]:(real^(2,1)finite_sum)list) = rh_pl_zero) /\
  (rh_hinges (CONS (p:real^(2,1)finite_sum) s) =
     rh_pl_add (rh_pl_sup (rh_pair_pl p) rh_pl_zero) (rh_hinges s))`;;

let RH_HINGES_NIL = prove
 (`rh_hinges ([]:(real^(2,1)finite_sum)list) = rh_pl_zero`,
  REWRITE_TAC[rh_hinges]);;

let RH_HINGES_CONS = prove
 (`!(p:real^(2,1)finite_sum) s.
        rh_hinges (CONS p s) =
        rh_pl_add (rh_pl_sup (rh_pair_pl p) rh_pl_zero) (rh_hinges s)`,
  REWRITE_TAC[rh_hinges]);;

let RH_HINGES_APPEND = prove
 (`!(s:(real^(2,1)finite_sum)list) t.
        rh_hinges (APPEND s t) = rh_pl_add (rh_hinges s) (rh_hinges t)`,
  LIST_INDUCT_TAC THEN ASM_SMT_TAC[APPEND; rh_hinges; RH_PL_EXT; RH_PL_ADD_APPLY;
    RH_PL_ZERO_APPLY]);;

let RH_BOSE_MEASURE_IS_SUM_RULES,RH_BOSE_MEASURE_IS_SUM_INDUCT,
    RH_BOSE_MEASURE_IS_SUM_CASES = new_inductive_definition
 `rh_bose_measure_is_sum rh_pl_zero /\
  (!p:real^(2,1)finite_sum.
       rh_pair_b p < &0
       ==> rh_bose_measure_is_sum (rh_pl_sup (rh_pair_pl p) rh_pl_zero)) /\
  (!f g. rh_bose_measure_is_sum f /\ rh_bose_measure_is_sum g
         ==> rh_bose_measure_is_sum (rh_pl_add f g))`;;

let RH_BOSE_MEASURE_IS_SUM_OF_LIST = prove
 (`!s:(real^(2,1)finite_sum)list.
        (!p. MEM p s ==> rh_pair_b p < &0)
        ==> rh_bose_measure_is_sum (rh_hinges s)`,
  LIST_INDUCT_TAC THEN ASM_SMT_TAC[rh_hinges; RH_BOSE_MEASURE_IS_SUM_RULES; MEM]);;

let RH_BOSE_MEASURE_IS_SUM_EXISTS_LIST = prove
 (`!f. rh_bose_measure_is_sum f
       ==> ?s:(real^(2,1)finite_sum)list.
             (!p. MEM p s ==> rh_pair_b p < &0) /\ f = rh_hinges s`,
  MATCH_MP_TAC RH_BOSE_MEASURE_IS_SUM_INDUCT THEN REPEAT STRIP_TAC THENL
   [EXISTS_TAC `[]:(real^(2,1)finite_sum)list` THEN
    REWRITE_TAC[MEM; rh_hinges];
    EXISTS_TAC `[p:real^(2,1)finite_sum]` THEN
    ASM_SMT_TAC[MEM; rh_hinges; RH_PL_EXT; RH_PL_ADD_APPLY; RH_PL_ZERO_APPLY];
    ASM_SMT_TAC[MEM_APPEND; RH_HINGES_APPEND]]);;

let RH_BOSE_MEASURE_IS_SUM_SMUL = prove
 (`!f c. rh_bose_measure_is_sum f /\ &0 <= c
         ==> rh_bose_measure_is_sum (rh_pl_smul c f)`,
  SUBGOAL_THEN
   `!c. &0 < c
        ==> !f. rh_bose_measure_is_sum f
                ==> rh_bose_measure_is_sum (rh_pl_smul c f)`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC RH_BOSE_MEASURE_IS_SUM_INDUCT THEN REPEAT STRIP_TAC THENL
     [ASM_SMT_TAC[RH_PL_EXT; RH_PL_SMUL_APPLY; RH_PL_ZERO_APPLY;
       RH_BOSE_MEASURE_IS_SUM_RULES];
      SUBGOAL_THEN
       `rh_pl_smul c (rh_pl_sup (rh_pair_pl p) rh_pl_zero) =
        rh_pl_sup (rh_pair_pl (c % p)) rh_pl_zero`
      SUBST1_TAC THENL
       [MATCH_MP_TAC RH_PL_EXT THEN
        ASM_SIMP_TAC[RH_PL_SMUL_APPLY; RH_PL_SUP_APPLY; RH_PAIR_PL_APPLY;
          RH_PL_ZERO_APPLY; RH_PAIR_SMUL_APPLY; RH_IS_PL_MUL_MAX; REAL_LT_IMP_LE;
          REAL_MUL_RZERO];
        MATCH_MP_TAC(CONJUNCT1(CONJUNCT2 RH_BOSE_MEASURE_IS_SUM_RULES)) THEN
        REWRITE_TAC[RH_PAIR_SMUL_B] THEN
        MATCH_MP_TAC(REAL_ARITH `&0 < c * --b ==> c * b < &0`) THEN
        MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC];
      SUBGOAL_THEN
       `rh_pl_smul c (rh_pl_add f g) =
        rh_pl_add (rh_pl_smul c f) (rh_pl_smul c g)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC RH_PL_EXT THEN
        REWRITE_TAC[RH_PL_SMUL_APPLY; RH_PL_ADD_APPLY] THEN REAL_ARITH_TAC;
        ASM_SIMP_TAC[RH_BOSE_MEASURE_IS_SUM_RULES]]];
    ASM_SMT_TAC[RH_PL_EXT; RH_PL_SMUL_APPLY; RH_PL_ZERO_APPLY;
      RH_BOSE_MEASURE_IS_SUM_RULES]]);;

let RH_BOSE_MEASURE_IS_SUM_NONNEG = prove
 (`!f. rh_bose_measure_is_sum f ==> rh_pl_le rh_pl_zero f`,
  MATCH_MP_TAC RH_BOSE_MEASURE_IS_SUM_INDUCT THEN
  ASM_SMT_TAC[rh_pl_le; RH_PL_ZERO_APPLY; RH_PL_ADD_APPLY; RH_PL_SUP_APPLY]);;

let RH_BOSE_MEASURE_IS_SUM_EVENTUALLY_EQ_ZERO = prove
 (`!f. rh_bose_measure_is_sum f
       ==> ?e. &0 < e /\ !P. norm P < e ==> rh_pl_fun f P = &0`,
  MATCH_MP_TAC RH_BOSE_MEASURE_IS_SUM_INDUCT THEN ASM_SMT_TAC[RH_PL_ZERO_APPLY;
    REAL_LT_01; RH_EVENTUALLY_HINGE_EQ_ZERO; RH_PL_SUP_APPLY; RH_PAIR_PL_APPLY;
    RH_PL_ADD_APPLY]);;

let RH_PRESSURE_MEASURE_HINGE_INTEGRABLE_ADD = prove
 (`!t (f:real^2->real) g.
        rh_bose_integrable t f /\ rh_bose_integrable t g
        ==> rh_bose_integrable t (\P. f P + g P)`,
  ASM_SIMP_TAC[rh_bose_integrable; REAL_ADD_LDISTRIB; LIFT_ADD;
    ABSOLUTELY_INTEGRABLE_ADD]);;

let RH_PRESSURE_MEASURE_HINGE_INTEGRAL_ADD = prove
 (`!t (f:real^2->real) g.
        rh_bose_integrable t f /\ rh_bose_integrable t g
        ==> rh_bose_integral t (\P. f P + g P) =
            rh_bose_integral t f + rh_bose_integral t g`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[rh_bose_integral; RH_PRESSURE_MEASURE_HINGE_INTEGRABLE_ADD] THEN
  ASM_CASES_TAC `&0 < t` THEN ASM_REWRITE_TAC[REAL_ADD_LID] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[rh_bose_integrable]) THEN
  ASM_SIMP_TAC[REAL_ADD_LDISTRIB; LIFT_ADD; DROP_ADD; INTEGRAL_ADD;
    ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE]);;

let RH_BOSE_MEASURE_IS_SUM_INTEGRABLE = prove
 (`!f t. rh_bose_measure_is_sum f ==> rh_bose_integrable t (rh_pl_fun f)`,
  ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN GEN_TAC THEN
  MATCH_MP_TAC RH_BOSE_MEASURE_IS_SUM_INDUCT THEN REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[RH_PL_ZERO_APPLY; rh_bose_integrable; REAL_MUL_RZERO;
      LIFT_NUM; ABSOLUTELY_INTEGRABLE_0];
    SUBGOAL_THEN
     `rh_pl_fun (rh_pl_sup (rh_pair_pl p) rh_pl_zero) =
      \P. max (rh_pair_eval p P) (&0)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; RH_PL_SUP_APPLY; RH_PAIR_PL_APPLY;
                  RH_PL_ZERO_APPLY];
      ASM_SIMP_TAC[RH_INTEGRABLE_PAIR_BOSE]];
    SUBGOAL_THEN
     `rh_pl_fun (rh_pl_add f g) = \P. rh_pl_fun f P + rh_pl_fun g P`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; RH_PL_ADD_APPLY];
      ASM_SIMP_TAC[RH_PRESSURE_MEASURE_HINGE_INTEGRABLE_ADD; ETA_AX]]]);;

(* ------------------------------------------------------------------------- *)
(* The four-hinge buffer.                                                    *)
(* ------------------------------------------------------------------------- *)

let rh_bose_measure_buffer = new_definition
 `rh_bose_measure_buffer (a:real) =
    rh_pl_sum {1,2}
      (\i. rh_pl_add
             (rh_pl_sup (rh_pair_pl (rh_pair_mk (basis i:real^2) (--a)))
                        rh_pl_zero)
             (rh_pl_sup (rh_pair_pl (rh_pair_mk (--(basis i:real^2)) (--a)))
                        rh_pl_zero))`;;

let RH_PRESSURE_MEASURE_HINGE_PL_SUM_2 = prove
 (`!f:num->pl. rh_pl_sum {1,2} f = rh_pl_add (f 1) (f 2)`,
  ASM_SMT_TAC[RH_PL_EXT; RH_PL_SUM_APPLY; FINITE_INSERT; FINITE_EMPTY; RH_PL_ADD_APPLY;
    SUM_CLAUSES]);;

let RH_PRESSURE_MEASURE_HINGE_BUFFER_APPLY = prove
 (`!a (P:real^2).
        rh_pl_fun (rh_bose_measure_buffer a) P =
        (max (basis 1 dot P - a) (&0) + max (--(basis 1) dot P - a) (&0)) +
        (max (basis 2 dot P - a) (&0) + max (--(basis 2) dot P - a) (&0))`,
  REWRITE_TAC[rh_bose_measure_buffer; RH_PRESSURE_MEASURE_HINGE_PL_SUM_2;
    RH_PL_ADD_APPLY; RH_PL_SUP_APPLY; RH_PAIR_PL_APPLY; RH_PL_ZERO_APPLY;
    RH_PAIR_MK_APPLY; GSYM real_sub]);;

let RH_BOSE_MEASURE_BUFFER_SUM = prove
 (`!a. &0 < a ==> rh_bose_measure_is_sum (rh_bose_measure_buffer a)`,
  ASM_SMT_TAC[rh_bose_measure_buffer; RH_PRESSURE_MEASURE_HINGE_PL_SUM_2;
    RH_BOSE_MEASURE_IS_SUM_RULES; RH_PAIR_MK_PROJ]);;

let RH_BOSE_MEASURE_BUFFER_BOUND = prove
 (`!a (P:real^2).
        &4 * a <= norm P
        ==> norm P <= &2 * rh_pl_fun (rh_bose_measure_buffer a) P`,
  REPEAT STRIP_TAC THEN
  ASM_SMT_TAC[RH_PRESSURE_MEASURE_HINGE_BUFFER_APPLY; DOT_LNEG; DOT_BASIS; DIMINDEX_2;
    NORM_LE_L1; SUM_2]);;

let RH_BOSE_MEASURE_INTEGRAL_BUFFER = prove
 (`!t a. &0 < t /\ &0 < a
         ==> rh_bose_integral t (rh_pl_fun (rh_bose_measure_buffer a)) =
             &4 * rh_bose_measure_potential t a`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_pl_fun (rh_bose_measure_buffer a) =
    \P:real^2.
     (max (basis 1 dot P - a) (&0) + max (--(basis 1) dot P - a) (&0)) +
     (max (basis 2 dot P - a) (&0) + max (--(basis 2) dot P - a) (&0))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; RH_PRESSURE_MEASURE_HINGE_BUFFER_APPLY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u:real^2. norm u = &1
               ==> rh_bose_integrable t (\P. max (u dot P - a) (&0)) /\
                   rh_bose_integral t (\P. max (u dot P - a) (&0)) =
                   rh_bose_measure_potential t a`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_MEASURE_INTEGRABLE_HINGE; RH_BOSE_MEASURE_INTEGRAL_HINGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `norm(basis 1:real^2) = &1 /\ norm(--(basis 1:real^2)) = &1 /\
    norm(basis 2:real^2) = &1 /\ norm(--(basis 2:real^2)) = &1`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[NORM_NEG; NORM_BASIS; DIMINDEX_2; ARITH]; ALL_TAC] THEN
  ASM_SIMP_TAC[RH_PRESSURE_MEASURE_HINGE_INTEGRAL_ADD;
               RH_PRESSURE_MEASURE_HINGE_INTEGRABLE_ADD] THEN
  REAL_ARITH_TAC);;

let RH_BOSE_MEASURE_EXISTS_BUFFER = prove
 (`!f:real^2->real.
        (?e. &0 < e /\ !P. norm P < e ==> f P = &0) /\
        (?C. !P. f P <= C * (&1 + norm P))
        ==> ?a. &0 < a /\
                ?c. &0 <= c /\
                    !P. f P <= c * rh_pl_fun (rh_bose_measure_buffer a) P`,
  GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC)
                             (X_CHOOSE_TAC `C:real`)) THEN
  SUBGOAL_THEN `&0 <= C` ASSUME_TAC THENL
   [ASM_SMT_TAC[NORM_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < e / &4` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `e / &4` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 <= &1 / e + &1` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_ADD; REAL_LE_DIV; REAL_LT_IMP_LE; REAL_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= C * (&1 / e + &1) * &2` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL];
    ALL_TAC] THEN
  EXISTS_TAC `C * (&1 / e + &1) * &2` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `P:real^2` THEN
  SUBGOAL_THEN `&0 <= rh_pl_fun (rh_bose_measure_buffer (e / &4)) P`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_MEASURE_IS_SUM_NONNEG; RH_BOSE_MEASURE_BUFFER_SUM; rh_pl_le;
     RH_PL_ZERO_APPLY];
    ALL_TAC] THEN
  ASM_CASES_TAC `norm(P:real^2) < e` THENL
   [ASM_SIMP_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `C * (&1 + norm(P:real^2))` THEN
  ASM_REWRITE_TAC[] THEN
  TRANS_TAC REAL_LE_TRANS `C * ((&1 / e + &1) * norm(P:real^2))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ADD_RDISTRIB;
      REAL_MUL_LID] THEN
    MATCH_MP_TAC(REAL_ARITH `&1 <= x ==> &1 + n <= x + n`) THEN
    ASM_SIMP_TAC[REAL_FIELD `&0 < e ==> &1 / e * n = n / e`;
                 REAL_LE_RDIV_EQ] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SMT_TAC[RH_BOSE_MEASURE_BUFFER_BOUND]);;

let RH_BOSE_MEASURE_EXISTS_SUM = prove
 (`!f:real^2->real.
        (?e. &0 < e /\ !P. norm P < e ==> f P = &0) /\
        (?C. !P. f P <= C * (&1 + norm P))
        ==> ?s. rh_bose_measure_is_sum s /\ !P. f P <= rh_pl_fun s P`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP RH_BOSE_MEASURE_EXISTS_BUFFER) THEN
  REPEAT STRIP_TAC THEN
  ASM_SMT_TAC[RH_BOSE_MEASURE_IS_SUM_SMUL; RH_BOSE_MEASURE_BUFFER_SUM;
    RH_PL_SMUL_APPLY]);;

let RH_BOSE_MEASURE_NORM_LE = prove
 (`!f:pl. rh_pl_fun f (vec 0) = &0
          ==> ?C. &0 <= C /\ !P. abs (rh_pl_fun f P) <= C * norm P`,
  REPEAT STRIP_TAC THEN MP_TAC(SPEC `f:pl` RH_PL_EXISTS_LIPSCHITZ) THEN
  MATCH_MP_TAC MONO_EXISTS THEN ASM_SMT_TAC[VECTOR_SUB_RZERO]);;

let RH_BOSE_MEASURE_LINEAR_GROWTH = prove
 (`!f:pl. rh_pl_fun f (vec 0) = &0
          ==> ?C. !P. abs (rh_pl_fun f P) <= C * (&1 + norm P)`,
  ASM_SMT_TAC[RH_BOSE_MEASURE_NORM_LE]);;

(* ------------------------------------------------------------------------- *)
(* Bose integrability.                                                       *)
(* ------------------------------------------------------------------------- *)

let RH_PRESSURE_MEASURE_HINGE_PL_CONTINUOUS_ON = prove
 (`!f:pl. (lift o rh_pl_fun f) continuous_on (:real^2)`,
  GEN_TAC THEN MP_TAC(SPEC `f:pl` RH_PL_CONTINUOUS) THEN
  REWRITE_TAC[CONTINUOUS_MAP_EQ_LIFT; CONTINUOUS_MAP_EUCLIDEAN_EUCLIDEAN]);;

let RH_PRESSURE_MEASURE_HINGE_ZERO_SET = prove
 (`!s:pl. lebesgue_measurable {x:real^2 | rh_pl_fun s x = &0}`,
  GEN_TAC THEN MATCH_MP_TAC LEBESGUE_MEASURABLE_CLOSED THEN
  MP_TAC(INST [`vec 0:real^1`,`a:real^1`]
    (ISPECL [`lift o rh_pl_fun s`; `(:real^2)`]
            CONTINUOUS_CLOSED_PREIMAGE_CONSTANT)) THEN
  REWRITE_TAC[RH_PRESSURE_MEASURE_HINGE_PL_CONTINUOUS_ON; CLOSED_UNIV;
              IN_UNIV; o_THM; GSYM LIFT_NUM; LIFT_EQ]);;

let RH_INTEGRABLE_BOSE_OF_LE = prove
 (`!(f:real^2->real) t.
        (lift o f) measurable_on (:real^2) /\
        (?e. &0 < e /\ !P. norm P < e ==> f P = &0) /\
        (?C. !P. abs (f P) <= C * (&1 + norm P))
        ==> rh_bose_integrable t f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `\P:real^2. abs((f:real^2->real) P)`
         RH_BOSE_MEASURE_EXISTS_SUM) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:pl` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[rh_bose_integrable] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(\p. lift(rh_bose_measure_density t p * rh_pl_fun s p))
    absolutely_integrable_on (:real^2)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`s:pl`; `t:real`] RH_BOSE_MEASURE_IS_SUM_INTEGRABLE) THEN
    ASM_SIMP_TAC[rh_bose_integrable];
    ALL_TAC] THEN
  MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_ABSOLUTELY_INTEGRABLE THEN
  EXISTS_TAC `\p. lift(rh_bose_measure_density t p * rh_pl_fun s p)` THEN
  ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE; IN_UNIV] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    X_GEN_TAC `x:real^2` THEN REWRITE_TAC[NORM_LIFT; LIFT_DROP; REAL_ABS_MUL] THEN
    MP_TAC(SPECL [`t:real`; `x:real^2`]
           RH_BOSE_PROJ_DENSITY_NONNEG) THEN
    DISCH_TAC THEN ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `(\p. lift(rh_bose_measure_density t p * f p)) =
    (\p. lift((rh_bose_measure_density t p * rh_pl_fun s p) *
              (f p / (if rh_pl_fun s p = &0 then &1 else rh_pl_fun s p))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:real^2` THEN AP_TERM_TAC THEN
    COND_CASES_TAC THENL
     [SUBGOAL_THEN `(f:real^2->real) x = &0` SUBST1_TAC THENL
       [ASM_SMT_TAC[];
        ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_MUL_LZERO]];
      UNDISCH_TAC `~(rh_pl_fun s x = &0)` THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  MATCH_MP_TAC MEASURABLE_ON_LIFT_MUL THEN CONJ_TAC THENL
   [ASM_SMT_TAC[ABSOLUTELY_INTEGRABLE_MEASURABLE]; ALL_TAC] THEN
  MATCH_MP_TAC MEASURABLE_ON_LIFT_DIV THEN REPEAT CONJ_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[o_DEF]) THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[COND_RAND] THEN MATCH_MP_TAC MEASURABLE_ON_CASES THEN
    ASM_SMT_TAC[RH_PRESSURE_MEASURE_HINGE_ZERO_SET; MEASURABLE_ON_CONST;
      CONTINUOUS_IMP_MEASURABLE_ON; RH_PRESSURE_MEASURE_HINGE_PL_CONTINUOUS_ON; o_DEF];
    MATCH_MP_TAC(MESON[NEGLIGIBLE_EMPTY] `(s:real^2->bool) = {} ==> negligible s`) THEN
    ASM_SMT_TAC[]]);;

let RH_PL_INTEGRABLE_BOSE = prove
 (`!(h:pl) t.
        (?e. &0 < e /\ !P. norm P < e ==> rh_pl_fun h P = &0)
        ==> rh_bose_integrable t (rh_pl_fun h)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_INTEGRABLE_BOSE_OF_LE THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON THEN
    REWRITE_TAC[RH_PRESSURE_MEASURE_HINGE_PL_CONTINUOUS_ON];
    ASM_MESON_TAC[];
    ASM_SIMP_TAC[RH_BOSE_MEASURE_LINEAR_GROWTH; NORM_0]]);;

let RH_INTEGRABLE_HINGES = prove
 (`!(s:(real^(2,1)finite_sum)list) t.
        (!p. MEM p s ==> rh_pair_b p < &0)
        ==> rh_bose_integrable t (rh_pl_fun (rh_hinges s))`,
  MESON_TAC[RH_BOSE_MEASURE_IS_SUM_OF_LIST;
            RH_BOSE_MEASURE_IS_SUM_INTEGRABLE]);;
