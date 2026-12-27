(* ========================================================================= *)
(* Further rules for raising readings: a probe at a shifted world, the       *)
(* raise of the reading of a probe, its comparison, and the cost of the      *)
(* full tap at a vertical site.                                              *)
(*                                                                           *)
(*   BEAL_PC_WORLD_HAS_SHIFT_NEG     a probe at a shifted world              *)
(*   BEAL_PC_PROBE_RAISE_READ        the raise of the reading of a probe     *)
(*   BEAL_PC_PROBE_UB_RAISE_READ     its comparison                          *)
(*   BEAL_PC_READ_COST_TAP_DRIFT     the cost of the full tap at a vertical  *)
(*                                   site                                    *)
(*                                                                           *)
(* Encoding (the public constants of the probe calculus): L:beal_series;     *)
(* W:beal_pc_world; Y:I->(idx)group with beal_pc_probe L si Y P;             *)
(* A:I->beal_env with beal_pc_envs A (the carriers                           *)
(* \i. beal_cone_env_carrier (A i) are finite and nonempty); the map of a    *)
(* reading is f:I->idx->idx typed on the carriers at every index;            *)
(* eventually along the net of the series is eventually .. (FST L); the      *)
(* bottom of readings is beal_pc_read_bot L A, the sup is beal_pc_read_sup;  *)
(* up t is beal_cone_up t; the drift is beal_cone_env_drift (A i) a; an      *)
(* asymptotic equation is beal_asym_eq (FST L); the full tap at up t is      *)
(* beal_pc_read_tap L A (beal_cone_up t) (\i x. x).                          *)
(* Side hypotheses.                                                          *)
(* - BEAL_PC_WORLD_HAS_SHIFT_NEG: an equivalence between two normalized      *)
(*   sides (a probe at the world W shifted, a probe at W;                    *)
(*   BEAL_PC_WORLD_SHIFT): no hypothesis on W or y, as in the public law     *)
(*   BEAL_PC_WORLD_HAS_SHIFT.                                                *)
(* - BEAL_PC_PROBE_RAISE_READ: an equation between two readings (both sides  *)
(*   are readings by the typing laws), so HOL equality.                      *)
(* - BEAL_PC_PROBE_UB_RAISE_READ: the defect is an asymptotic argument of    *)
(*   beal_pc_read_ub (congruence: BEAL_PC_READ_UB_CONGR).                    *)
(* - BEAL_PC_READ_COST_TAP_DRIFT uses the cost laws: the file needs          *)
(*   Beal/beal_cone.ml. beal_pc_envs A is explicit (no reading variable      *)
(*   carries it).                                                            *)
(* Inputs: Beal/beal_probe_calculus_raise.ml (through it the public laws of  *)
(* Beal/beal_probe_calculus_reading_laws.ml),                                *)
(* Beal/beal_probe_calculus_tensor_action.ml (BEAL_PC_READ_REALIZES_TAP,     *)
(* _REALIZES_COST), and for the cost laws Beal/beal_cone_costs.ml,           *)
(* Beal/beal_cone_costs_b.ml and Beal/beal_cone.ml                           *)
(* (BEAL_CONE_COSTS_COST_SHIFT).                                             *)
(* Proofs. The first three follow from the public laws of the probe          *)
(* calculus. BEAL_PC_READ_COST_TAP_DRIFT: the tap at --up t is the bottom    *)
(* reading (BEAL_PC_READ_EXT, BEAL_PC_WORLD_SEES_TAP, _ASSIGNS_ZERO and the  *)
(* cooling law BEAL_PC_WORLD_AT_COOL), so its cost is 0                      *)
(* (BEAL_PC_READ_COST_BOT); both taps are realized by tap bodies             *)
(* (BEAL_PC_READ_REALIZES_TAP, _REALIZES_COST), and the two body costs       *)
(* differ by the drift (BEAL_CONE_COSTS_COST_SHIFT with                      *)
(* BEAL_CONE_BODY_SEP_TAP, _SEP_ADD_RIGHT, _ADD_SHIFT, _SHIFT_TAP,           *)
(* _ADD_SYM); the asymptotic arithmetic is BEAL_ASYM_ARITH_TAC.              *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_raise.ml";;
needs "Beal/beal_cone_costs.ml";;
needs "Beal/beal_probe_calculus_tensor_action.ml";;
needs "Beal/beal_cone.ml";;
needs "Beal/beal_cone_costs_b.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A probe at a shifted world.                                               *)
(* ------------------------------------------------------------------------- *)

let BEAL_PC_WORLD_HAS_SHIFT_NEG = prove
 (`!(L:beal_series) W si Y P a y.
        beal_pc_series L /\ beal_pc_probe L si Y P
        ==> (beal_pc_world_has (beal_pc_world_shift W (--a)) P y <=>
             beal_pc_world_has W (beal_pc_probe_shift L si Y P a) y)`,
  ASM_SMT_TAC[BEAL_PC_WORLD_HAS_SHIFT; BEAL_PC_WORLD_SHIFT_SHIFT; VECTOR_ADD_LINV;
    BEAL_PC_WORLD_SHIFT_ZERO]);;

(* ------------------------------------------------------------------------- *)
(* Raising the reading of a probe.                                           *)
(* ------------------------------------------------------------------------- *)

let BEAL_PC_PROBE_RAISE_READ = prove
 (`!(L:beal_series) si Y A P f t.
        beal_pc_series L /\ beal_pc_envs A /\ beal_pc_probe L si Y P /\
        (!i c. c IN beal_cone_env_carrier (A i)
               ==> f i c IN group_carrier (Y i)) /\
        eventually (\i. beal_cone_env_typed (A i) si (f i)) (FST L) /\
        &0 <= t
        ==> beal_pc_read_raise L A (beal_pc_probe_read L si Y A P f) t =
            beal_pc_read_sup
              (beal_pc_read_raise L A (beal_pc_read_bot L A) t)
              (beal_pc_probe_read L si Y A
                 (beal_pc_probe_shift L si Y P (beal_cone_up t)) f)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_PC_READ_EXT THEN
  MAP_EVERY EXISTS_TAC [`L:beal_series`; `A:I->beal_env`] THEN
  ASM_SMT_TAC[BEAL_PC_READ_RAISE; BEAL_PC_READ_SUP; BEAL_PC_WORLD_SEES_SUP;
    BEAL_PC_WORLD_SEES_RAISE; BEAL_PC_WORLD_SEES_READ; BEAL_PC_WORLD_SEES_BOT;
    BEAL_PC_WORLD_SHIFT; BEAL_PC_WORLD_HAS_SHIFT_NEG; BEAL_PC_PROBE_SHIFT;
      BEAL_PC_READ_BOT; BEAL_PC_PROBE_READ]);;

let BEAL_PC_PROBE_UB_RAISE_READ = prove
 (`!(L:beal_series) si Y A P Q f t.
        beal_pc_series L /\ beal_pc_envs A /\
        beal_pc_probe L si Y P /\ beal_pc_probe L si Y Q /\
        (!i c. c IN beal_cone_env_carrier (A i)
               ==> f i c IN group_carrier (Y i)) /\
        eventually (\i. beal_cone_env_typed (A i) si (f i)) (FST L) /\
        &0 <= t
        ==> beal_pc_read_ub L A
              (beal_pc_read_raise L A (beal_pc_probe_read L si Y A P f) t)
              (beal_pc_read_raise L A (beal_pc_probe_read L si Y A Q f) t)
              (beal_pc_probe_defect L si Y P Q)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_PC_PROBE_RAISE_READ) THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `si:beal_sector`; `Y:I->(idx)group`; `A:I->beal_env`;
    `Q:beal_probe`; `f:I->idx->idx`; `t:real`] BEAL_PC_PROBE_RAISE_READ) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  MATCH_MP_TAC BEAL_PC_READ_UB_SUP_LEFT THEN
  ASM_SIMP_TAC[BEAL_PC_READ_RAISE; BEAL_PC_READ_BOT] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PC_PROBE_READ THEN ASM_SIMP_TAC[BEAL_PC_PROBE_SHIFT];
    MATCH_MP_TAC BEAL_PC_PROBE_READ THEN ASM_SIMP_TAC[BEAL_PC_PROBE_SHIFT];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `si:beal_sector`; `Y:I->(idx)group`;
    `P:beal_probe`; `Q:beal_probe`; `beal_cone_up t`]
   BEAL_PC_PROBE_DEFECT_SHIFT) THEN
  ASM_SMT_TAC[BEAL_PC_READ_UB_CONGR; BEAL_PC_PROBE_READ_UB;
    BEAL_PC_PROBE_SHIFT]);;

(* ------------------------------------------------------------------------- *)
(* The cost of the full tap at a vertical site.                              *)
(* ------------------------------------------------------------------------- *)

(* The cost of the full tap at up t is the drift (by the cost law            *)
(* BEAL_CONE_COSTS_COST_SHIFT)                                               *)
let BEAL_PC_READ_COST_TAP_DRIFT = prove
 (`!(L:beal_series) A t.
        beal_pc_series L /\ beal_pc_envs A /\ &0 <= t
        ==> beal_asym_eq (FST L)
              (beal_pc_read_cost L A
                 (beal_pc_read_tap L A (beal_cone_up t) (\(i:I) (x:idx). x)))
              (\i. beal_cone_env_drift (A i) (beal_cone_up t))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_pc_read_tap (L:beal_series) A (--beal_cone_up t)
                     (\(i:I) (x:idx). x) =
    beal_pc_read_bot L A`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_PC_READ_EXT THEN
    MAP_EVERY EXISTS_TAC [`L:beal_series`; `A:I->beal_env`] THEN
    ASM_SIMP_TAC[BEAL_PC_READ_TAP; BEAL_PC_READ_BOT] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[BEAL_PC_WORLD_SEES_TAP; BEAL_PC_WORLD_SEES_BOT; ETA_AX] THEN
    ASM_SMT_TAC[BEAL_PC_WORLD_AT_COOL; BEAL_CONE_TEMP_NEG; BEAL_CONE_TEMP_UP;
      BEAL_CONE_TEMP_ZERO; BEAL_PC_WORLD_ASSIGNS_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:real^2.
        beal_asym_eq (FST L)
          (beal_pc_read_cost (L:beal_series) A
             (beal_pc_read_tap L A a (\(i:I) (x:idx). x)))
          (\i. beal_cone_body_cost (SND L i) (beal_cone_env_carrier (A i))
                 (beal_cone_body_add (SND L i) (beal_cone_env_carrier (A i))
                    (beal_cone_body_tap (SND L i)
                       (beal_cone_env_carrier (A i)) (vec 0) (\x:idx. x))
                    (beal_cone_body_tap (SND L i)
                       (beal_cone_env_carrier (A i)) a (\x:idx. x)))
                 (A i))`
  (LABEL_TAC "cost") THENL
   [ASM_SMT_TAC[BEAL_PC_READ_REALIZES_COST; BEAL_PC_READ_TAP; BEAL_CONE_BODY_TAP;
     BEAL_PC_READ_REALIZES_TAP; beal_pc_series; beal_pc_envs];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i:I. beal_cone_body_cost (SND L i) (beal_cone_env_carrier (A i))
            (beal_cone_body_add (SND L i) (beal_cone_env_carrier (A i))
               (beal_cone_body_tap (SND L i)
                  (beal_cone_env_carrier (A i)) (vec 0) (\x:idx. x))
               (beal_cone_body_tap (SND L i)
                  (beal_cone_env_carrier (A i)) (beal_cone_up t)
                  (\x:idx. x)))
            (A i) =
          beal_cone_body_cost (SND (L:beal_series) i)
            (beal_cone_env_carrier (A i))
            (beal_cone_body_add (SND L i) (beal_cone_env_carrier (A i))
               (beal_cone_body_tap (SND L i)
                  (beal_cone_env_carrier (A i)) (vec 0) (\x:idx. x))
               (beal_cone_body_tap (SND L i)
                  (beal_cone_env_carrier (A i)) (--beal_cone_up t)
                  (\x:idx. x)))
            (A i) +
          beal_cone_env_drift (A i) (beal_cone_up t)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_COSTS_COST_SHIFT; BEAL_CONE_BODY_ADD; BEAL_CONE_BODY_TAP;
     BEAL_CONE_BODY_SEP_ADD_RIGHT; BEAL_CONE_BODY_SEP_TAP; BEAL_CONE_BODY_ADD_SHIFT;
     BEAL_CONE_BODY_SHIFT_TAP; VECTOR_ADD_LID; VECTOR_ADD_LINV; BEAL_CONE_BODY_ADD_SYM;
       beal_pc_series; beal_pc_envs];
    ALL_TAC] THEN
  USE_THEN "cost" (MP_TAC o SPEC `beal_cone_up t`) THEN
  REMOVE_THEN "cost" (MP_TAC o SPEC `--beal_cone_up t`) THEN
  MP_TAC(SPEC_ALL BEAL_PC_READ_COST_BOT) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 -> DISCH_THEN(fun th3 ->
    BEAL_ASYM_ARITH_TAC [th1; th2; th3]))));;

type_invention_error := false;;
