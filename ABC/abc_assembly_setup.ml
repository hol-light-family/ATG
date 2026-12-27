(* ========================================================================= *)
(* Making the advance choices: elementary bounds on the seed (Witt length,   *)
(* digit parameter, heights), a scale on the geometric grid, existence of a  *)
(* plan for every seed (from the sign design), and the choice of a suitable  *)
(* multiplicity q for all large T (ABC_ASSEMBLY_EVENTUALLY_FIT).             *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - A seed is seed:abc_seed with abc_seed sc seed for the scale sc, a plan  *)
(*   r:abc_assembly_plan with abc_assembly_plan sc seed r                    *)
(*   (ABC/abc_assembly_plan.ml); the theorems state abc_scale sc and the     *)
(*   other validity hypotheses explicitly where they are needed.             *)
(* - Labels are the numbers i < abc_scale_big_n sc.                          *)
(* - That abc_seed_s seed is not zero is ABC_SEED_S_POS.                     *)
(* - That a seed has a plan is the existence of r with                       *)
(*   abc_assembly_plan sc seed r (ABC_ASSEMBLY_PLAN_EXISTS). The sign design *)
(*   is not a hypothesis: the proof cites the theorem ABC_POLAR_SIGNS of     *)
(*   ABC/abc_polar_signs.ml on the universe of idx, the type of the axis     *)
(*   (this file therefore also needs that file).                             *)
(* - Eventually for natural numbers is written out,                          *)
(*   ?N. !n. N <= n ==> P n. T is written TT (T is a HOL constant).          *)
(* - ABC_ASSEMBLY_SETUP_ROUNDED is the lemma for                             *)
(*   ABC_ASSEMBLY_EVENTUALLY_FIT.                                            *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_assembly_plan.ml";;
needs "ABC/abc_scale_power.ml";;
needs "ABC/abc_polar_signs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Elementary bounds on a seed.                                              *)
(* ------------------------------------------------------------------------- *)

let ABC_SEED_TWO_LE_S = prove
 (`!(sc:real#num) (seed:abc_seed). abc_seed sc seed ==> 2 <= abc_seed_s seed`,
  ASM_SMT_TAC[abc_seed]);;

let ABC_SEED_S_POS = prove
 (`!(sc:real#num) (seed:abc_seed). abc_seed sc seed ==> 0 < abc_seed_s seed`,
  MESON_TAC[ABC_SEED_TWO_LE_S; ARITH_RULE `2 <= s ==> 0 < s`]);;

let ABC_SEED_POW_LE_K = prove
 (`!(sc:real#num) (seed:abc_seed).
        abc_seed sc seed ==> abc_scale_s sc pow 225 <= abc_seed_k seed`,
  ASM_SMT_TAC[abc_seed; REAL_EXP_LE_X]);;

let ABC_SEED_ONE_LE_K = prove
 (`!(sc:real#num) (seed:abc_seed).
        abc_scale sc /\ abc_seed sc seed ==> &1 <= abc_seed_k seed`,
  ASM_SMT_TAC[ABC_SEED_POW_LE_K; REAL_POW_LE_1; ABC_SCALE_S_GT_ONE]);;

let ABC_SEED_K_POS = prove
 (`!(sc:real#num) (seed:abc_seed).
        abc_scale sc /\ abc_seed sc seed ==> &0 < abc_seed_k seed`,
  MESON_TAC[ABC_SEED_ONE_LE_K; REAL_ARITH `&1 <= x ==> &0 < x`]);;

let ABC_SEED_K_LE_DIV = prove
 (`!(sc:real#num) (seed:abc_seed) (i:num).
        abc_scale sc /\ abc_seed sc seed /\ i < abc_scale_big_n sc
        ==> abc_seed_k seed <= abc_seed_h seed i / abc_seed_k seed`,
  ASM_SMT_TAC[ABC_SEED_K_POS; REAL_LE_RDIV_EQ; abc_seed]);;

let ABC_SEED_ONE_LE_H = prove
 (`!(sc:real#num) (seed:abc_seed) (i:num).
        abc_scale sc /\ abc_seed sc seed /\ i < abc_scale_big_n sc
        ==> &1 <= abc_seed_h seed i`,
  ASM_SMT_TAC[ABC_SEED_ONE_LE_K; REAL_POW_LE_1; abc_seed]);;

let ABC_SEED_H_POS = prove
 (`!(sc:real#num) (seed:abc_seed) (i:num).
        abc_scale sc /\ abc_seed sc seed /\ i < abc_scale_big_n sc
        ==> &0 < abc_seed_h seed i`,
  MESON_TAC[ABC_SEED_ONE_LE_H; REAL_ARITH `&1 <= x ==> &0 < x`]);;

(* ------------------------------------------------------------------------- *)
(* A scale on the geometric grid.                                            *)
(* ------------------------------------------------------------------------- *)

let ABC_ASSEMBLY_EXISTS_GRID_SCALE = prove
 (`!u x s:real.
        &1 <= s /\ &0 < u /\ u <= x
        ==> ?v. (?t:num. v = (&1 + &1 / (&8 * s)) pow t * u) /\
                x <= v /\ v <= &2 * x`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `r = &1 + &1 / (&8 * s)` THEN
  SUBGOAL_THEN `&1 < r /\ r <= &2` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN
    SUBGOAL_THEN `&0 < &1 / (&8 * s) /\ &1 / (&8 * s) <= &1` MP_TAC THENL
     [ASM_SMT_TAC[REAL_LT_DIV; REAL_LE_LDIV_EQ];
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `?t:num. x <= r pow t * u` MP_TAC THENL
   [MP_TAC(SPECL [`r:real`; `x / u`] REAL_ARCH_POW) THEN
    ASM_SMT_TAC[REAL_LT_IMP_LE; REAL_LT_LDIV_EQ];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `r pow t * u` THEN
  CONJ_TAC THENL [MESON_TAC[]; ASM_REWRITE_TAC[]] THEN
  POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
  STRUCT_CASES_TAC(SPEC `t:num` num_CASES) THENL
   [REWRITE_TAC[real_pow] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
  REWRITE_TAC[ARITH_RULE `n < SUC n`; REAL_NOT_LE; real_pow] THEN
  DISCH_TAC THEN REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
  TRANS_TAC REAL_LE_TRANS `&2 * r pow n * u` THEN ASM_SMT_TAC[REAL_LE_RMUL;
    REAL_LE_MUL; REAL_POW_LE]);;

(* ------------------------------------------------------------------------- *)
(* Every seed has a plan.                                                    *)
(* ------------------------------------------------------------------------- *)

let ABC_ASSEMBLY_PLAN_EXISTS = prove
 (`!(sc:real#num) (seed:abc_seed).
        abc_scale sc /\ abc_seed sc seed
        ==> ?r. abc_assembly_plan sc seed r`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?A:num->idx->int.
        (!j x. j < abc_scale_n sc /\ x IN abc_seed_axis seed
               ==> abs(A j x) = &1:int) /\
        abc_polar_moments {j:num | j < abc_scale_n sc} (abc_seed_axis seed) A`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `(:idx)` ABC_POLAR_SIGNS) THEN
    ASM_SMT_TAC[abc_seed];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= &(abc_seed_s seed)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_SEED_TWO_LE_S];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`&100 * abc_scale_s sc pow 196`; `abc_scale_s sc pow 214`;
                 `&(abc_seed_s seed)`] ABC_ASSEMBLY_EXISTS_GRID_SCALE) THEN
  ASM_SIMP_TAC[REAL_LT_MUL; REAL_POW_LT; ABC_SCALE_S_POS;
               REAL_ARITH `&0 < &100`] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC ABC_SCALE_MUL_POWER_LE THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `hub:real`
    (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `&0 < hub` ASSUME_TAC THENL
   [TRANS_TAC REAL_LTE_TRANS `abc_scale_s sc pow 214` THEN
    ASM_SIMP_TAC[REAL_POW_LT; ABC_SCALE_S_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. ?v. i < abc_scale_big_n sc
            ==> (?t:num. v = (&1 + &1 / (&8 * &(abc_seed_s seed))) pow t *
                             hub) /\
                &10 * (abc_seed_h seed i / abc_seed_k seed) <= v /\
                v <= &2 * &10 * (abc_seed_h seed i / abc_seed_k seed)`
  MP_TAC THENL
   [X_GEN_TAC `i:num` THEN ASM_CASES_TAC `i < abc_scale_big_n sc` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ABC_ASSEMBLY_EXISTS_GRID_SCALE THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS `&2 * abc_scale_s sc pow 214` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    ASM_SIMP_TAC[REAL_POW_LE; ABC_SCALE_S_POS; REAL_LT_IMP_LE] THEN
    TRANS_TAC REAL_LE_TRANS `abc_seed_k seed` THEN
    ASM_SIMP_TAC[ABC_SEED_K_LE_DIV] THEN
    TRANS_TAC REAL_LE_TRANS `abc_scale_s sc pow 225` THEN
    ASM_SIMP_TAC[ABC_SEED_POW_LE_K] THEN
    MATCH_MP_TAC REAL_POW_MONO THEN
    ASM_SIMP_TAC[ABC_SCALE_S_GT_ONE; REAL_LT_IMP_LE] THEN ARITH_TAC;
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `far:num->real`)] THEN
  EXISTS_TAC
   `abc_assembly_plan_mk A (&100 * abc_scale_s sc pow 196) hub far` THEN
  REWRITE_TAC[abc_assembly_plan; abc_assembly_plan_a; abc_assembly_plan_start;
              abc_assembly_plan_hub; abc_assembly_plan_far] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Choice of the multiplicity q.                                             *)
(* ------------------------------------------------------------------------- *)

let ABC_ASSEMBLY_SETUP_ROUNDED = prove
 (`!(c:real) (L:num).
        &0 < c
        ==> ?N. !TT:num. N <= TT
                ==> ?q:num. L <= q /\ q <= TT EXP 2 /\
                            c * &q <= &TT /\ &TT <= &2 * c * &q`,
  REPEAT STRIP_TAC THEN
  X_CHOOSE_TAC `N:num`
   (SPEC `&2 * c * (&L + &1) + inv c` REAL_ARCH_SIMPLE) THEN
  EXISTS_TAC `N:num` THEN X_GEN_TAC `TT:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&2 * c * (&L + &1) + inv c <= &TT` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `&N` THEN ASM_REWRITE_TAC[REAL_OF_NUM_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < inv c /\ &2 * c <= &2 * c * (&L + &1)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_INV; REAL_LE_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `?q:num. &TT <= &2 * c * &q` MP_TAC THENL
   [ASM_SMT_TAC[REAL_ARCH];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[] THEN
  POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
  STRUCT_CASES_TAC(SPEC `q:num` num_CASES) THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN DISCH_THEN(MP_TAC o SPEC `n:num`) THEN
  REWRITE_TAC[ARITH_RULE `n < SUC n`; REAL_NOT_LE] THEN DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM REAL_OF_NUM_SUC]) THEN
  SUBGOAL_THEN `c * (&n + &1) <= &TT` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM REAL_OF_NUM_SUC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
    SUBGOAL_THEN `c * &n <= c * &L` MP_TAC THENL
     [ASM_SMT_TAC[REAL_LE_LMUL];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= c * &TT` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_MUL_RINV; REAL_LE_LMUL];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_POW; REAL_POW_2;
              GSYM REAL_OF_NUM_SUC] THEN
  TRANS_TAC REAL_LE_TRANS `(&n + &1) * (c * &TT)` THEN CONJ_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ONCE_REWRITE_TAC[REAL_ARITH `(a:real) * (c * t) = (c * a) * t`] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_POS]]);;

let ABC_ASSEMBLY_EVENTUALLY_FIT = prove
 (`!(sc:real#num) (p:num->bool).
        abc_scale sc /\ (?N. !q. N <= q ==> p q)
        ==> ?N. !TT:num. N <= TT ==> ?q. abc_assembly_fits sc TT q /\ p q`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `M:num`)) THEN
  MP_TAC(SPECL [`abc_scale_gamma sc * &(abc_scale_n sc)`; `MAX 2 M`]
    ABC_ASSEMBLY_SETUP_ROUNDED) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN
    ASM_SIMP_TAC[ABC_SCALE_GAMMA_POS; REAL_OF_NUM_LT; ABC_SCALE_N_POS];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` (fun th ->
    EXISTS_TAC `N:num` THEN X_GEN_TAC `TT:num` THEN
    DISCH_THEN(MP_TAC o MATCH_MP th))) THEN
  ASM_SMT_TAC[abc_assembly_fits]);;
