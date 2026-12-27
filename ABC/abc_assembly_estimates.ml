(* ========================================================================= *)
(* Numerical consequences of a plan: the aperture a is at most 1/4, the      *)
(* scales start <= hub <= far i are positive and above the expansion         *)
(* thresholds, the mask budgets, the smallness of the encoded inputs y at    *)
(* the far scale, the leakage of the initial and follow-on moves, and the    *)
(* height cost of the composed transports (ABC_ASSEMBLY_PLAN_HEIGHT).        *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Every theorem ABC_ASSEMBLY_PLAN_... about a plan r of a seed has the    *)
(*   hypotheses abc_scale sc /\ abc_seed sc seed /\ abc_assembly_plan sc     *)
(*   seed r; labels i < abc_scale_big_n sc, channels j < abc_scale_n sc.     *)
(* - ABC_SCALE_INV_A holds for every pair sc (no hypothesis), since          *)
(*   1 / (1 / x) = x for all real x in HOL.                                  *)
(* - ABC_ASSEMBLY_PLAN_HEIGHT: the sum is bracketed ((b + 0) + b) + a, with  *)
(*   a = (q hub) exp start, b = (q far i) exp hub (the network costs)        *)
(*   written out.                                                            *)
(* - Lemmas: ABC_ASSEMBLY_PLAN_TRAVEL_PRICE; ABC_ASSEMBLY_ESTIMATES_PLAN,    *)
(*   _PLAN_FAR, _SEED and _SIGNS (components of plans and seeds), _S_GE      *)
(*   (S >= 10^10), _LAM_B and _KAPPA_B (lam B = S^195, kappa B = S^211),     *)
(*   _DIV_LE_INV (a / k <= inv d from a d <= k).                             *)
(* - T is written TT (T is a HOL constant).                                  *)
(* Priority: real.                                                           *)
(* ========================================================================= *)
(* Pruned for this repository: 23 of the 24 theorems of this file are kept.  *)

type_invention_error := false;;
needs "ABC/abc_assembly_setup.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The aperture.                                                             *)
(* ------------------------------------------------------------------------- *)

let ABC_ASSEMBLY_ESTIMATES_S_GE = prove
 (`!sc:real#num. abc_scale sc ==> &10000000000 <= abc_scale_s sc`,
  ASM_SMT_TAC[abc_scale]);;

let ABC_SCALE_A_LE = prove
 (`!sc:real#num. abc_scale sc ==> abc_scale_a sc <= &1 / &4`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[abc_scale_a; real_div; REAL_MUL_LID] THEN
  MATCH_MP_TAC REAL_LE_INV2 THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  TRANS_TAC REAL_LE_TRANS `abc_scale_s sc` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[ABC_ASSEMBLY_ESTIMATES_S_GE];
    ASM_SMT_TAC[REAL_POW_MONO; ABC_SCALE_S_GT_ONE]]);;

let ABC_SCALE_INV_A = prove
 (`!sc:real#num. &1 / abc_scale_a sc = abc_scale_s sc pow 7`,
  REWRITE_TAC[abc_scale_a; real_div; REAL_MUL_LID; REAL_INV_INV]);;

(* ------------------------------------------------------------------------- *)
(* The scales of a plan.                                                     *)
(* ------------------------------------------------------------------------- *)

let ABC_ASSEMBLY_ESTIMATES_PLAN = prove
 (`!(sc:real#num) (seed:abc_seed) (r:abc_assembly_plan).
        abc_assembly_plan sc seed r
        ==> abc_assembly_plan_start r = &100 * abc_scale_s sc pow 196 /\
            abc_scale_s sc pow 214 <= abc_assembly_plan_hub r /\
            abc_assembly_plan_hub r <= &2 * abc_scale_s sc pow 214`,
  SIMP_TAC[abc_assembly_plan]);;

let ABC_ASSEMBLY_PLAN_START_LE_HUB = prove
 (`!(sc:real#num) (seed:abc_seed) (r:abc_assembly_plan).
        abc_scale sc /\ abc_seed sc seed /\ abc_assembly_plan sc seed r
        ==> abc_assembly_plan_start r <= abc_assembly_plan_hub r`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_ASSEMBLY_ESTIMATES_PLAN) THEN
  ASM_REWRITE_TAC[] THEN
  TRANS_TAC REAL_LE_TRANS `abc_scale_s sc pow 214` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ABC_SCALE_MUL_POWER_LE THEN ASM_SMT_TAC[]);;

let ABC_ASSEMBLY_PLAN_START_POS = prove
 (`!(sc:real#num) (seed:abc_seed) (r:abc_assembly_plan).
        abc_scale sc /\ abc_seed sc seed /\ abc_assembly_plan sc seed r
        ==> &0 < abc_assembly_plan_start r`,
  ASM_SMT_TAC[ABC_ASSEMBLY_ESTIMATES_PLAN; REAL_POW_LT;
    ABC_SCALE_S_POS]);;

let ABC_ASSEMBLY_PLAN_HUB_POS = prove
 (`!(sc:real#num) (seed:abc_seed) (r:abc_assembly_plan).
        abc_scale sc /\ abc_seed sc seed /\ abc_assembly_plan sc seed r
        ==> &0 < abc_assembly_plan_hub r`,
  MESON_TAC[ABC_ASSEMBLY_PLAN_START_POS; ABC_ASSEMBLY_PLAN_START_LE_HUB;
            REAL_LTE_TRANS]);;

let ABC_ASSEMBLY_ESTIMATES_PLAN_FAR = prove
 (`!(sc:real#num) (seed:abc_seed) (r:abc_assembly_plan) (i:num).
        abc_assembly_plan sc seed r /\ i < abc_scale_big_n sc
        ==> (?t:num. abc_assembly_plan_far r i =
                     (&1 + &1 / (&8 * &(abc_seed_s seed))) pow t *
                     abc_assembly_plan_hub r) /\
            &10 * (abc_seed_h seed i / abc_seed_k seed) <=
            abc_assembly_plan_far r i /\
            abc_assembly_plan_far r i <=
            &20 * (abc_seed_h seed i / abc_seed_k seed)`,
  SIMP_TAC[abc_assembly_plan]);;

let ABC_ASSEMBLY_PLAN_HUB_LE_FAR = prove
 (`!(sc:real#num) (seed:abc_seed) (r:abc_assembly_plan) (i:num).
        abc_scale sc /\ abc_seed sc seed /\ abc_assembly_plan sc seed r /\
        i < abc_scale_big_n sc
        ==> abc_assembly_plan_hub r <= abc_assembly_plan_far r i`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_ASSEMBLY_ESTIMATES_PLAN_FAR) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:num` SUBST1_TAC o CONJUNCT1) THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
  ASM_SMT_TAC[REAL_LE_RMUL; REAL_POW_LE_1; REAL_LE_DIV;
    ABC_ASSEMBLY_PLAN_HUB_POS]);;

(* ------------------------------------------------------------------------- *)
(* Starting thresholds for box expansion.                                    *)
(* ------------------------------------------------------------------------- *)

let ABC_ASSEMBLY_PLAN_THRESHOLD = prove
 (`!(sc:real#num) (seed:abc_seed) (r:abc_assembly_plan).
        abc_scale sc /\ abc_seed sc seed /\ abc_assembly_plan sc seed r
        ==> (abc_scale_s sc pow 7) pow 8 <= abc_assembly_plan_start r`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_ASSEMBLY_ESTIMATES_PLAN) THEN
  ASM_REWRITE_TAC[REAL_POW_POW] THEN CONV_TAC NUM_REDUCE_CONV THEN
  TRANS_TAC REAL_LE_TRANS `abc_scale_s sc pow 196` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_MONO THEN
    ASM_SIMP_TAC[ABC_SCALE_S_GT_ONE; REAL_LT_IMP_LE] THEN ARITH_TAC;
    MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> x <= &100 * x`) THEN
    ASM_SIMP_TAC[REAL_POW_LE; ABC_SCALE_S_POS; REAL_LT_IMP_LE]]);;

let ABC_ASSEMBLY_ESTIMATES_SEED = prove
 (`!(sc:real#num) (seed:abc_seed).
        abc_seed sc seed
        ==> &(abc_seed_s seed) <= abc_scale_s sc /\
            FINITE (abc_seed_axis seed) /\ ~(abc_seed_axis seed = {}) /\
            (!i. i < abc_scale_big_n sc
                 ==> abc_seed_k seed * log(&(CARD (abc_seed_axis seed))) <=
                     abc_seed_h seed i) /\
            (!i x. i < abc_scale_big_n sc /\ x IN abc_seed_axis seed
                   ==> abs(real_of_int(abc_seed_z seed i x)) <=
                       exp(&2 * abc_seed_h seed i / abc_seed_k seed))`,
  SIMP_TAC[abc_seed]);;

let ABC_ASSEMBLY_PLAN_THRESHOLD_PRIME = prove
 (`!(sc:real#num) (seed:abc_seed) (r:abc_assembly_plan).
        abc_scale sc /\ abc_seed sc seed /\ abc_assembly_plan sc seed r
        ==> &(abc_seed_s seed) pow 4 <= abc_assembly_plan_start r`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `(abc_scale_s sc pow 7) pow 8` THEN
  ASM_SIMP_TAC[ABC_ASSEMBLY_PLAN_THRESHOLD] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_ASSEMBLY_ESTIMATES_SEED) THEN
  TRANS_TAC REAL_LE_TRANS `abc_scale_s sc pow 4` THEN ASM_SMT_TAC[REAL_POW_LE2;
    REAL_POW_POW; REAL_POW_MONO; ABC_SCALE_S_GT_ONE]);;

(* ------------------------------------------------------------------------- *)
(* Mask budgets.                                                             *)
(* ------------------------------------------------------------------------- *)

let ABC_ASSEMBLY_PLAN_BUDGET_START = prove
 (`!(sc:real#num) (seed:abc_seed) (r:abc_assembly_plan).
        abc_scale sc /\ abc_seed sc seed /\ abc_assembly_plan sc seed r
        ==> &4 * &(abc_seed_s seed) pow 3 * abc_assembly_plan_start r
            <= abc_scale_b sc`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_ASSEMBLY_ESTIMATES_PLAN) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_ASSEMBLY_ESTIMATES_SEED) THEN
  ASM_REWRITE_TAC[abc_scale_b] THEN
  TRANS_TAC REAL_LE_TRANS `&400 * abc_scale_s sc pow 199` THEN CONJ_TAC THENL
   [SUBGOAL_THEN `abc_scale_s sc pow 199 =
                  abc_scale_s sc pow 3 * abc_scale_s sc pow 196`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_POW_ADD] THEN CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH
     `a * y <= b * y ==> &4 * a * &100 * y <= &400 * b * y`) THEN
    ASM_SMT_TAC[REAL_LE_RMUL; REAL_POW_LE; REAL_POW_LE2];
    MATCH_MP_TAC ABC_SCALE_MUL_POWER_LE THEN ASM_SMT_TAC[]]);;

let ABC_ASSEMBLY_PLAN_BUDGET_HUB = prove
 (`!(sc:real#num) (seed:abc_seed) (r:abc_assembly_plan).
        abc_scale sc /\ abc_seed sc seed /\ abc_assembly_plan sc seed r
        ==> &4 * &(abc_seed_s seed) pow 3 * abc_assembly_plan_hub r
            <= abc_scale_cmask sc * abc_scale_b sc`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_ASSEMBLY_ESTIMATES_PLAN) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_ASSEMBLY_ESTIMATES_SEED) THEN
  REWRITE_TAC[abc_scale_b; abc_scale_cmask; GSYM REAL_POW_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  TRANS_TAC REAL_LE_TRANS `&8 * abc_scale_s sc pow 217` THEN CONJ_TAC THENL
   [SUBGOAL_THEN `abc_scale_s sc pow 217 =
                  abc_scale_s sc pow 3 * abc_scale_s sc pow 214`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_POW_ADD] THEN CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH
     `&0 <= a /\ a * h <= b * &2 * y ==> &4 * a * h <= &8 * b * y`) THEN
    ASM_SMT_TAC[REAL_POW_LE; REAL_LE_MUL2; REAL_POW_LE2];
    MATCH_MP_TAC ABC_SCALE_MUL_POWER_LE THEN ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* At the far scale the encoded input is small.                              *)
(* ------------------------------------------------------------------------- *)

let ABC_ASSEMBLY_ESTIMATES_SIGNS = prove
 (`!(sc:real#num) (seed:abc_seed) (r:abc_assembly_plan) (j:num) (x:idx).
        abc_assembly_plan sc seed r /\
        j < abc_scale_n sc /\ x IN abc_seed_axis seed
        ==> abs(real_of_int(abc_assembly_plan_a r j x)) = &1`,
  ASM_SMT_TAC[abc_assembly_plan]);;

let ABC_ASSEMBLY_PLAN_Y_SMALL = prove
 (`!(sc:real#num) (seed:abc_seed) (r:abc_assembly_plan) (i:num) (j:num).
        abc_scale sc /\ abc_seed sc seed /\ abc_assembly_plan sc seed r /\
        i < abc_scale_big_n sc /\ j < abc_scale_n sc
        ==> abs(real_of_int(abc_assembly_plan_y seed r i j)) <=
            exp(abc_assembly_plan_far r i / &2)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_ASSEMBLY_ESTIMATES_SEED) THEN
  MP_TAC(SPEC_ALL ABC_ASSEMBLY_ESTIMATES_PLAN_FAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
  REWRITE_TAC[abc_assembly_plan_y; int_isum; int_mul_th] THEN
  TRANS_TAC REAL_LE_TRANS
   `&(CARD(abc_seed_axis seed)) *
    exp(&2 * abc_seed_h seed i / abc_seed_k seed)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[SUM_ABS_LE; REAL_ABS_MUL;
     ABC_ASSEMBLY_ESTIMATES_SIGNS; SUM_CONST];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `exp(abc_seed_h seed i / abc_seed_k seed) *
    exp(&2 * abc_seed_h seed i / abc_seed_k seed)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
    SUBGOAL_THEN `&0 < &(CARD(abc_seed_axis seed))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_OF_NUM_LT; LT_NZ; CARD_EQ_0];
        ALL_TAC] THEN
    ASM_SMT_TAC[EXP_LOG; REAL_EXP_MONO_LE; REAL_LE_RDIV_EQ; ABC_SEED_K_POS];
    ASM_SMT_TAC[REAL_EXP_ADD; REAL_EXP_MONO_LE]]);;

(* ------------------------------------------------------------------------- *)
(* Leakage of the initial expansion and of the three follow-on moves.        *)
(* ------------------------------------------------------------------------- *)

let ABC_ASSEMBLY_ESTIMATES_LAM_B = prove
 (`!sc:real#num.
        abc_scale sc
        ==> abc_scale_lam sc * abc_scale_b sc = abc_scale_s sc pow 195`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_scale_lam; abc_scale_b] THEN
  SUBGOAL_THEN `abc_scale_s sc pow 200 =
                abc_scale_s sc pow 5 * abc_scale_s sc pow 195`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_POW_ADD] THEN CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC(REAL_FIELD `~(x = &0) ==> &1 / x * (x * y) = y`) THEN
    ASM_SIMP_TAC[REAL_POW_NZ; REAL_LT_IMP_NZ; ABC_SCALE_S_POS]]);;

let ABC_ASSEMBLY_PLAN_LEAK_START = prove
 (`!(sc:real#num) (seed:abc_seed) (r:abc_assembly_plan).
        abc_scale sc /\ abc_seed sc seed /\ abc_assembly_plan sc seed r
        ==> exp(--abc_assembly_plan_start r / (&64 * &(abc_seed_s seed))) <=
            exp(--abc_scale_lam sc * abc_scale_b sc)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_ASSEMBLY_ESTIMATES_PLAN) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_ASSEMBLY_ESTIMATES_SEED) THEN
  REWRITE_TAC[REAL_EXP_MONO_LE; REAL_MUL_LNEG; real_div] THEN
  REWRITE_TAC[GSYM real_div; REAL_LE_NEG2] THEN
  ASM_SIMP_TAC[ABC_ASSEMBLY_ESTIMATES_LAM_B; REAL_LE_RDIV_EQ;
               REAL_ARITH `&0 < s ==> &0 < &64 * s`; REAL_OF_NUM_LT;
                 ABC_SEED_S_POS] THEN
  TRANS_TAC REAL_LE_TRANS `abc_scale_s sc pow 195 * (&64 * abc_scale_s sc)`
  THEN ASM_SMT_TAC[REAL_LE_LMUL; REAL_POW_LE]);;

let ABC_ASSEMBLY_ESTIMATES_KAPPA_B = prove
 (`!sc:real#num.
        abc_scale_kappa sc * abc_scale_b sc = abc_scale_s sc pow 211`,
  REWRITE_TAC[abc_scale_kappa; abc_scale_b; GSYM REAL_POW_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let ABC_ASSEMBLY_PLAN_LEAK_AFTER = prove
 (`!(sc:real#num) (seed:abc_seed) (r:abc_assembly_plan) (i:num).
        abc_scale sc /\ abc_seed sc seed /\ abc_assembly_plan sc seed r /\
        i < abc_scale_big_n sc
        ==> (exp(--abc_assembly_plan_hub r / (&64 * &(abc_seed_s seed))) +
             exp(--abc_assembly_plan_far r i / (&16 * &(abc_seed_s seed)))) +
            exp(--abc_assembly_plan_hub r / (&64 * &(abc_seed_s seed))) <=
            exp(--abc_scale_kappa sc * abc_scale_b sc)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_ASSEMBLY_ESTIMATES_PLAN) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_ASSEMBLY_ESTIMATES_SEED) THEN
  SUBGOAL_THEN `&0 < &(abc_seed_s seed)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_MESON_TAC[ABC_SEED_S_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < abc_scale_s sc` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABC_SCALE_S_POS]; ALL_TAC] THEN
  ABBREV_TAC `X = abc_assembly_plan_hub r * inv(&(abc_seed_s seed))` THEN
  ABBREV_TAC `Y = abc_assembly_plan_far r i * inv(&(abc_seed_s seed))` THEN
  SUBGOAL_THEN
   `--abc_assembly_plan_hub r / (&64 * &(abc_seed_s seed)) = --X / &64 /\
    --abc_assembly_plan_far r i / (&16 * &(abc_seed_s seed)) = --Y / &16`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_SMT_TAC[real_div; REAL_INV_MUL];
    ALL_TAC] THEN
  REWRITE_TAC[ABC_ASSEMBLY_ESTIMATES_KAPPA_B; REAL_MUL_LNEG] THEN
  SUBGOAL_THEN `abc_scale_s sc pow 213 <= X` ASSUME_TAC THENL
   [EXPAND_TAC "X" THEN
    TRANS_TAC REAL_LE_TRANS
     `abc_scale_s sc pow 214 * inv(abc_scale_s sc)` THEN CONJ_TAC THENL
     [REWRITE_TAC[ARITH_RULE `214 = SUC 213`; real_pow] THEN
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC(REAL_FIELD
       `~(s = &0) ==> (s * y) * inv s = y`) THEN
      ASM_SIMP_TAC[REAL_LT_IMP_NZ];
      ASM_SMT_TAC[REAL_LE_MUL2; REAL_LE_INV_EQ;
        REAL_LE_INV2]];
    ALL_TAC] THEN
  SUBGOAL_THEN `X <= Y` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_RMUL; REAL_LE_INV_EQ; ABC_ASSEMBLY_PLAN_HUB_LE_FAR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&64 * (abc_scale_s sc pow 211 + &2) <= abc_scale_s sc pow 213`
  ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `&192 * abc_scale_s sc pow 211` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_POW_LE_1];
      MATCH_MP_TAC ABC_SCALE_MUL_POWER_LE THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < abc_scale_s sc pow 213` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `exp(--Y / &16) <= exp(--X / &64)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_EXP_MONO_LE] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&3 * exp(--X / &64) <= exp(&2) * exp(--X / &64)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_RMUL; REAL_EXP_POS_LE; REAL_EXP_LE_X];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `exp(&2) * exp(--X / &64)` THEN
  ASM_SMT_TAC[REAL_EXP_ADD; REAL_EXP_MONO_LE]);;

(* ------------------------------------------------------------------------- *)
(* Height costs of the initial and follow-on transports together.            *)
(* ------------------------------------------------------------------------- *)

let ABC_ASSEMBLY_ESTIMATES_DIV_LE_INV = prove
 (`!a k d:real. &0 < k /\ &0 < d /\ a * d <= k ==> a / k <= inv d`,
  ASM_SMT_TAC[REAL_LE_LDIV_EQ; REAL_LE_RDIV_EQ]);;

let ABC_ASSEMBLY_PLAN_TRAVEL_PRICE = prove
 (`!(sc:real#num) (seed:abc_seed) (r:abc_assembly_plan).
        abc_scale sc /\ abc_seed sc seed /\ abc_assembly_plan sc seed r
        ==> &60 * exp(abc_assembly_plan_hub r) / abc_seed_k seed <=
            abc_scale_zeta sc * abc_scale_gamma sc / &4`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_ASSEMBLY_ESTIMATES_PLAN) THEN
  SUBGOAL_THEN `&0 < abc_scale_s sc` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABC_SCALE_S_POS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `&240 * abc_scale_s sc pow 4 * exp(abc_assembly_plan_hub r) <=
    abc_seed_k seed`
  ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `exp(abc_scale_s sc pow 225)` THEN CONJ_TAC THENL
     [ALL_TAC;
      UNDISCH_TAC `abc_seed sc seed` THEN SIMP_TAC[abc_seed]] THEN
    TRANS_TAC REAL_LE_TRANS
     `exp(abc_scale_s sc pow 214) * exp(&2 * abc_scale_s sc pow 214)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_SIMP_TAC[REAL_EXP_POS_LE; REAL_EXP_MONO_LE] THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[REAL_POW_LE];
        ALL_TAC] THEN
      TRANS_TAC REAL_LE_TRANS `abc_scale_s sc pow 214` THEN CONJ_TAC THENL
       [MATCH_MP_TAC ABC_SCALE_MUL_POWER_LE THEN ASM_SMT_TAC[];
        MP_TAC(SPEC `abc_scale_s sc pow 214` REAL_EXP_LE_X) THEN
        REAL_ARITH_TAC];
      REWRITE_TAC[GSYM REAL_EXP_ADD; REAL_EXP_MONO_LE;
        REAL_ARITH `x + &2 * x = &3 * x`] THEN
      MATCH_MP_TAC ABC_SCALE_MUL_POWER_LE THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abc_scale_zeta sc * abc_scale_gamma sc / &4 =
    inv(&4 * abc_scale_s sc pow 4)`
  SUBST1_TAC THENL
   [REWRITE_TAC[abc_scale_zeta; abc_scale_gamma] THEN
    UNDISCH_TAC `&0 < abc_scale_s sc` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_SMT_TAC[real_div; ABC_ASSEMBLY_ESTIMATES_DIV_LE_INV;
    REAL_POW_LT; ABC_SEED_K_POS]);;

let ABC_ASSEMBLY_PLAN_HEIGHT = prove
 (`!(sc:real#num) (seed:abc_seed) (r:abc_assembly_plan) (TT:num) (q:num)
    (i:num).
        abc_scale sc /\ abc_seed sc seed /\ abc_assembly_plan sc seed r /\
        abc_assembly_fits sc TT q /\ i < abc_scale_big_n sc
        ==> (((&q * abc_assembly_plan_far r i) *
              exp(abc_assembly_plan_hub r) + &0) +
             (&q * abc_assembly_plan_far r i) * exp(abc_assembly_plan_hub r)) +
            (&q * abc_assembly_plan_hub r) * exp(abc_assembly_plan_start r) <=
            abc_scale_zeta sc * (&TT * abc_seed_h seed i) /
            (&4 * &(abc_scale_n sc))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_ASSEMBLY_ESTIMATES_PLAN_FAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `&0 < abc_assembly_plan_hub r /\
                abc_assembly_plan_hub r <= abc_assembly_plan_far r i /\
                abc_assembly_plan_start r <= abc_assembly_plan_hub r /\
                &0 < abc_seed_h seed i /\ &0 < abc_seed_k seed /\
                &0 < abc_scale_zeta sc /\ &0 < &(abc_scale_n sc) /\
                &60 * exp(abc_assembly_plan_hub r) / abc_seed_k seed <=
                abc_scale_zeta sc * abc_scale_gamma sc / &4 /\
                abc_scale_gamma sc * &(abc_scale_n sc) * &q <= &TT`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_ASSEMBLY_PLAN_HUB_POS; ABC_ASSEMBLY_PLAN_HUB_LE_FAR;
      ABC_ASSEMBLY_PLAN_START_LE_HUB; ABC_SEED_H_POS; ABC_SEED_K_POS;
      ABC_SCALE_ZETA_POS; ABC_SCALE_N_POS;
      ABC_ASSEMBLY_PLAN_TRAVEL_PRICE; abc_assembly_fits];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `&3 * (&q * (&20 * (abc_seed_h seed i / abc_seed_k seed))) *
    exp(abc_assembly_plan_hub r)` THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `(&q * abc_assembly_plan_hub r) * exp(abc_assembly_plan_start r) <=
      (&q * abc_assembly_plan_far r i) * exp(abc_assembly_plan_hub r) /\
      (&q * abc_assembly_plan_far r i) * exp(abc_assembly_plan_hub r) <=
      (&q * (&20 * (abc_seed_h seed i / abc_seed_k seed))) *
    exp(abc_assembly_plan_hub r)`
    MP_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
    ASM_SMT_TAC[REAL_LE_MUL2; REAL_EXP_POS_LE; REAL_EXP_MONO_LE; REAL_LE_MUL];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `(abc_scale_zeta sc * abc_scale_gamma sc / &4) *
    (&q * abc_seed_h seed i)` THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `&3 * (&q * (&20 * (abc_seed_h seed i / abc_seed_k seed))) *
      exp(abc_assembly_plan_hub r) =
      (&60 * exp(abc_assembly_plan_hub r) / abc_seed_k seed) *
      (&q * abc_seed_h seed i)`
    SUBST1_TAC THENL
     [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SMT_TAC[REAL_LE_RMUL; REAL_LE_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(abc_scale_zeta sc * abc_scale_gamma sc / &4) *
    (&q * abc_seed_h seed i) =
    (abc_scale_zeta sc * abc_seed_h seed i / (&4 * &(abc_scale_n sc))) *
    (abc_scale_gamma sc * &(abc_scale_n sc) * &q) /\
    abc_scale_zeta sc * (&TT * abc_seed_h seed i) /
    (&4 * &(abc_scale_n sc)) =
    (abc_scale_zeta sc * abc_seed_h seed i / (&4 * &(abc_scale_n sc))) *
    &TT`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN UNDISCH_TAC `&0 < &(abc_scale_n sc)` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_MUL; REAL_LE_DIV]);;
