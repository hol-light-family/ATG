(* ========================================================================= *)
(* Asymptotic state counts and dimensions.  Modes have energies i + 1/2 and  *)
(* are occupied at most once; the number D(H) of states of energy at most H  *)
(* satisfies log D(H) / sqrt H tending to 2 sqrt A, where A is the free      *)
(* energy, the integral of log(1 + exp(-x)) over the positive reals.  At     *)
(* quadratic cutoffs this gives the logarithmic dimensions of the labels,    *)
(* the states and the two shifted channels of the crossing construction.     *)
(* Part of the shifted crossing proof.                                       *)
(*                                                                           *)
(*   tr_shared_spectral_books_fermion_energy s                               *)
(*                     the sum of i + 1/2 over the modes i of s              *)
(*   tr_shared_spectral_books_fermion_states_real h                          *)
(*                     the finite states of energy at most h (real)          *)
(*   tr_shared_spectral_books_fermion_count h                                *)
(*                     their number                                          *)
(*   tr_shared_spectral_books_fermion_log_partition a                        *)
(*                     the sum over the modes of log(1 + exp(-a (i + 1/2)))  *)
(*   tr_shared_spectral_books_fermion_profile x                              *)
(*                     log(1 + exp(-x))                                      *)
(*   tr_shared_spectral_books_fermion_free_energy                            *)
(*                     the integral of the profile over x > 0                *)
(*                                                                           *)
(* Main results: the limit of log D(H) / sqrt H,                             *)
(* TR_SHARED_SPECTRAL_BOOKS_TENDSTO_LOG_FERMION_COUNT_DIV_SQRT, and the      *)
(* logarithmic dimensions,                                                   *)
(* TR_SHARED_SPECTRAL_BOOKS_FERMION_EXISTS_SCALED_DIMENSIONS.                *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - tr_shared_spectral_books_fermion_states_real h is defined directly as  *)
(*    the set of the finite states of energy at most h;                      *)
(*    TR_SHARED_SPECTRAL_BOOKS_FERMION_STATES_EQ_FERMION_STATES relates it   *)
(*    to tr_shared_spectral_books_fermion_states of                          *)
(*    Tensor/tr_shared_spectral_books_fermion.ml (the states of weight at    *)
(*    most                                                                   *)
(*    b are those of energy at most b / 2).  The suffix _real keeps its      *)
(*    name apart from that constant.                                         *)
(*  - The logarithm to the base 2 of x is log x / log(&2); the limits are    *)
(*    ---> sequentially (sequences) and ---> at_posinfinity (real            *)
(*    variable); the sum over the modes is real_infsum (from 0), meant for   *)
(*    a > 0 where the series converges.  There is no series over all finite  *)
(*    states (real series are indexed by num): the bound                     *)
(*    TR_SHARED_SPECTRAL_BOOKS_FERMION_COUNT_LE_EXP is proved from the sums  *)
(*    over the subsets of a finite set of modes                              *)
(*    (TR_SHARED_SPECTRAL_BOOKS_FERMION_PARTITION_LE).                       *)
(*  - The numbers of the labels and of the states are                        *)
(*    CARD(tr_shared_spectral_books_fermion_label H) and                     *)
(*    CARD(tr_shared_spectral_books_fermion_states B).                       *)
(*  - Auxiliary lemmas: the window estimate and the tilt                     *)
(*    (TR_SHARED_SPECTRAL_BOOKS_FERMION_WINDOW, _TILT_ARITH), the            *)
(*    comparison of the sums over the modes with the integral                *)
(*    (_MIDPOINT_STEP, _PARTIAL_INTEGRAL_COMPARE), the overhead and          *)
(*    rounding lemmas (_OVERHEAD, _FLOOR_SEQ_NUM, _FLOOR_SEQ_INT).           *)
(*                                                                           *)
(* Arithmetic: real, with num and int for the cutoffs. The file sets         *)
(* prioritize_real() in its preamble and annotates the types of its numeric  *)
(* variables anyway.                                                         *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/tr_shared_spectral_books_fermion.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Finite fermionic energy states and the partition function.                *)
(* ------------------------------------------------------------------------- *)

let tr_shared_spectral_books_fermion_energy = new_definition
 `tr_shared_spectral_books_fermion_energy (s:num->bool) =
        sum s (\i. &i + &1 / &2)`;;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_ENERGY_NONNEG = prove
 (`!s:num->bool. &0 <= tr_shared_spectral_books_fermion_energy s`,
  GEN_TAC THEN REWRITE_TAC[tr_shared_spectral_books_fermion_energy] THEN
  MATCH_MP_TAC SUM_POS_LE THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[] THEN MP_TAC(SPEC `x:num` REAL_POS) THEN REAL_ARITH_TAC);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_WEIGHT_EQ_TWICE_ENERGY = prove
 (`!s:num->bool.
        FINITE s
        ==> &(tr_shared_spectral_books_fermion_weight s) =
            &2 * tr_shared_spectral_books_fermion_energy s`,
  ASM_SMT_TAC[tr_shared_spectral_books_fermion_weight; tr_shared_spectral_books_fermion_energy;
    REAL_OF_NUM_SUM; SUM_LMUL; SUM_EQ]);;

let tr_shared_spectral_books_fermion_states_real = new_definition
 `tr_shared_spectral_books_fermion_states_real (h:real) =
        {s:num->bool | FINITE s /\ tr_shared_spectral_books_fermion_energy s <= h}`;;

let TR_SHARED_SPECTRAL_BOOKS_MEM_FERMION_STATES = prove
 (`!(s:num->bool) (h:real).
        s IN tr_shared_spectral_books_fermion_states_real h <=>
        FINITE s /\ tr_shared_spectral_books_fermion_energy s <= h`,
  REWRITE_TAC[tr_shared_spectral_books_fermion_states_real; IN_ELIM_THM]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_STATES_EQ_FERMION_STATES = prove
 (`!b:int.
        tr_shared_spectral_books_fermion_states b =
        tr_shared_spectral_books_fermion_states_real (real_of_int b / &2)`,
  GEN_TAC THEN
  REWRITE_TAC[EXTENSION; TR_SHARED_SPECTRAL_BOOKS_FERMION_MEM_STATES;
              TR_SHARED_SPECTRAL_BOOKS_MEM_FERMION_STATES] THEN
  X_GEN_TAC `s:num->bool` THEN ASM_CASES_TAC `FINITE(s:num->bool)` THEN
  ASM_REWRITE_TAC[int_le; int_of_num_th] THEN
  ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_WEIGHT_EQ_TWICE_ENERGY] THEN
  REAL_ARITH_TAC);;

let tr_shared_spectral_books_fermion_count = new_definition
 `tr_shared_spectral_books_fermion_count (h:real) =
        CARD(tr_shared_spectral_books_fermion_states_real h)`;;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_ENERGY_EMPTY = prove
 (`tr_shared_spectral_books_fermion_energy {} = &0`,
  REWRITE_TAC[tr_shared_spectral_books_fermion_energy; SUM_CLAUSES]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_MODE_LE_ENERGY = prove
 (`!(s:num->bool) i.
        FINITE s /\ i IN s
        ==> &i + &1 / &2 <= tr_shared_spectral_books_fermion_energy s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\i:num. &i + &1 / &2`; `s:num->bool`; `i:num`] SUM_DELETE) THEN
  MP_TAC(ISPEC `s DELETE (i:num)` TR_SHARED_SPECTRAL_BOOKS_FERMION_ENERGY_NONNEG) THEN
  ASM_REWRITE_TAC[tr_shared_spectral_books_fermion_energy] THEN REAL_ARITH_TAC);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_STATES_REAL_SUBSET = prove
 (`!(h:real) N.
        h <= &N
        ==> tr_shared_spectral_books_fermion_states_real h SUBSET
            {s:num->bool | s SUBSET 0..N}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[SUBSET; TR_SHARED_SPECTRAL_BOOKS_MEM_FERMION_STATES; IN_ELIM_THM;
              IN_NUMSEG; LE_0] THEN
  X_GEN_TAC `s:num->bool` THEN STRIP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`s:num->bool`; `i:num`] TR_SHARED_SPECTRAL_BOOKS_FERMION_MODE_LE_ENERGY) THEN
  ASM_REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN ASM_REAL_ARITH_TAC);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_FINITE_STATES_REAL = prove
 (`!h:real. FINITE(tr_shared_spectral_books_fermion_states_real h)`,
  GEN_TAC THEN MP_TAC(SPEC `h:real` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{s:num->bool | s SUBSET 0..N}` THEN
  ASM_SIMP_TAC[FINITE_POWERSET; FINITE_NUMSEG;
               TR_SHARED_SPECTRAL_BOOKS_FERMION_STATES_REAL_SUBSET]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_COUNT_POS = prove
 (`!h:real. &0 <= h ==> 0 < tr_shared_spectral_books_fermion_count h`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_shared_spectral_books_fermion_count] THEN
  SIMP_TAC[ARITH_RULE `0 < n <=> ~(n = 0)`; CARD_EQ_0;
           TR_SHARED_SPECTRAL_BOOKS_FERMION_FINITE_STATES_REAL] THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN EXISTS_TAC `{}:num->bool` THEN
  ASM_REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_MEM_FERMION_STATES; FINITE_EMPTY;
                  TR_SHARED_SPECTRAL_BOOKS_FERMION_ENERGY_EMPTY]);;

let tr_shared_spectral_books_fermion_log_partition = new_definition
 `tr_shared_spectral_books_fermion_log_partition (a:real) =
        real_infsum (from 0) (\i. log(&1 + exp(--a * (&i + &1 / &2))))`;;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_SUM_SUBSETS_EXP = prove
 (`!(f:num->real) k.
        FINITE k
        ==> sum {s | s SUBSET k} (\s. exp(sum s f)) =
            exp(sum k (\i. log(&1 + exp(f i))))`,
  GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[POWERSET_CLAUSES; SUM_SING; SUM_CLAUSES]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:num`; `k:num->bool`] THEN STRIP_TAC THEN
  REWRITE_TAC[POWERSET_CLAUSES] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_UNION o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_POWERSET; FINITE_IMAGE] THEN
    REWRITE_TAC[SET_RULE `DISJOINT (s:(num->bool)->bool) t <=> !x. x IN t ==> ~(x IN s)`] THEN
    ASM_REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM; INSERT_SUBSET];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_IMAGE o rand o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`u:num->bool`; `v:num->bool`] THEN STRIP_TAC THEN
    MATCH_MP_TAC(SET_RULE
     `!x:num. ~(x IN u) /\ ~(x IN v) /\ x INSERT u = x INSERT v ==> u = v`) THEN
    EXISTS_TAC `x:num` THEN ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `sum {s | s SUBSET (k:num->bool)} ((\s. exp(sum s (f:num->real))) o (\s. (x:num) INSERT s)) =
    exp(f x) * sum {s | s SUBSET k} (\s. exp(sum s f))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[SUM_LMUL; SUM_EQ; o_THM; FINITE_SUBSET; SUM_CLAUSES;
     REAL_EXP_ADD];
    ALL_TAC] THEN
  ASM_SMT_TAC[SUM_CLAUSES; REAL_EXP_ADD; EXP_LOG; REAL_EXP_POS_LT]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_PARTITION_FINITE = prove
 (`!(c:real) (k:num->bool).
        FINITE k
        ==> sum {s | s SUBSET k}
              (\s. exp(--c * tr_shared_spectral_books_fermion_energy s)) =
            exp(sum k (\i. log(&1 + exp(--c * (&i + &1 / &2)))))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM TR_SHARED_SPECTRAL_BOOKS_FERMION_SUM_SUBSETS_EXP] THEN
  ASM_SMT_TAC[SUM_EQ; tr_shared_spectral_books_fermion_energy; SUM_LMUL]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_MODE_TERM_BOUNDS = prove
 (`!(c:real) (i:num).
        &0 < log(&1 + exp(--c * (&i + &1 / &2))) /\
        log(&1 + exp(--c * (&i + &1 / &2))) <= exp(--c * (&i + &1 / &2))`,
  REPEAT GEN_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC LOG_POS_LT THEN REWRITE_TAC[REAL_LT_ADDR; REAL_EXP_POS_LT];
    MATCH_MP_TAC LOG_LE THEN REWRITE_TAC[REAL_EXP_POS_LE]]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_MODE_EXP = prove
 (`!(c:real) (i:num).
        exp(--c * (&i + &1 / &2)) = exp(--c / &2) * exp(--c) pow i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM REAL_EXP_N; GSYM REAL_EXP_ADD] THEN
  AP_TERM_TAC THEN REAL_ARITH_TAC);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_SUMMABLE_MODE = prove
 (`!c:real.
        &0 < c
        ==> real_summable (from 0) (\i. log(&1 + exp(--c * (&i + &1 / &2))))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_SUMMABLE_COMPARISON THEN
  EXISTS_TAC `\i:num. exp(--c / &2) * exp(--c) pow i` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_SUMMABLE_LMUL; REAL_SUMMABLE_GP; REAL_ABS_EXP; REAL_EXP_MONO_LT; REAL_EXP_0];
    EXISTS_TAC `0` THEN ASM_SMT_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_MODE_EXP;
      TR_SHARED_SPECTRAL_BOOKS_FERMION_MODE_TERM_BOUNDS]]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_LOG_PARTITION_SUMS = prove
 (`!c:real.
        &0 < c
        ==> ((\n. sum(0..n) (\i. log(&1 + exp(--c * (&i + &1 / &2))))) --->
             tr_shared_spectral_books_fermion_log_partition c) sequentially`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TR_SHARED_SPECTRAL_BOOKS_FERMION_SUMMABLE_MODE) THEN
  REWRITE_TAC[GSYM REAL_SUMS_INFSUM; real_sums; FROM_INTER_NUMSEG;
              tr_shared_spectral_books_fermion_log_partition]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_PARTIAL_LE_LOG_PARTITION = prove
 (`!(c:real) n.
        &0 < c
        ==> sum(0..n) (\i. log(&1 + exp(--c * (&i + &1 / &2)))) <=
            tr_shared_spectral_books_fermion_log_partition c`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_shared_spectral_books_fermion_log_partition] THEN
  MP_TAC(ISPECL [`\i:num. log(&1 + exp(--c * (&i + &1 / &2)))`; `from 0`; `n:num`]
    REAL_PARTIAL_SUMS_LE_INFSUM) THEN
  ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_SUMMABLE_MODE; FROM_INTER_NUMSEG;
               TR_SHARED_SPECTRAL_BOOKS_FERMION_MODE_TERM_BOUNDS; REAL_LT_IMP_LE]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_LOG_PARTITION_POS = prove
 (`!c:real. &0 < c ==> &0 <= tr_shared_spectral_books_fermion_log_partition c`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum(0..0) (\i. log(&1 + exp(--c * (&i + &1 / &2))))` THEN
  ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_PARTIAL_LE_LOG_PARTITION] THEN
  MATCH_MP_TAC SUM_POS_LE THEN
  SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_MODE_TERM_BOUNDS; REAL_LT_IMP_LE]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_PARTITION_LE = prove
 (`!(c:real) (k:num->bool).
        &0 < c /\ FINITE k
        ==> sum {s | s SUBSET k}
              (\s. exp(--c * tr_shared_spectral_books_fermion_energy s)) <=
            exp(tr_shared_spectral_books_fermion_log_partition c)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_PARTITION_FINITE; REAL_EXP_MONO_LE] THEN
  FIRST_ASSUM(X_CHOOSE_TAC `m:num` o GEN_REWRITE_RULE I [num_FINITE]) THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum(0..m) (\i. log(&1 + exp(--c * (&i + &1 / &2))))` THEN
  ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_PARTIAL_LE_LOG_PARTITION] THEN
  MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; SUBSET; IN_NUMSEG; LE_0;
               TR_SHARED_SPECTRAL_BOOKS_FERMION_MODE_TERM_BOUNDS; REAL_LT_IMP_LE]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_COUNT_LE_EXP = prove
 (`!(a:real) (h:real).
        &0 < a
        ==> &(tr_shared_spectral_books_fermion_count h) <=
            exp(a * h + tr_shared_spectral_books_fermion_log_partition a)`,
  REPEAT STRIP_TAC THEN MP_TAC(SPEC `h:real` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  SUBGOAL_THEN
   `&(tr_shared_spectral_books_fermion_count h) * exp(--a * h) <=
    exp(tr_shared_spectral_books_fermion_log_partition a)`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `sum {s | s SUBSET 0..N}
                  (\s. exp(--a * tr_shared_spectral_books_fermion_energy s))` THEN
    ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_PARTITION_LE; FINITE_NUMSEG] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `sum (tr_shared_spectral_books_fermion_states_real h)
                  (\s. exp(--a * tr_shared_spectral_books_fermion_energy s))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[tr_shared_spectral_books_fermion_count; SUM_CONST;
       TR_SHARED_SPECTRAL_BOOKS_FERMION_FINITE_STATES_REAL; SUM_LE;
       TR_SHARED_SPECTRAL_BOOKS_MEM_FERMION_STATES; REAL_EXP_MONO_LE; REAL_MUL_LNEG; REAL_LE_NEG2;
       REAL_LE_LMUL];
      ASM_SMT_TAC[SUM_SUBSET_SIMPLE; FINITE_POWERSET; FINITE_NUMSEG; REAL_EXP_POS_LE;
        TR_SHARED_SPECTRAL_BOOKS_FERMION_STATES_REAL_SUBSET]];
    ASM_SMT_TAC[REAL_LE_RDIV_EQ; REAL_EXP_POS_LT; REAL_EXP_SUB]]);;

(* ------------------------------------------------------------------------- *)
(* The free energy.                                                          *)
(* ------------------------------------------------------------------------- *)

let tr_shared_spectral_books_fermion_profile = new_definition
 `tr_shared_spectral_books_fermion_profile (x:real) = log(&1 + exp(--x))`;;

let tr_shared_spectral_books_fermion_free_energy = new_definition
 `tr_shared_spectral_books_fermion_free_energy =
        real_integral {x:real | &0 < x} tr_shared_spectral_books_fermion_profile`;;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_PROFILE_POS = prove
 (`!x:real. &0 < tr_shared_spectral_books_fermion_profile x`,
  GEN_TAC THEN REWRITE_TAC[tr_shared_spectral_books_fermion_profile] THEN
  MATCH_MP_TAC LOG_POS_LT THEN REWRITE_TAC[REAL_LT_ADDR; REAL_EXP_POS_LT]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_PROFILE_ANTI = prove
 (`!x y:real.
        x <= y
        ==> tr_shared_spectral_books_fermion_profile y <=
            tr_shared_spectral_books_fermion_profile x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_shared_spectral_books_fermion_profile] THEN
  MATCH_MP_TAC LOG_MONO_LE_IMP THEN
  REWRITE_TAC[REAL_LE_LADD; REAL_EXP_MONO_LE; REAL_LE_NEG2] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_ADD THEN
  REWRITE_TAC[REAL_LT_01; REAL_EXP_POS_LT]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_PROFILE_0 = prove
 (`tr_shared_spectral_books_fermion_profile (&0) = log(&2)`,
  REWRITE_TAC[tr_shared_spectral_books_fermion_profile; REAL_NEG_0; REAL_EXP_0] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_PROFILE_CONTINUOUS = prove
 (`!s. tr_shared_spectral_books_fermion_profile real_continuous_on s`,
  GEN_TAC THEN
  SUBGOAL_THEN `tr_shared_spectral_books_fermion_profile =
                log o (\x. &1 + exp(--x))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; tr_shared_spectral_books_fermion_profile];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_CONTINUOUS_ON_ADD THEN REWRITE_TAC[REAL_CONTINUOUS_ON_CONST] THEN
    SUBGOAL_THEN `(\x. exp(--x)) = exp o (\x. --x)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    ASM_SMT_TAC[REAL_CONTINUOUS_ON_COMPOSE; REAL_CONTINUOUS_ON_EXP; REAL_CONTINUOUS_ON_NEG;
      REAL_CONTINUOUS_ON_ID];
    MATCH_MP_TAC REAL_CONTINUOUS_ON_LOG THEN ASM_SMT_TAC[FORALL_IN_IMAGE; REAL_EXP_POS_LT]]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_PROFILE_INTEGRABLE = prove
 (`!u v. tr_shared_spectral_books_fermion_profile real_integrable_on
         real_interval[u,v]`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_PROFILE_CONTINUOUS]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_PROFILE_INTEGRAL_BOUNDS = prove
 (`!u v. u <= v
         ==> (v - u) * tr_shared_spectral_books_fermion_profile v <=
             real_integral (real_interval[u,v]) tr_shared_spectral_books_fermion_profile /\
             real_integral (real_interval[u,v]) tr_shared_spectral_books_fermion_profile <=
             (v - u) * tr_shared_spectral_books_fermion_profile u`,
  REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL [`\x:real. tr_shared_spectral_books_fermion_profile v`;
                   `tr_shared_spectral_books_fermion_profile`;
                   `real_interval[u:real,v]`] REAL_INTEGRAL_LE);
    MP_TAC(ISPECL [`tr_shared_spectral_books_fermion_profile`;
                   `\x:real. tr_shared_spectral_books_fermion_profile u`;
                   `real_interval[u:real,v]`] REAL_INTEGRAL_LE)] THEN
  ASM_SIMP_TAC[REAL_INTEGRAL_CONST; TR_SHARED_SPECTRAL_BOOKS_FERMION_PROFILE_INTEGRABLE;
               REAL_INTEGRABLE_CONST; IN_REAL_INTERVAL;
               TR_SHARED_SPECTRAL_BOOKS_FERMION_PROFILE_ANTI] THEN
  REAL_ARITH_TAC);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_MODE_TERM_PROFILE = prove
 (`!(c:real) (i:num).
        log(&1 + exp(--c * (&i + &1 / &2))) =
        tr_shared_spectral_books_fermion_profile (c * (&i + &1 / &2))`,
  REWRITE_TAC[tr_shared_spectral_books_fermion_profile; REAL_MUL_LNEG]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_MIDPOINT_STEP = prove
 (`!(a:real) (i:num).
        &0 < a
        ==> abs(a * tr_shared_spectral_books_fermion_profile (a * (&i + &1 / &2)) -
                real_integral (real_interval[a * &i,a * (&i + &1)])
                  tr_shared_spectral_books_fermion_profile) <=
            a * (tr_shared_spectral_books_fermion_profile (a * &i) -
                 tr_shared_spectral_books_fermion_profile (a * (&i + &1)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a * &i`; `a * (&i + &1)`]
    TR_SHARED_SPECTRAL_BOOKS_FERMION_PROFILE_INTEGRAL_BOUNDS) THEN
  ANTS_TAC THENL [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `a * tr_shared_spectral_books_fermion_profile (a * (&i + &1)) <=
    a * tr_shared_spectral_books_fermion_profile (a * (&i + &1 / &2)) /\
    a * tr_shared_spectral_books_fermion_profile (a * (&i + &1 / &2)) <=
    a * tr_shared_spectral_books_fermion_profile (a * &i)`
  MP_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LMUL; TR_SHARED_SPECTRAL_BOOKS_FERMION_PROFILE_ANTI];
    ALL_TAC] THEN
  REAL_ARITH_TAC);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_PARTIAL_INTEGRAL_COMPARE = prove
 (`!(a:real) n.
        &0 < a
        ==> abs(a * sum(0..n) (\i. log(&1 + exp(--a * (&i + &1 / &2)))) -
                real_integral (real_interval[&0,a * (&n + &1)])
                  tr_shared_spectral_books_fermion_profile) <=
            a * (log(&2) - tr_shared_spectral_books_fermion_profile (a * (&n + &1)))`,
  GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_MODE_TERM_PROFILE] THEN
  INDUCT_TAC THENL
   [ASM_SMT_TAC[SUM_SING_NUMSEG; TR_SHARED_SPECTRAL_BOOKS_FERMION_MIDPOINT_STEP;
     TR_SHARED_SPECTRAL_BOOKS_FERMION_PROFILE_0];
    ALL_TAC] THEN
  MP_TAC(SPECL [`a:real`; `SUC n`] TR_SHARED_SPECTRAL_BOOKS_FERMION_MIDPOINT_STEP) THEN
  MP_TAC(ISPECL [`tr_shared_spectral_books_fermion_profile`; `&0`;
                 `a * (&(SUC n) + &1)`; `a * (&n + &1)`] REAL_INTEGRAL_COMBINE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_PROFILE_INTEGRABLE;
                GSYM REAL_OF_NUM_SUC] THEN
    ASM_SMT_TAC[REAL_LE_MUL];
    ALL_TAC] THEN
  ASM_SMT_TAC[SUM_CLAUSES_NUMSEG]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_PROFILE_MCT = prove
 (`tr_shared_spectral_books_fermion_profile real_integrable_on {x:real | &0 <= x} /\
   ((\k. real_integral (real_interval[&0,&k]) tr_shared_spectral_books_fermion_profile)
    ---> real_integral {x:real | &0 <= x} tr_shared_spectral_books_fermion_profile)
   sequentially`,
  MP_TAC(ISPECL
   [`\k:num x:real. if x IN real_interval[&0,&k]
                    then tr_shared_spectral_books_fermion_profile x else &0`;
    `\x:real. if x IN {x:real | &0 <= x}
              then tr_shared_spectral_books_fermion_profile x else &0`;
    `(:real)`] REAL_MONOTONE_CONVERGENCE_INCREASING) THEN
  REWRITE_TAC[REAL_INTEGRABLE_RESTRICT_UNIV; REAL_INTEGRAL_RESTRICT_UNIV; IN_UNIV;
              TR_SHARED_SPECTRAL_BOOKS_FERMION_PROFILE_INTEGRABLE] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[IN_REAL_INTERVAL; TR_SHARED_SPECTRAL_BOOKS_FERMION_PROFILE_POS];
    X_GEN_TAC `x:real` THEN REWRITE_TAC[IN_ELIM_THM; IN_REAL_INTERVAL] THEN
    ASM_CASES_TAC `&0 <= x` THEN ASM_REWRITE_TAC[REALLIM_CONST] THEN
    MATCH_MP_TAC REALLIM_EVENTUALLY THEN REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN
    MP_TAC(SPEC `x:real` REAL_ARCH_SIMPLE) THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `N:num` THEN DISCH_TAC THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `x <= &k` (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&N` THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LE];
    REWRITE_TAC[REAL_BOUNDED_POS; IN_ELIM_THM] THEN
    EXISTS_TAC `tr_shared_spectral_books_fermion_log_partition (&1) + log(&2) + &1` THEN
    MP_TAC(SPEC `&1` TR_SHARED_SPECTRAL_BOOKS_FERMION_LOG_PARTITION_POS) THEN
    MP_TAC(SPEC `&2` LOG_POS) THEN REWRITE_TAC[REAL_LT_01] THEN
    CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_LE_CONV) THEN REWRITE_TAC[] THEN
    REPEAT DISCH_TAC THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `y:real` THEN DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST1_TAC) THEN
    MP_TAC(ISPECL [`tr_shared_spectral_books_fermion_profile`;
                   `real_interval[&0,&k]`] REAL_INTEGRAL_POS) THEN
    SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_PROFILE_INTEGRABLE;
             TR_SHARED_SPECTRAL_BOOKS_FERMION_PROFILE_POS; REAL_LT_IMP_LE] THEN
    DISCH_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ x <= b ==> abs x <= b`) THEN
    ASM_REWRITE_TAC[] THEN
    STRUCT_CASES_TAC(SPEC `k:num` num_CASES) THENL
     [REWRITE_TAC[REAL_INTEGRAL_REFL] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SMT_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_PARTIAL_INTEGRAL_COMPARE;
      TR_SHARED_SPECTRAL_BOOKS_FERMION_PARTIAL_LE_LOG_PARTITION;
      TR_SHARED_SPECTRAL_BOOKS_FERMION_PROFILE_POS]]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_FREE_ENERGY_ALT = prove
 (`tr_shared_spectral_books_fermion_free_energy =
   real_integral {x:real | &0 <= x} tr_shared_spectral_books_fermion_profile`,
  REWRITE_TAC[tr_shared_spectral_books_fermion_free_energy] THEN
  MATCH_MP_TAC REAL_INTEGRAL_SPIKE_SET THEN
  MATCH_MP_TAC REAL_NEGLIGIBLE_SUBSET THEN EXISTS_TAC `{&0:real}` THEN
  REWRITE_TAC[REAL_NEGLIGIBLE_SING; SUBSET; IN_DIFF; IN_UNION; IN_ELIM_THM; IN_SING] THEN
  REAL_ARITH_TAC);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_FREE_ENERGY_POS = prove
 (`(tr_shared_spectral_books_fermion_profile has_real_integral
    tr_shared_spectral_books_fermion_free_energy) {x:real | &0 < x} /\
   &0 < tr_shared_spectral_books_fermion_free_energy`,
  MP_TAC TR_SHARED_SPECTRAL_BOOKS_FERMION_PROFILE_MCT THEN STRIP_TAC THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_FREE_ENERGY_ALT] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HAS_REAL_INTEGRAL_SPIKE_SET THEN
    EXISTS_TAC `{x:real | &0 <= x}` THEN ASM_SIMP_TAC[REAL_INTEGRABLE_INTEGRAL] THEN
    MATCH_MP_TAC REAL_NEGLIGIBLE_SUBSET THEN EXISTS_TAC `{&0:real}` THEN
    REWRITE_TAC[REAL_NEGLIGIBLE_SING; SUBSET; IN_DIFF; IN_UNION; IN_ELIM_THM; IN_SING] THEN
    REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LTE_TRANS THEN
    EXISTS_TAC `real_integral (real_interval[&0,&1]) tr_shared_spectral_books_fermion_profile` THEN
    ASM_SMT_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_PROFILE_INTEGRAL_BOUNDS;
      TR_SHARED_SPECTRAL_BOOKS_FERMION_PROFILE_POS; REAL_INTEGRAL_SUBSET_LE;
      TR_SHARED_SPECTRAL_BOOKS_FERMION_PROFILE_INTEGRABLE; IN_REAL_INTERVAL]]);;

(* ------------------------------------------------------------------------- *)
(* The asymptotic count of fermionic states.                                 *)
(* ------------------------------------------------------------------------- *)

let TR_SHARED_SPECTRAL_BOOKS_FERMION_INTEGRAL_LE_FREE = prove
 (`!t:real.
        real_integral (real_interval[&0,t]) tr_shared_spectral_books_fermion_profile <=
        tr_shared_spectral_books_fermion_free_energy`,
  GEN_TAC THEN MP_TAC TR_SHARED_SPECTRAL_BOOKS_FERMION_PROFILE_MCT THEN STRIP_TAC THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_FREE_ENERGY_ALT] THEN
  MATCH_MP_TAC REAL_INTEGRAL_SUBSET_LE THEN
  ASM_REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_PROFILE_INTEGRABLE] THEN
  SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_PROFILE_POS; REAL_LT_IMP_LE] THEN
  REWRITE_TAC[SUBSET; IN_REAL_INTERVAL; IN_ELIM_THM] THEN REAL_ARITH_TAC);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_LOG_PARTITION_BOUNDS = prove
 (`!a:real.
        &0 < a
        ==> a * tr_shared_spectral_books_fermion_log_partition a <=
            tr_shared_spectral_books_fermion_free_energy + a * log(&2) /\
            tr_shared_spectral_books_fermion_free_energy <=
            a * tr_shared_spectral_books_fermion_log_partition a + a * log(&2)`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UBOUND) THEN
    EXISTS_TAC `\n. a * sum(0..n) (\i. log(&1 + exp(--a * (&i + &1 / &2))))` THEN
    REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REALLIM_LMUL THEN
      ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_LOG_PARTITION_SUMS];
      ALL_TAC] THEN
    MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `n:num` THEN BETA_TAC THEN
    MP_TAC(SPEC_ALL TR_SHARED_SPECTRAL_BOOKS_FERMION_PARTIAL_INTEGRAL_COMPARE) THEN
    MP_TAC(SPEC `a * (&n + &1)` TR_SHARED_SPECTRAL_BOOKS_FERMION_INTEGRAL_LE_FREE) THEN
    MP_TAC(SPECL [`a:real`; `tr_shared_spectral_books_fermion_profile (a * (&n + &1))`]
      REAL_LE_MUL) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; TR_SHARED_SPECTRAL_BOOKS_FERMION_PROFILE_POS] THEN
    REAL_ARITH_TAC;
    MP_TAC TR_SHARED_SPECTRAL_BOOKS_FERMION_PROFILE_MCT THEN
    REWRITE_TAC[GSYM TR_SHARED_SPECTRAL_BOOKS_FERMION_FREE_ENERGY_ALT] THEN STRIP_TAC THEN
    MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UBOUND) THEN
    EXISTS_TAC `\k. real_integral (real_interval[&0,&k])
                      tr_shared_spectral_books_fermion_profile` THEN
    ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN
    MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `k:num` THEN BETA_TAC THEN
    MP_TAC(SPEC `&k / a` REAL_ARCH_SIMPLE) THEN DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `real_integral (real_interval[&0,a * (&n + &1)])
                  tr_shared_spectral_books_fermion_profile` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_INTEGRAL_SUBSET_LE; TR_SHARED_SPECTRAL_BOOKS_FERMION_PROFILE_INTEGRABLE;
       TR_SHARED_SPECTRAL_BOOKS_FERMION_PROFILE_POS; IN_REAL_INTERVAL;
       REAL_LE_LDIV_EQ];
      ALL_TAC] THEN
    MP_TAC(SPEC_ALL TR_SHARED_SPECTRAL_BOOKS_FERMION_PARTIAL_INTEGRAL_COMPARE) THEN
    MP_TAC(SPECL [`a:real`; `sum(0..n) (\i. log(&1 + exp(--a * (&i + &1 / &2))))`;
                  `tr_shared_spectral_books_fermion_log_partition a`] REAL_LE_LMUL) THEN
    MP_TAC(SPECL [`a:real`; `tr_shared_spectral_books_fermion_profile (a * (&n + &1))`]
      REAL_LE_MUL) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; TR_SHARED_SPECTRAL_BOOKS_FERMION_PROFILE_POS;
                 TR_SHARED_SPECTRAL_BOOKS_FERMION_PARTIAL_LE_LOG_PARTITION] THEN
    REAL_ARITH_TAC]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_LOG_PARTITION_DIV_BOUNDS = prove
 (`!a:real.
        &0 < a
        ==> tr_shared_spectral_books_fermion_log_partition a <=
            tr_shared_spectral_books_fermion_free_energy / a + log(&2) /\
            tr_shared_spectral_books_fermion_free_energy / a - log(&2) <=
            tr_shared_spectral_books_fermion_log_partition a`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TR_SHARED_SPECTRAL_BOOKS_FERMION_LOG_PARTITION_BOUNDS) THEN
  REWRITE_TAC[REAL_ARITH `p <= x / a + l <=> p - l <= x / a`;
              REAL_ARITH `x / a - l <= p <=> x / a <= p + l`] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_LE_RDIV_EQ] THEN REAL_ARITH_TAC);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_WINDOW = prove
 (`!(a:real) w b L H.
        &0 < a /\ a < w /\ w < b
        ==> exp(tr_shared_spectral_books_fermion_log_partition w) <=
            exp((b - w) * L + tr_shared_spectral_books_fermion_log_partition b) +
            &(tr_shared_spectral_books_fermion_count H) * exp(--w * L) +
            exp((a - w) * H + tr_shared_spectral_books_fermion_log_partition a)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `R = exp((b - w) * L + tr_shared_spectral_books_fermion_log_partition b) +
        &(tr_shared_spectral_books_fermion_count H) * exp(--w * L) +
        exp((a - w) * H + tr_shared_spectral_books_fermion_log_partition a)` THEN
  SUBGOAL_THEN `&0 < R` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_EXP_POS_LT; REAL_LE_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `tr_shared_spectral_books_fermion_log_partition w <= log R` MP_TAC THENL
   [ALL_TAC;
    DISCH_TAC THEN SUBGOAL_THEN `R = exp(log R)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[EXP_LOG]; ASM_REWRITE_TAC[REAL_EXP_MONO_LE]]] THEN
  MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UBOUND) THEN
  EXISTS_TAC `\n. sum(0..n) (\i. log(&1 + exp(--w * (&i + &1 / &2))))` THEN
  REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL
   [MATCH_MP_TAC TR_SHARED_SPECTRAL_BOOKS_FERMION_LOG_PARTITION_SUMS THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `n:num` THEN BETA_TAC THEN
  ONCE_REWRITE_TAC[GSYM REAL_EXP_MONO_LE] THEN ASM_SIMP_TAC[EXP_LOG] THEN
  SIMP_TAC[GSYM TR_SHARED_SPECTRAL_BOOKS_FERMION_PARTITION_FINITE; FINITE_NUMSEG] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `sum {s | s SUBSET 0..n}
     (\s. exp((b - w) * L) * exp(--b * tr_shared_spectral_books_fermion_energy s) +
          (if tr_shared_spectral_books_fermion_energy s <= H
           then exp(--w * L) else &0) +
          exp((a - w) * H) * exp(--a * tr_shared_spectral_books_fermion_energy s))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN SIMP_TAC[FINITE_POWERSET; FINITE_NUMSEG] THEN
    X_GEN_TAC `s:num->bool` THEN DISCH_TAC THEN
    ABBREV_TAC `e = tr_shared_spectral_books_fermion_energy s` THEN
    REWRITE_TAC[GSYM REAL_EXP_ADD] THEN
    SUBGOAL_THEN
     `(e <= L ==> exp(--w * e) <= exp((b - w) * L + --b * e)) /\
      (L <= e ==> exp(--w * e) <= exp(--w * L)) /\
      (H <= e ==> exp(--w * e) <= exp((a - w) * H + --a * e))`
    MP_TAC THENL
     [REWRITE_TAC[REAL_EXP_MONO_LE] THEN
      MAP_EVERY (fun (x,y) -> MP_TAC(SPECL [x; y] REAL_LE_MUL))
       [`b - w:real`,`L - e:real`; `w:real`,`e - L:real`; `w - a:real`,`e - H:real`] THEN
      ASM_REAL_ARITH_TAC;
      MAP_EVERY (fun t -> MP_TAC(SPEC t REAL_EXP_POS_LE))
       [`(b - w) * L + --b * e`; `(a - w) * H + --a * e`; `--w * L`] THEN
      COND_CASES_TAC THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SIMP_TAC[SUM_ADD; FINITE_POWERSET; FINITE_NUMSEG; SUM_LMUL] THEN
  EXPAND_TAC "R" THEN
  MATCH_MP_TAC(REAL_ARITH
   `x1 <= y1 /\ x2 <= y2 /\ x3 <= y3 ==> x1 + x2 + x3 <= y1 + y2 + y3`) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[REAL_EXP_ADD] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    REWRITE_TAC[REAL_EXP_POS_LE] THEN
    MATCH_MP_TAC TR_SHARED_SPECTRAL_BOOKS_FERMION_PARTITION_LE THEN
    REWRITE_TAC[FINITE_NUMSEG] THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[GSYM SUM_RESTRICT_SET] THEN
    SIMP_TAC[SUM_CONST; FINITE_RESTRICT; FINITE_POWERSET; FINITE_NUMSEG] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    REWRITE_TAC[REAL_EXP_POS_LE; REAL_OF_NUM_LE;
                tr_shared_spectral_books_fermion_count] THEN
    MATCH_MP_TAC CARD_SUBSET THEN
    REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_FINITE_STATES_REAL] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; TR_SHARED_SPECTRAL_BOOKS_MEM_FERMION_STATES] THEN
    X_GEN_TAC `t:num->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `0..n` THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG; SUBSET];
    ASM_SMT_TAC[REAL_EXP_ADD; REAL_LE_LMUL; REAL_EXP_POS_LE;
      TR_SHARED_SPECTRAL_BOOKS_FERMION_PARTITION_LE; FINITE_NUMSEG]]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_TILT_ARITH = prove
 (`!y q c:real.
        &0 < q /\ q < &1 /\ &0 <= y /\ c <= y * q * (&1 - q) pow 2
        ==> c + &2 * y <= y * q + y / q`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `y * q + y / q - &2 * y = (y * (&1 - q) pow 2) / q` ASSUME_TAC THENL
   [UNDISCH_TAC `&0 < q` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `y * q * (&1 - q) pow 2 <= (y * (&1 - q) pow 2) / q` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
    SUBGOAL_THEN `(y * q * (&1 - q) pow 2) * q = (y * (&1 - q) pow 2) * (q * q)`
    SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2];
      MP_TAC(SPECL [`q:real`; `&1 - q`] REAL_LE_MUL) THEN ASM_REAL_ARITH_TAC];
    ASM_REAL_ARITH_TAC]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_LT_DIV_FRAC = prove
 (`!x q:real. &0 < x /\ &0 < q /\ q < &1 ==> x < x / q`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
  ASM_SIMP_TAC[REAL_LT_LMUL_EQ]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_COUNT_LOWER = prove
 (`!q X:real.
        &0 < q /\ q < &1 /\ &0 < X /\
        &4 * log(&2) <=
        sqrt tr_shared_spectral_books_fermion_free_energy * q * (&1 - q) pow 2 * X
        ==> sqrt tr_shared_spectral_books_fermion_free_energy * (q + q pow 3) * X -
            &3 * log(&2) <=
            log(&(tr_shared_spectral_books_fermion_count (X pow 2)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC TR_SHARED_SPECTRAL_BOOKS_FERMION_FREE_ENERGY_POS THEN STRIP_TAC THEN
  ABBREV_TAC `s0 = sqrt tr_shared_spectral_books_fermion_free_energy` THEN
  SUBGOAL_THEN `&0 < s0 /\ tr_shared_spectral_books_fermion_free_energy = s0 pow 2`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s0" THEN ASM_SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  ABBREV_TAC `a' = s0 / X` THEN ABBREV_TAC `w = a' / q` THEN ABBREV_TAC `b' = w / q` THEN
  SUBGOAL_THEN `&0 < a' /\ a' < w /\ w < b'` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_DIV; TR_SHARED_SPECTRAL_BOOKS_FERMION_LT_DIV_FRAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `s0 pow 2 / b' = s0 * q pow 2 * X /\
    s0 pow 2 / a' = s0 * X /\
    s0 pow 2 / w = s0 * q * X /\
    (b' - w) * (q pow 4 * X pow 2) = s0 * q pow 2 * X - s0 * q pow 3 * X /\
    (a' - w) * X pow 2 = s0 * X - s0 * X / q /\
    w * (q pow 4 * X pow 2) = s0 * q pow 3 * X`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["b'"; "w"; "a'"] THEN
    MAP_EVERY UNDISCH_TAC [`&0 < s0`; `&0 < X`; `&0 < q`] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MP_TAC(SPECL [`a':real`; `w:real`; `b':real`; `q pow 4 * X pow 2`; `X pow 2`]
    TR_SHARED_SPECTRAL_BOOKS_FERMION_WINDOW) THEN
  ASM_REWRITE_TAC[REAL_MUL_LNEG] THEN
  MP_TAC(SPEC `b':real` TR_SHARED_SPECTRAL_BOOKS_FERMION_LOG_PARTITION_DIV_BOUNDS) THEN
  MP_TAC(SPEC `a':real` TR_SHARED_SPECTRAL_BOOKS_FERMION_LOG_PARTITION_DIV_BOUNDS) THEN
  MP_TAC(SPEC `w:real` TR_SHARED_SPECTRAL_BOOKS_FERMION_LOG_PARTITION_DIV_BOUNDS) THEN
  SUBGOAL_THEN `&0 < w /\ &0 < b'` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `Pw = tr_shared_spectral_books_fermion_log_partition w` THEN
  ABBREV_TAC `Pa = tr_shared_spectral_books_fermion_log_partition a'` THEN
  ABBREV_TAC `Pb = tr_shared_spectral_books_fermion_log_partition b'` THEN
  ABBREV_TAC `D = &(tr_shared_spectral_books_fermion_count (X pow 2))` THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`s0 * X:real`; `q:real`; `&4 * log(&2)`]
    TR_SHARED_SPECTRAL_BOOKS_FERMION_TILT_ARITH) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL];
    DISCH_TAC] THEN
  SUBGOAL_THEN `exp(Pw) = &4 * exp(Pw - &2 * log(&2))` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_EXP_SUB; REAL_EXP_N] THEN
    ASM_SMT_TAC[EXP_LOG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `exp((s0 * q pow 2 * X - s0 * q pow 3 * X) + Pb) <= exp(Pw - &2 * log(&2)) /\
    exp((s0 * X - s0 * X / q) + Pa) <= exp(Pw - &2 * log(&2))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_EXP_MONO_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `exp(Pw - &2 * log(&2)) <= D * exp(--(s0 * q pow 3 * X))` MP_TAC THENL
   [MP_TAC(SPEC `Pw - &2 * log(&2)` REAL_EXP_POS_LE) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_EXP_NEG; GSYM real_div] THEN
  SIMP_TAC[REAL_LE_RDIV_EQ; REAL_EXP_POS_LT; GSYM REAL_EXP_ADD] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`exp(Pw - &2 * log(&2) + s0 * q pow 3 * X)`; `D:real`]
    LOG_MONO_LE_IMP) THEN
  ASM_REWRITE_TAC[LOG_EXP; REAL_EXP_POS_LT] THEN ASM_REAL_ARITH_TAC);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_COUNT_UPPER = prove
 (`!X:real.
        &0 < X
        ==> log(&(tr_shared_spectral_books_fermion_count (X pow 2))) <=
            &2 * sqrt tr_shared_spectral_books_fermion_free_energy * X + log(&2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC TR_SHARED_SPECTRAL_BOOKS_FERMION_FREE_ENERGY_POS THEN STRIP_TAC THEN
  ABBREV_TAC `s0 = sqrt tr_shared_spectral_books_fermion_free_energy` THEN
  SUBGOAL_THEN `&0 < s0 /\ tr_shared_spectral_books_fermion_free_energy = s0 pow 2`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s0" THEN ASM_SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < s0 / X` ASSUME_TAC THENL [ASM_SIMP_TAC[REAL_LT_DIV]; ALL_TAC] THEN
  MP_TAC(SPECL [`s0 / X`; `X pow 2`] TR_SHARED_SPECTRAL_BOOKS_FERMION_COUNT_LE_EXP) THEN
  MP_TAC(SPEC `s0 / X` TR_SHARED_SPECTRAL_BOOKS_FERMION_LOG_PARTITION_DIV_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `s0 pow 2 / (s0 / X) = s0 * X /\ s0 / X * X pow 2 = s0 * X`
  (fun th -> REWRITE_TAC[th]) THENL
   [MAP_EVERY UNDISCH_TAC [`&0 < s0`; `&0 < X`] THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `X pow 2` TR_SHARED_SPECTRAL_BOOKS_FERMION_COUNT_POS) THEN
  REWRITE_TAC[REAL_LE_POW_2] THEN DISCH_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `log(exp(s0 * X + tr_shared_spectral_books_fermion_log_partition (s0 / X)))` THEN
  ASM_SMT_TAC[LOG_MONO_LE_IMP; LOG_EXP]);;

let TR_SHARED_SPECTRAL_BOOKS_TENDSTO_LOG_FERMION_COUNT_DIV_SQRT = prove
 (`((\h. log(&(tr_shared_spectral_books_fermion_count h)) / sqrt h) --->
    &2 * sqrt tr_shared_spectral_books_fermion_free_energy) at_posinfinity`,
  MP_TAC TR_SHARED_SPECTRAL_BOOKS_FERMION_FREE_ENERGY_POS THEN STRIP_TAC THEN
  MP_TAC TR_SHARED_SPECTRAL_BOOKS_FERMION_COUNT_LOWER THEN
  MP_TAC TR_SHARED_SPECTRAL_BOOKS_FERMION_COUNT_UPPER THEN
  ABBREV_TAC `s0 = sqrt tr_shared_spectral_books_fermion_free_energy` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `&0 < s0` ASSUME_TAC THENL
   [EXPAND_TAC "s0" THEN ASM_SIMP_TAC[SQRT_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < log(&2)` ASSUME_TAC THENL
   [MATCH_MP_TAC LOG_POS_LT THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REALLIM_AT_POSINFINITY] THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < e / (&8 * s0)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `d = min (&1 / &2) (e / (&8 * s0))` THEN
  SUBGOAL_THEN `&0 < d /\ d <= &1 / &2 /\ d <= e / (&8 * s0)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN REWRITE_TAC[REAL_LT_MIN; REAL_MIN_LE] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `d * (&8 * s0) <= e` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_RDIV_EQ];
    ALL_TAC] THEN
  ABBREV_TAC `q = &1 - d` THEN
  SUBGOAL_THEN `&0 < q /\ q < &1 /\ &1 - q = d` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&2 * s0 - e / &2 <= s0 * (q + q pow 3)` ASSUME_TAC THENL
   [SUBGOAL_THEN `s0 * (q + q pow 3) = &2 * s0 - s0 * d * (&2 + q + q pow 2)`
    SUBST1_TAC THENL [EXPAND_TAC "q" THEN REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(s0 * d) * (&2 + q + q pow 2) <= (s0 * d) * &4` MP_TAC THENL
     [ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_MUL; REAL_POW_1_LE];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < s0 * q * d pow 2` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_MUL; REAL_POW_LT];
    ALL_TAC] THEN
  ABBREV_TAC `X0 = (&4 * log(&2)) / (s0 * q * d pow 2) + (&8 * log(&2)) / e + &1` THEN
  SUBGOAL_THEN `(&4 * log(&2)) / (s0 * q * d pow 2) <= X0 /\ (&8 * log(&2)) / e <= X0 /\
                &0 < X0`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_DIV];
    ALL_TAC] THEN
  EXISTS_TAC `X0 pow 2` THEN X_GEN_TAC `h:real` THEN
  REWRITE_TAC[real_ge] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= h` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `X0 pow 2` THEN
    ASM_REWRITE_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `X0 <= sqrt h` ASSUME_TAC THENL
   [MP_TAC(MATCH_MP SQRT_MONO_LE (ASSUME `X0 pow 2 <= h`)) THEN
    ASM_SIMP_TAC[POW_2_SQRT; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  ABBREV_TAC `X = sqrt h` THEN
  SUBGOAL_THEN `h = X pow 2` SUBST1_TAC THENL
   [EXPAND_TAC "X" THEN ASM_SIMP_TAC[SQRT_POW_2]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&4 * log(&2) <= s0 * q * (&1 - q) pow 2 * X` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(&4 * log(&2)) / (s0 * q * d pow 2) <= X` MP_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&8 * log(&2) <= e * X` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LDIV_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&2 * s0 - e / &2) * X <= (s0 * (q + q pow 3)) * X` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`q:real`; `X:real`]) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `X:real`) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `log(&(tr_shared_spectral_books_fermion_count (X pow 2))) / X - &2 * s0 =
    (log(&(tr_shared_spectral_books_fermion_count (X pow 2))) - &2 * s0 * X) / X`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < X` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ABS_DIV; REAL_LT_LDIV_EQ; REAL_ARITH `&0 < x ==> abs x = x`] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Logarithmic dimensions of the shifted fermionic crossing                  *)
(* (TR_SHARED_SPECTRAL_BOOKS_FERMION_EXISTS_SCALED_DIMENSIONS).              *)
(* ------------------------------------------------------------------------- *)

let TR_SHARED_SPECTRAL_BOOKS_FERMION_FLOOR_SEQ_NUM = prove
 (`!K:real.
        &0 <= K
        ==> ?h:num->num. !n. &(h n) <= K * &n pow 2 /\ K * &n pow 2 < &(h n) + &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `n:num` THEN
  MP_TAC(SPEC `K * &n pow 2` FLOOR_POS) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_POS]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `m:num`) THEN EXISTS_TAC `m:num` THEN
  MP_TAC(SPEC `K * &n pow 2` FLOOR) THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_FLOOR_SEQ_INT = prove
 (`!K:real.
        ?s:num->int. !n. real_of_int(s n) <= K * &n pow 2 /\
                         K * &n pow 2 < real_of_int(s n) + &1`,
  GEN_TAC THEN REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `n:num` THEN
  EXISTS_TAC `int_of_real(floor(K * &n pow 2))` THEN
  MP_TAC(SPEC `K * &n pow 2` FLOOR) THEN STRIP_TAC THEN
  SUBGOAL_THEN `real_of_int(int_of_real(floor(K * &n pow 2))) = floor(K * &n pow 2)`
  SUBST1_TAC THENL [ASM_MESON_TAC[int_tybij]; ASM_REWRITE_TAC[]]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_RATIO_LIMIT = prove
 (`!(x:num->real) K C.
        (!n. abs(x n - K * &n pow 2) <= C)
        ==> ((\n. x n / &n pow 2) ---> K) sequentially`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[REALLIM_NULL] THEN
  MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN
  EXISTS_TAC `\n:num. C * inv(&n)` THEN
  SIMP_TAC[REALLIM_NULL_LMUL; REALLIM_1_OVER_N] THEN
  REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `1` THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&1 <= &n /\ &0 < &n` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LE; REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `x n / &n pow 2 - K = (x n - K * &n pow 2) / &n pow 2` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < &n` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_DIV; REAL_ABS_POW; REAL_ABS_NUM] THEN
  SUBGOAL_THEN `&0 < &n pow 2` ASSUME_TAC THENL [ASM_SIMP_TAC[REAL_POW_LT]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
  SUBGOAL_THEN `(C * inv(&n)) * &n pow 2 = C * &n` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < &n` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
  MP_TAC(SPEC `x n - K * &n pow 2` REAL_ABS_POS) THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(SPECL [`C:real`; `&1`; `&n`] REAL_LE_LMUL) THEN
  ANTS_TAC THEN ASM_REAL_ARITH_TAC);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_RATIO_DIVERGES = prove
 (`!(x:num->real) m.
        &0 < m /\ ((\n. x n / &n pow 2) ---> m) sequentially
        ==> !b. ?N. !n. N <= n ==> b <= x n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `b:real` THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [REALLIM_SEQUENTIALLY]) THEN
  DISCH_THEN(MP_TAC o SPEC `m / &2`) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `N1:num`) THEN
  MP_TAC(SPEC `(&2 * abs b) / m` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `N2:num`) THEN
  EXISTS_TAC `N1 + N2 + 1` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `&1 <= &n /\ &N2 <= &n` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &n pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `m / &2 * &n pow 2 <= x n` ASSUME_TAC THENL
   [SUBGOAL_THEN `m / &2 <= x n / &n pow 2` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs b <= m / &2 * &n` ASSUME_TAC THENL
   [SUBGOAL_THEN `(&2 * abs b) / m <= &n` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `m / &2 * &n <= m / &2 * &n pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_2] THEN
    MP_TAC(SPECL [`&n`; `&1`; `&n`] REAL_LE_LMUL) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_LOG2_COUNT_LIMIT = prove
 (`!(x:num->real) r.
        &0 < r /\
        ((\n. x n / &n pow 2) --->
         r pow 2 * (log(&2) / (&2 * sqrt tr_shared_spectral_books_fermion_free_energy)) pow 2)
        sequentially
        ==> ((\n. log(&(tr_shared_spectral_books_fermion_count (x n))) / log(&2) / &n)
             ---> r) sequentially`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC TR_SHARED_SPECTRAL_BOOKS_FERMION_FREE_ENERGY_POS THEN STRIP_TAC THEN
  MP_TAC TR_SHARED_SPECTRAL_BOOKS_TENDSTO_LOG_FERMION_COUNT_DIV_SQRT THEN
  ABBREV_TAC `s0 = sqrt tr_shared_spectral_books_fermion_free_energy` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < s0` ASSUME_TAC THENL
   [EXPAND_TAC "s0" THEN ASM_SIMP_TAC[SQRT_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < log(&2)` ASSUME_TAC THENL
   [MATCH_MP_TAC LOG_POS_LT THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `m = r pow 2 * (log(&2) / (&2 * s0)) pow 2` THEN
  SUBGOAL_THEN `&0 < m /\ sqrt m = r * (log(&2) / (&2 * s0))` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_MUL; REAL_LT_DIV; REAL_POW_LT; POW_2_SQRT; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL TR_SHARED_SPECTRAL_BOOKS_FERMION_RATIO_DIVERGES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `((\n. log(&(tr_shared_spectral_books_fermion_count (x n))) / sqrt(x n)) ---> &2 * s0)
    sequentially`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `((\h. log(&(tr_shared_spectral_books_fermion_count h)) / sqrt h) ---> &2 * s0)
      at_posinfinity` THEN
    REWRITE_TAC[REALLIM_AT_POSINFINITY; REALLIM_SEQUENTIALLY; real_ge] THEN
    DISCH_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN
    MP_TAC(SPEC `b:real` (ASSUME `!b. ?N. !n. N <= n ==> b <= (x:num->real) n`)) THEN
    MATCH_MP_TAC MONO_EXISTS THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `((\n. sqrt(x n) / &n) ---> sqrt m) sequentially` ASSUME_TAC THENL
   [SUBGOAL_THEN `!n. sqrt(x n) / &n = sqrt(x n / &n pow 2)`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN REWRITE_TAC[SQRT_DIV] THEN SIMP_TAC[POW_2_SQRT; REAL_POS]; ALL_TAC] THEN
    MATCH_MP_TAC REALLIM_REAL_CONTINUOUS_FUNCTION THEN
    ASM_REWRITE_TAC[REAL_CONTINUOUS_AT_SQRT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\n. (log(&(tr_shared_spectral_books_fermion_count (x n))) / sqrt(x n)) *
          (sqrt(x n) / &n)) ---> (&2 * s0) * sqrt m) sequentially`
  ASSUME_TAC THENL [MATCH_MP_TAC REALLIM_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `((\n. ((log(&(tr_shared_spectral_books_fermion_count (x n))) / sqrt(x n)) *
           (sqrt(x n) / &n)) / log(&2)) ---> ((&2 * s0) * sqrt m) / log(&2))
    sequentially`
  MP_TAC THENL
   [MATCH_MP_TAC REALLIM_DIV THEN ASM_REWRITE_TAC[REALLIM_CONST] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `((&2 * s0) * sqrt m) / log(&2) = r` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[] THEN MAP_EVERY UNDISCH_TAC [`&0 < s0`; `&0 < log(&2)`] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] REALLIM_TRANSFORM_EVENTUALLY) THEN
  REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN
  MP_TAC(SPEC `&1` (ASSUME `!b. ?N. !n. N <= n ==> b <= (x:num->real) n`)) THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `N + 1` THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < sqrt(x n) /\ &0 < &n` MP_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LT THEN
      MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `&1` THEN
      REWRITE_TAC[REAL_LT_01] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC];
    UNDISCH_TAC `&0 < log(&2)` THEN CONV_TAC REAL_FIELD]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_OVERHEAD = prove
 (`!(h:num->num) K.
        (!n. &(h n) <= K * &n pow 2)
        ==> ((\n. log(&((h n + 1) EXP 3)) / log(&2) / &n) ---> &0) sequentially`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < log(&2)` ASSUME_TAC THENL
   [MATCH_MP_TAC LOG_POS_LT THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN
  EXISTS_TAC `\n. &3 / log(&2) * (log(abs K + &1) * inv(&n) + &2 * (log(&n) / &n))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC REALLIM_NULL_LMUL THEN MATCH_MP_TAC REALLIM_NULL_ADD THEN
    ASM_SMT_TAC[REALLIM_NULL_LMUL; REALLIM_1_OVER_N; REALLIM_LOG_OVER_N]] THEN
  REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `1` THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&1 <= &n /\ &0 < &n` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LE; REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_POW; GSYM REAL_OF_NUM_ADD] THEN
  SUBGOAL_THEN `&0 < &(h(n:num)) + &1` ASSUME_TAC THENL
   [MP_TAC(SPEC `h(n:num):num` REAL_POS) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[LOG_POW] THEN
  SUBGOAL_THEN `&0 <= log(&(h(n:num)) + &1)` ASSUME_TAC THENL
   [MATCH_MP_TAC LOG_POS THEN MP_TAC(SPEC `h(n:num):num` REAL_POS) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `log(&(h(n:num)) + &1) <= log(abs K + &1) + &2 * log(&n)` ASSUME_TAC THENL
   [SUBGOAL_THEN `&(h(n:num)) + &1 <= (abs K + &1) * &n pow 2` ASSUME_TAC THENL
     [SUBGOAL_THEN `K * &n pow 2 <= abs K * &n pow 2 /\ &1 <= &n pow 2` MP_TAC THENL
       [ASM_SMT_TAC[REAL_LE_RMUL; REAL_POW_LE_1];
        FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    ASM_SMT_TAC[LOG_MONO_LE_IMP; REAL_POW_LT; LOG_MUL; LOG_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&3 / log(&2) * (log(abs K + &1) * inv(&n) + &2 * (log(&n) / &n)) =
    (&3 * (log(abs K + &1) + &2 * log(&n))) / log(&2) / &n`
  SUBST1_TAC THENL [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_DIV; REAL_LT_IMP_LE; REAL_LE_DIV2_EQ]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_LABEL_LIMIT = prove
 (`!(D:num->num) t.
        eventually (\n. 2 <= D n) sequentially /\
        ((\n. log(&(D n)) / log(&2) / &n) ---> t) sequentially
        ==> ((\n. log(&(D n - 1)) / log(&2) / &n) ---> t) sequentially`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < log(&2)` ASSUME_TAC THENL
   [MATCH_MP_TAC LOG_POS_LT THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REALLIM_TRANSFORM THEN
  EXISTS_TAC `\n. log(&(D n)) / log(&2) / &n` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN EXISTS_TAC `\n:num. inv(&n)` THEN
  REWRITE_TAC[REALLIM_1_OVER_N] THEN
  FIRST_X_ASSUM(MP_TAC o BETA_RULE o GEN_REWRITE_RULE I [EVENTUALLY_SEQUENTIALLY]) THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `N + 1` THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `2 <= D(n:num)` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &n` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&(D(n:num) - 1) = &(D n) - &1` SUBST1_TAC THENL
   [MATCH_MP_TAC(GSYM REAL_OF_NUM_SUB) THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&2 <= &(D(n:num))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `log(&(D(n:num)) - &1) <= log(&(D n)) /\
                log(&(D n)) - log(&2) <= log(&(D n) - &1)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[LOG_MONO_LE_IMP; LOG_DIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `log(&(D(n:num))) / log(&2) / &n - log(&(D n) - &1) / log(&2) / &n =
    ((log(&(D n)) - log(&(D n) - &1)) / log(&2)) / &n`
  SUBST1_TAC THENL [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(log(&(D(n:num))) - log(&(D n) - &1)) / log(&2) <= &1 /\
                &0 <= (log(&(D n)) - log(&(D n) - &1)) / log(&2)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= ((log(&(D(n:num))) - log(&(D n) - &1)) / log(&2)) / &n`
  ASSUME_TAC THENL [ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`] THEN
  SUBGOAL_THEN `inv(&n) = &1 / &n` SUBST1_TAC THENL
   [REWRITE_TAC[real_div; REAL_MUL_LID]; ASM_SIMP_TAC[REAL_LE_DIV2_EQ]]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_CARD_STATES_NAT_POS = prove
 (`!k:num. 0 < CARD(tr_shared_spectral_books_fermion_states (&k))`,
  GEN_TAC THEN
  SIMP_TAC[ARITH_RULE `0 < n <=> ~(n = 0)`; CARD_EQ_0;
           TR_SHARED_SPECTRAL_BOOKS_FERMION_FINITE_STATES] THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
  MESON_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_EMPTY_MEM_STATES_NAT]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_CARD_STATES_GE_2 = prove
 (`!k:num. 1 <= k ==> 2 <= CARD(tr_shared_spectral_books_fermion_states (&k))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC `CARD {{}:num->bool, {0}}` THEN CONJ_TAC THENL
   [SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY;
             NOT_EMPTY_INSERT] THEN ARITH_TAC;
    ASM_SMT_TAC[CARD_SUBSET; TR_SHARED_SPECTRAL_BOOKS_FERMION_FINITE_STATES;
      TR_SHARED_SPECTRAL_BOOKS_FERMION_EMPTY_MEM_STATES_NAT;
      TR_SHARED_SPECTRAL_BOOKS_FERMION_MEM_STATES; FINITE_SING;
      tr_shared_spectral_books_fermion_weight; NSUM_SING]]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_EXISTS_SCALED_DIMENSIONS = prove
 (`!t u d.
        &0 < t /\ &0 < u /\ --(t pow 2 + u pow 2) < d /\ d < t pow 2 + u pow 2
        ==> ?(h:num->num) (e:num->num) (s:num->int).
              eventually
                (\n. 0 < CARD(tr_shared_spectral_books_fermion_label (h n)) /\
                     0 < CARD(tr_shared_spectral_books_fermion_states (&(e n))))
                sequentially /\
              ((\n. log(&(CARD(tr_shared_spectral_books_fermion_label (h n)))) /
                    log(&2) / &n) ---> t) sequentially /\
              ((\n. log(&(CARD(tr_shared_spectral_books_fermion_states (&(e n))))) /
                    log(&2) / &n) ---> u) sequentially /\
              ((\n. log(&((h n + 1) EXP 3 *
                          CARD(tr_shared_spectral_books_fermion_states
                                 (&(e n) + &(h n) + &2 * s n)))) /
                    log(&2) / &n)
               ---> sqrt(t pow 2 + u pow 2 + d)) sequentially /\
              ((\n. log(&((h n + 1) EXP 3 *
                          CARD(tr_shared_spectral_books_fermion_states
                                 (&(e n) + &(h n) - &2 * s n)))) /
                    log(&2) / &n)
               ---> sqrt(t pow 2 + u pow 2 - d)) sequentially`,
  REPEAT STRIP_TAC THEN
  MP_TAC TR_SHARED_SPECTRAL_BOOKS_FERMION_FREE_ENERGY_POS THEN STRIP_TAC THEN
  ABBREV_TAC
   `kap = (log(&2) / (&2 * sqrt tr_shared_spectral_books_fermion_free_energy)) pow 2` THEN
  SUBGOAL_THEN `&0 < kap` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_POW_LT; REAL_LT_DIV; LOG_POS_LT; REAL_LT_MUL; SQRT_POS_LT];
    ALL_TAC] THEN
  MAP_EVERY (fun (c,v,l) ->
     MP_TAC(SPEC c TR_SHARED_SPECTRAL_BOOKS_FERMION_FLOOR_SEQ_NUM) THEN
     ANTS_TAC THENL
      [ASM_SMT_TAC[REAL_LE_MUL; REAL_POS; REAL_LE_POW_2; REAL_LT_IMP_LE]; ALL_TAC] THEN
     DISCH_THEN(X_CHOOSE_THEN v (LABEL_TAC l)))
   [`&2 * t pow 2 * kap`,`h:num->num`,"fh"; `&2 * u pow 2 * kap`,`e:num->num`,"fe"] THEN
  MP_TAC(SPEC `d * kap` TR_SHARED_SPECTRAL_BOOKS_FERMION_FLOOR_SEQ_INT) THEN
  DISCH_THEN(X_CHOOSE_THEN `s:num->int` (LABEL_TAC "fs")) THEN
  MAP_EVERY EXISTS_TAC [`h:num->num`; `e:num->num`; `s:num->int`] THEN
  SUBGOAL_THEN
   `!(B:num->int) r C.
        &0 < r /\
        (!n. abs(real_of_int(B n) / &2 - (r pow 2 * kap) * &n pow 2) <= C)
        ==> ((\n. log(&(CARD(tr_shared_spectral_books_fermion_states (B n)))) /
                  log(&2) / &n) ---> r) sequentially /\
            (?N. !n. N <= n ==> &1 <= real_of_int(B n) / &2)`
  (LABEL_TAC "chan") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_STATES_EQ_FERMION_STATES;
                GSYM tr_shared_spectral_books_fermion_count] THEN
    SUBGOAL_THEN
     `((\n. (real_of_int((B:num->int) n) / &2) / &n pow 2) ---> r pow 2 * kap) sequentially`
    ASSUME_TAC THENL
     [MATCH_MP_TAC TR_SHARED_SPECTRAL_BOOKS_FERMION_RATIO_LIMIT THEN
      EXISTS_TAC `C:real` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC TR_SHARED_SPECTRAL_BOOKS_FERMION_LOG2_COUNT_LIMIT THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`\n. real_of_int((B:num->int) n) / &2`; `r pow 2 * kap`]
        TR_SHARED_SPECTRAL_BOOKS_FERMION_RATIO_DIVERGES) THEN
      ASM_SIMP_TAC[REAL_LT_MUL; REAL_POW_LT] THEN
      DISCH_THEN(MATCH_ACCEPT_TAC o SPEC `&1`)];
    ALL_TAC] THEN
  MAP_EVERY (fun (b,r,f,l,nn) ->
     USE_THEN "chan" (MP_TAC o BETA_RULE o SPECL [b; r; `&1`]) THEN
     ANTS_TAC THENL
      [ASM_REWRITE_TAC[int_of_num_th] THEN X_GEN_TAC `n:num` THEN
       USE_THEN f (MP_TAC o SPEC `n:num`) THEN REAL_ARITH_TAC;
       DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC l) (X_CHOOSE_TAC nn))])
   [`\n:num. (&(h n):int)`,`t:real`,"fh","limh",`Nh:num`;
    `\n:num. (&(e n):int)`,`u:real`,"fe","lime",`Ne:num`] THEN
  SUBGOAL_THEN `&0 < t pow 2 + u pow 2 + d /\ &0 < t pow 2 + u pow 2 - d`
  STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY (fun (b,r,l,nn) ->
     USE_THEN "chan" (MP_TAC o BETA_RULE o SPECL [b; r; `&2`]) THEN
     ANTS_TAC THENL
      [ASM_SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_LT_IMP_LE] THEN
       REWRITE_TAC[int_add_th; int_sub_th; int_mul_th; int_of_num_th] THEN
       X_GEN_TAC `n:num` THEN ASM_SMT_TAC[];
       DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC l) (X_CHOOSE_TAC nn))])
   [`\n:num. &(e n) + &(h n) + &2 * (s:num->int) n`,`sqrt(t pow 2 + u pow 2 + d)`,
    "limp",`Np:num`;
    `\n:num. &(e n) + &(h n) - &2 * (s:num->int) n`,`sqrt(t pow 2 + u pow 2 - d)`,
    "limm",`Nm:num`] THEN
  SUBGOAL_THEN `!n:num. Nh <= n ==> 1 <= (h:num->num) n` ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\n. log(&((h n + 1) EXP 3)) / log(&2) / &n) ---> &0) sequentially`
  (LABEL_TAC "over") THENL
   [MATCH_MP_TAC TR_SHARED_SPECTRAL_BOOKS_FERMION_OVERHEAD THEN
    EXISTS_TAC `&2 * t pow 2 * kap` THEN X_GEN_TAC `n:num` THEN
    USE_THEN "fh" (fun th -> REWRITE_TAC[CONJUNCT1(SPEC `n:num` th)]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(B:num->int) N r.
        ((\n. log(&(CARD(tr_shared_spectral_books_fermion_states (B n)))) /
              log(&2) / &n) ---> r) sequentially /\
        (!n. N <= n ==> &1 <= real_of_int(B n) / &2)
        ==> ((\n. log(&((h n + 1) EXP 3 *
                        CARD(tr_shared_spectral_books_fermion_states (B n)))) /
                  log(&2) / &n) ---> r) sequentially`
  (LABEL_TAC "split") THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (fun th2 -> USE_THEN "over" (fun th1 ->
      MP_TAC(BETA_RULE(MATCH_MP REALLIM_ADD (CONJ th1 th2))))) ASSUME_TAC) THEN
    REWRITE_TAC[REAL_ADD_LID] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] REALLIM_TRANSFORM_EVENTUALLY) THEN
    REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN
    EXISTS_TAC `N:num` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `0 < CARD(tr_shared_spectral_books_fermion_states ((B:num->int) n))`
    ASSUME_TAC THENL
     [REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_STATES_EQ_FERMION_STATES;
                  GSYM tr_shared_spectral_books_fermion_count] THEN
      MATCH_MP_TAC TR_SHARED_SPECTRAL_BOOKS_FERMION_COUNT_POS THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `0 < (h(n:num) + 1) EXP 3` ASSUME_TAC THENL
     [REWRITE_TAC[ARITH_RULE `0 < x <=> ~(x = 0)`; EXP_EQ_0] THEN ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
    ASM_SIMP_TAC[LOG_MUL; REAL_OF_NUM_LT] THEN
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `Nh:num` THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_CARD_LABEL;
                TR_SHARED_SPECTRAL_BOOKS_FERMION_CARD_STATES_NAT_POS] THEN
    ASM_SMT_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_CARD_STATES_GE_2];
    REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_CARD_LABEL] THEN
    MATCH_MP_TAC TR_SHARED_SPECTRAL_BOOKS_FERMION_LABEL_LIMIT THEN
    USE_THEN "limh" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `Nh:num` THEN
    X_GEN_TAC `n:num` THEN ASM_SMT_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_CARD_STATES_GE_2];
    USE_THEN "lime" ACCEPT_TAC;
    USE_THEN "split" MATCH_MP_TAC THEN EXISTS_TAC `Np:num` THEN ASM_REWRITE_TAC[];
    USE_THEN "split" MATCH_MP_TAC THEN EXISTS_TAC `Nm:num` THEN ASM_REWRITE_TAC[]]);;
