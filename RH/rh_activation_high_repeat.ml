(* ========================================================================= *)
(* Scheduling a stage by adding batches one at a time: pools of separated    *)
(* centers, the growth hypothesis (one more batch is cheap far enough to     *)
(* the left on the logarithmic scale), and the two assembly lemmas: a pool   *)
(* of any size (RH_ACTIVATION_HIGH_GROW_POOL), and a schedule covering all   *)
(* dilation classes (RH_ACTIVATION_HIGH_GROW_COVERS).                        *)
(*                                                                           *)
(* Encoding. Radii, stages, batches, histories and coverage are those of     *)
(* RH/rh_activation_high_batch.ml: a radius is a real r with                 *)
(* rh_activation_high_radius r, its inner radius is                          *)
(* rh_activation_high_radius_inner r, a history is a list of lists of        *)
(* batches, and a batch b occurs in the history hist if MEM blk hist and     *)
(* MEM b blk for some blk.                                                   *)
(*  - A pool is the predicate rh_activation_high_pool r cap stage hist       *)
(*    centers (centers a set of reals), with FINITE centers as its first     *)
(*    conjunct; then: the centers are twice the inner radius apart, each     *)
(*    center plus the inner radius is at most cap, and their batches occur   *)
(*    in hist.                                                               *)
(*  - The growth hypothesis is rh_activation_high_grow cost base stage       *)
(*    step: that hist contains the base is stated on batches; far enough to  *)
(*    the left is explicit (for all z at most some z0). The block of one     *)
(*    batch is the list [batch].                                             *)
(*  - RH_ACTIVATION_HIGH_GROW_POOL and RH_ACTIVATION_HIGH_GROW_COVERS        *)
(*    assume rh_activation_high_radius r. The lemmas                         *)
(*    RH_ACTIVATION_HIGH_REPEAT_... are internal.                            *)
(*                                                                           *)
(* Priority: prioritize_real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_activation_high_batch.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Pools of centers and the growth hypothesis.                               *)
(* ------------------------------------------------------------------------- *)

let rh_activation_high_pool = new_definition
 `rh_activation_high_pool (r:real) (cap:real)
                          (stage:rh_activation_high_stage)
                          (hist:(rh_activation_high_batch list)list)
                          (centers:real->bool) <=>
        FINITE centers /\
        (!z y. z IN centers /\ y IN centers /\ ~(z = y)
               ==> &2 * rh_activation_high_radius_inner r <= abs(z - y)) /\
        (!z. z IN centers ==> z + rh_activation_high_radius_inner r <= cap) /\
        (!z. z IN centers
             ==> ?blk. MEM blk hist /\
                       MEM (rh_activation_high_batch_mk stage z) blk)`;;

let rh_activation_high_grow = new_definition
 `rh_activation_high_grow (cost:(rh_activation_high_batch list)list->real)
                          (base:(rh_activation_high_batch list)list)
                          (stage:rh_activation_high_stage) (step:real) <=>
        !hist. (!b. (?blk. MEM blk base /\ MEM b blk)
                    ==> (?blk. MEM blk hist /\ MEM b blk))
               ==> ?z0. !z. z <= z0
                            ==> cost (CONS [rh_activation_high_batch_mk stage z]
                                           hist) <=
                                cost hist + step`;;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas: RH_ACTIVATION_HIGH_REPEAT_LOWER, _ENLARGE, _HIT and      *)
(* _ASSEMBLE.                                                                *)
(* ------------------------------------------------------------------------- *)

let RH_ACTIVATION_HIGH_REPEAT_LOWER = prove
 (`!s:real->bool. FINITE s ==> ?b. !x. x IN s ==> b <= x`,
  ASM_SMT_TAC[FINITE_INDUCT_STRONG]);;

let RH_ACTIVATION_HIGH_REPEAT_ENLARGE = prove
 (`!r cap stage hist centers.
        rh_activation_high_radius r /\
        rh_activation_high_pool r cap stage hist centers
        ==> ?z0. !z. z <= z0
                     ==> ~(z IN centers) /\
                         rh_activation_high_pool r cap stage
                           (CONS [rh_activation_high_batch_mk stage z] hist)
                           (z INSERT centers)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_ACTIVATION_HIGH_RADIUS_INNER_POS) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[rh_activation_high_pool]) THEN
  DISCH_THEN(X_CHOOSE_THEN `lb:real` (LABEL_TAC "lb") o
    MATCH_MP RH_ACTIVATION_HIGH_REPEAT_LOWER) THEN
  EXISTS_TAC `min (cap - rh_activation_high_radius_inner r)
                  (lb - &2 * rh_activation_high_radius_inner r)` THEN
  X_GEN_TAC `z:real` THEN REWRITE_TAC[REAL_LE_MIN] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!y. y IN centers
        ==> &2 * rh_activation_high_radius_inner r <= abs(z - y) /\
            &2 * rh_activation_high_radius_inner r <= abs(y - z) /\
            ~(z = y)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `rh_activation_high_pool r cap stage hist centers` THEN
  REWRITE_TAC[rh_activation_high_pool; FINITE_INSERT; IN_INSERT; MEM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[];
    ASM_SMT_TAC[];
    ASM_SMT_TAC[];
    ASM_SMT_TAC[MEM]]);;

let RH_ACTIVATION_HIGH_REPEAT_HIT = prove
 (`!target period (P:real->bool).
        &0 < period /\ (?z0. !z. z <= z0 ==> P z)
        ==> ?a. P(target - &a * period)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `(target - z0) / period` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `a:num`) THEN EXISTS_TAC `a:num` THEN
  ASM_SMT_TAC[REAL_LE_LDIV_EQ]);;

let RH_ACTIVATION_HIGH_REPEAT_ASSEMBLE = prove
 (`!cost base stage step r cap period target n.
        rh_activation_high_grow cost base stage step /\
        rh_activation_high_radius r /\ &0 < period
        ==> ?hist centers.
              rh_activation_high_pool r cap stage hist centers /\
              CARD centers = n /\
              cost hist <= cost base + &n * step /\
              (!b. (?blk. MEM blk base /\ MEM b blk)
                   ==> (?blk. MEM blk hist /\ MEM b blk)) /\
              (!i. i < n ==> ?a. target i - &a * period IN centers)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THENL
   [MAP_EVERY EXISTS_TAC
     [`base:(rh_activation_high_batch list)list`; `{}:real->bool`] THEN
    ASM_SMT_TAC[rh_activation_high_pool; FINITE_EMPTY;
      CARD_CLAUSES];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `hist:(rh_activation_high_batch list)list`
    (X_CHOOSE_THEN `centers:real->bool` STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(MP_TAC o SPEC `hist:(rh_activation_high_batch list)list` o
    REWRITE_RULE[rh_activation_high_grow]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `z1:real`) THEN
  MP_TAC(SPEC_ALL RH_ACTIVATION_HIGH_REPEAT_ENLARGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `z2:real`) THEN
  MP_TAC(SPECL [`(target:num->real) n`; `period:real`;
    `\z. cost (CONS [rh_activation_high_batch_mk stage z] hist) <=
         cost hist + step /\ ~(z IN centers) /\
         rh_activation_high_pool r cap stage
           (CONS [rh_activation_high_batch_mk stage z] hist)
           (z INSERT centers)`] RH_ACTIVATION_HIGH_REPEAT_HIT) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[rh_activation_high_pool; CARD_CLAUSES; MEM]);;

(* ------------------------------------------------------------------------- *)
(* The two assembly lemmas: a pool of any size, and a schedule covering all  *)
(* dilation classes.                                                         *)
(* ------------------------------------------------------------------------- *)

let RH_ACTIVATION_HIGH_GROW_POOL = prove
 (`!cost base stage step r cap n.
        rh_activation_high_grow cost base stage step /\
        rh_activation_high_radius r
        ==> ?hist centers.
              rh_activation_high_pool r cap stage hist centers /\
              CARD centers = n /\
              cost hist <= cost base + &n * step`,
  ASM_SMT_TAC[RH_ACTIVATION_HIGH_REPEAT_ASSEMBLE; REAL_LT_01]);;

let RH_ACTIVATION_HIGH_GROW_COVERS = prove
 (`!cost base stage step r ell n.
        rh_activation_high_grow cost base stage step /\
        rh_activation_high_radius r /\
        &1 < ell /\ 0 < n /\ log ell / &n <= rh_activation_high_radius_inner r
        ==> ?hist. rh_activation_high_covers r hist ell /\
                   cost hist <= cost base + &n * step`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < log ell` ASSUME_TAC THENL
   [MATCH_MP_TAC LOG_POS_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &n` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < log ell / &n /\ log ell = &n * (log ell / &n)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_DIV] THEN
    UNDISCH_TAC `&0 < &n` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ABBREV_TAC `mesh = log ell / &n` THEN
  MP_TAC(SPECL [`cost:(rh_activation_high_batch list)list->real`;
                `base:(rh_activation_high_batch list)list`;
                `stage:rh_activation_high_stage`; `step:real`; `r:real`;
                `&0`; `log ell`; `\i:num. &i * mesh`; `n:num`]
    RH_ACTIVATION_HIGH_REPEAT_ASSEMBLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `hist:(rh_activation_high_batch list)list`
    (X_CHOOSE_THEN `centers:real->bool` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `hist:(rh_activation_high_batch list)list` THEN
  ASM_REWRITE_TAC[rh_activation_high_covers] THEN
  EXISTS_TAC `&1` THEN X_GEN_TAC `s:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < s /\ &0 <= log s` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= log s / mesh` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE]; ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_TAC `k:num` o MATCH_MP FLOOR_POS) THEN
  MP_TAC(SPECL [`k:num`; `n:num`] DIVISION) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `i = k MOD n` THEN ABBREV_TAC `j = k DIV n` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `a:num`) THEN
  FIRST_ASSUM(MP_TAC o SPEC `&i * mesh - &a * &n * mesh` o last o CONJUNCTS o
    REWRITE_RULE[rh_activation_high_pool]) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `blk:rh_activation_high_batch list`
    STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`j + a:num`; `blk:rh_activation_high_batch list`;
    `rh_activation_high_batch_mk stage (&i * mesh - &a * &n * mesh)`] THEN
  ASM_SIMP_TAC[RH_ACTIVATION_HIGH_BATCH_MEM_CORE;
    rh_activation_high_batch_center; REAL_LT_DIV; LOG_DIV; LOG_POW;
    REAL_ARITH `&1 < x ==> &0 < x`; REAL_POW_LT] THEN
  SUBGOAL_THEN `&k * mesh <= log s /\ log s < (&k + &1) * mesh`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_RDIV_EQ; REAL_LT_LDIV_EQ; FLOOR]; ALL_TAC] THEN
  SUBGOAL_THEN `&k = &j * &n + &i` SUBST_ALL_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_ADD]; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
  ASM_REAL_ARITH_TAC);;
