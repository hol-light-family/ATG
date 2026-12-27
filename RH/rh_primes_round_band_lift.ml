(* ========================================================================= *)
(* Exponentiate the lifted mesh cells chosen by the sampling argument to     *)
(* obtain bands. Before trimming the band is fundamental; after trimming by  *)
(* delta it lies buffered inside the fundamental band, retains almost all of *)
(* its length, and its prime weights dominate the trimmed scores.            *)
(*                                                                           *)
(* Encoding:                                                                 *)
(*  - The band is given explicitly: rh_primes_round_mesh_lift B N d a r, the *)
(*    image of the cells i < N, with the characterization of its carrier     *)
(*    RH_PRIMES_ROUND_MESH_ENCODES.                                          *)
(*  - Band validity rh_primes_band is a separate conclusion of               *)
(*    RH_PRIMES_ROUND_MESH_EXISTS_BAND and RH_PRIMES_ROUND_MESH_REALIZE.     *)
(*  - The samples of primes are finite sets P of numbers with all elements   *)
(*    prime; the shifted log sample is the lambda term                       *)
(*    \p. log(&p) - log X.                                                   *)
(*  - The integer powers lemma RH_PRIMES_ROUND_MESH_ZPOW_EXP and the         *)
(*    telescoping sum RH_PRIMES_ROUND_MESH_TELESCOPE are local helpers.      *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Library/floor.ml";;
needs "Multivariate/realanalysis.ml";;
needs "RH/rh_primes_scale.ml";;
needs "RH/rh_primes_round_sampling.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Helpers: integer powers as exponentials, telescoping sums.                *)
(* ------------------------------------------------------------------------- *)

let RH_PRIMES_ROUND_MESH_ZPOW_EXP = prove
 (`!r n. &0 < r ==> r zpow n = exp(real_of_int n * log r)`,
  MATCH_ACCEPT_TAC RH_PRIMES_BAND_OPS_ZPOW_EXP);;

let RH_PRIMES_ROUND_MESH_TELESCOPE = prove
 (`!f c n. sum {i | i < n} (\i. (f(i + 1) - f i) - c) = (f n - f 0) - &n * c`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_SMT_TAC[SUM_CLAUSES_NUMSEG_LT]);;

(* ------------------------------------------------------------------------- *)
(* The band of exponentiated cells trimmed by r.                             *)
(* ------------------------------------------------------------------------- *)

let rh_primes_round_mesh_lift = new_definition
 `rh_primes_round_mesh_lift (B:real) (N:num) (d:real) (a:num->real) (r:real) =
        IMAGE (\i. (exp(rh_primes_round_left B N d i (a i) + r),
                    exp(rh_primes_round_right B N d i (a i) - r)))
              {i | i < N}`;;

let RH_PRIMES_ROUND_MESH_ENCODES = prove
 (`!B N d a r x.
        x IN rh_primes_band_carrier (rh_primes_round_mesh_lift B N d a r) <=>
        ?i. i < N /\ exp(rh_primes_round_left B N d i (a i) + r) <= x /\
            x <= exp(rh_primes_round_right B N d i (a i) - r)`,
  REWRITE_TAC[rh_primes_band_carrier; rh_primes_round_mesh_lift; IN_ELIM_THM;
              EXISTS_IN_IMAGE]);;

let RH_PRIMES_ROUND_MESH_EXISTS_BAND = prove
 (`!B N d a r.
        rh_primes_round_mesh B N d /\ (!i. i < N ==> integer(a i)) /\
        &0 <= r /\ &2 * r < B / &N / &2
        ==> rh_primes_band (rh_primes_round_mesh_lift B N d a r) /\
            rh_primes_band_card (rh_primes_round_mesh_lift B N d a r) <= N /\
            rh_primes_band_log_length (rh_primes_round_mesh_lift B N d a r) =
            B - &N * (&2 * r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i < N
        ==> rh_primes_round_left B N d i (a i) + r <
            rh_primes_round_right B N d i (a i) - r`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_PRIMES_ROUND_MESH_LENGTH]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. i < N /\ j < N /\ ~(i = j)
          ==> rh_primes_round_right B N d i (a i) - r <=
              rh_primes_round_left B N d j (a j) + r \/
              rh_primes_round_right B N d j (a j) - r <=
              rh_primes_round_left B N d i (a i) + r`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`B:real`; `N:num`; `d:real`; `i:num`; `j:num`;
                  `(a:num->real) i`; `(a:num->real) j`]
      RH_PRIMES_ROUND_MESH_SEPARATED) THEN
    ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[rh_primes_band; rh_primes_round_mesh_lift; IMP_CONJ; RIGHT_FORALL_IMP_THM;
      FORALL_IN_IMAGE; IN_ELIM_THM; FINITE_IMAGE; FINITE_NUMSEG_LT;
      REAL_EXP_POS_LT] THEN
    ASM_SMT_TAC[REAL_EXP_MONO_LT; REAL_EXP_MONO_LE];
    REWRITE_TAC[rh_primes_band_card; rh_primes_round_mesh_lift] THEN
    ASM_SMT_TAC[CARD_IMAGE_LE; FINITE_NUMSEG_LT; CARD_NUMSEG_LT];
    REWRITE_TAC[rh_primes_band_log_length; rh_primes_round_mesh_lift] THEN
    W(MP_TAC o PART_MATCH (lhs o rand) SUM_IMAGE o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[REAL_EXP_INJ]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF; LOG_EXP] THEN
    TRANS_TAC EQ_TRANS `sum {i | i < N} (\i. (rh_primes_round_cut B N d (i + 1) -
      rh_primes_round_cut B N d i) - &2 * r)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[SUM_EQ; rh_primes_round_left; rh_primes_round_right];
      ASM_SIMP_TAC[RH_PRIMES_ROUND_MESH_TELESCOPE; RH_PRIMES_ROUND_CUT_0;
        RH_PRIMES_ROUND_CUT_N] THEN
      REAL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Covering, buffer and the weight comparison.                               *)
(* ------------------------------------------------------------------------- *)

let RH_PRIMES_ROUND_MESH_COVERS = prove
 (`!q N d a.
        &0 < q /\ rh_primes_round_mesh (log q) N d /\
        (!i. i < N ==> integer(a i))
        ==> rh_primes_band_covers (rh_primes_round_mesh_lift (log q) N d a (&0)) q`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_primes_band_covers; RH_PRIMES_ROUND_MESH_ENCODES] THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`log q`; `N:num`; `d:real`; `log x`] RH_PRIMES_ROUND_MESH_COVER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `k:real` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `int_of_real((a:num->real) i - k)` THEN
  ASM_SMT_TAC[RH_PRIMES_ROUND_MESH_ZPOW_EXP; REAL_OF_INT_OF_REAL; INTEGER_CLOSED;
              REAL_EXP_ADD; EXP_LOG; REAL_EXP_MONO_LE; rh_primes_round_left;
              rh_primes_round_right]);;

let RH_PRIMES_ROUND_MESH_EXP_GAP = prove
 (`!r c s. &0 <= r /\ c <= exp s ==> r * c <= exp(s + r) - exp s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_EXP_ADD] THEN
  TRANS_TAC REAL_LE_TRANS `r * exp s` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`exp s`; `exp r - (&1 + r)`] REAL_LE_MUL) THEN
    ASM_SMT_TAC[REAL_EXP_LE_X; REAL_EXP_POS_LT]]);;

let RH_PRIMES_ROUND_MESH_BUFFER = prove
 (`!B N d a delta c x y.
        &0 <= delta /\
        (!i. i < N ==> c <= exp(rh_primes_round_left B N d i (a i))) /\
        x IN rh_primes_band_carrier (rh_primes_round_mesh_lift B N d a delta) /\
        abs(y - x) < delta * c
        ==> y IN euclideanreal interior_of
                   rh_primes_band_carrier (rh_primes_round_mesh_lift B N d a (&0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[RH_PRIMES_ROUND_MESH_ENCODES] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `real_interval[exp(rh_primes_round_left B N d i (a i)),
                  exp(rh_primes_round_right B N d i (a i))] SUBSET
    rh_primes_band_carrier (rh_primes_round_mesh_lift B N d a (&0))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_REAL_INTERVAL; RH_PRIMES_ROUND_MESH_ENCODES]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (ISPEC `euclideanreal` INTERIOR_OF_MONO)) THEN
  REWRITE_TAC[INTERIOR_OF_REAL_INTERVAL; SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[IN_REAL_INTERVAL] THEN
  SUBGOAL_THEN `c <= exp(rh_primes_round_left B N d i (a i))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`delta:real`; `c:real`; `rh_primes_round_left B N d i (a i)`]
    RH_PRIMES_ROUND_MESH_EXP_GAP) THEN
  MP_TAC(SPECL [`delta:real`; `c:real`; `rh_primes_round_right B N d i (a i) - delta`]
    RH_PRIMES_ROUND_MESH_EXP_GAP) THEN
  ASM_REWRITE_TAC[REAL_SUB_ADD] THEN ASM_REAL_ARITH_TAC);;

let RH_PRIMES_ROUND_MESH_SCORE_LE_WEIGHT = prove
 (`!B N d a delta P w s X.
        rh_primes_round_mesh B N d /\ (!i. i < N ==> integer(a i)) /\ &0 < delta /\
        rh_primes_band (rh_primes_round_mesh_lift B N d a delta) /\
        FINITE P /\ (!p. p IN P ==> prime p) /\ (!p. prime p ==> &0 <= w p) /\
        &0 < s /\ &0 < X
        ==> sum {i | i < N}
              (\i. rh_primes_round_mesh_score B N d P (\p. log(&p) - log X) w delta
                     i (a i) (log s))
            <= rh_primes_band_weight (rh_primes_round_mesh_lift B N d a delta)
                                     (s / X) w`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_primes_round_mesh_score] THEN
  W(MP_TAC o PART_MATCH (lhs o rand) SUM_SWAP o lhand o snd) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC REAL_LE_TRANS `sum P (\p. if p IN rh_primes_band_primes
    (rh_primes_round_mesh_lift B N d a delta) (s / X) then (w:num->real) p else &0)`
    THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC RH_PRIMES_ROUND_SUM_ITE_LE_UNIQUE THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [COND_CASES_TAC THEN ASM_SIMP_TAC[REAL_LE_REFL];
      ASM_SMT_TAC[RH_PRIMES_BAND_MEM_PRIMES; RH_PRIMES_ROUND_MESH_ENCODES; PRIME_IMP_NZ;
                  REAL_EXP_ADD; REAL_EXP_SUB; EXP_LOG; REAL_EXP_MONO_LE];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      ASM_CASES_TAC `i:num = j` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`B:real`; `N:num`; `d:real`; `i:num`; `j:num`;
                    `(a:num->real) i`; `(a:num->real) j`]
        RH_PRIMES_ROUND_MESH_SEPARATED) THEN
      ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC];
    REWRITE_TAC[GSYM SUM_RESTRICT_SET; rh_primes_band_weight] THEN
    MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[rh_primes_band_primes; RH_PRIMES_BAND_FINITE_PRIMES];
      SET_TAC[];
      ASM_SIMP_TAC[IN_DIFF; RH_PRIMES_BAND_MEM_PRIMES]]]);;

(* ------------------------------------------------------------------------- *)
(* The regular band and its core from lifted mesh cells.                     *)
(* ------------------------------------------------------------------------- *)

let RH_PRIMES_ROUND_MESH_REALIZE = prove
 (`!b m q N d a delta.
        &0 < &b /\ &0 < &q /\ rh_primes_round_mesh (log(&q)) N d /\
        (!i. i < N
             ==> integer(a i) /\
                 --log(&b) <= rh_primes_round_left (log(&q)) N d i (a i) /\
                 rh_primes_round_right (log(&q)) N d i (a i) <= log(&b)) /\
        N <= m EXP 100 /\ &0 < delta /\
        &2 * delta < log(&q) / &N / &2 /\
        &1 / (&m) pow 100 < delta * (&1 / &b) /\
        &N * (&2 * delta) <= &1 / (&m) pow 3
        ==> ?L core.
              rh_primes_band L /\ rh_primes_band core /\
              rh_primes_regular_l b m q L core /\
              !P w s X. FINITE P /\ (!p. p IN P ==> prime p) /\
                        (!p. prime p ==> &0 <= w p) /\
                        &0 < s /\ &0 < X
                        ==> sum {i | i < N}
                              (\i. rh_primes_round_mesh_score (log(&q)) N d P
                                     (\p. log(&p) - log X) w delta i (a i) (log s))
                            <= rh_primes_band_weight core (s / X) w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_PRIMES_ROUND_MESH_BASIC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_primes_round_mesh]) THEN
  SUBGOAL_THEN `!i. i < N ==> integer((a:num->real) i)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < log(&q) / &N / &2` ASSUME_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LT_DIV THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < N ==> &1 / &b <= exp(rh_primes_round_left (log(&q)) N d i (a i))`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `exp(--log(&b))` THEN ASM_SMT_TAC[REAL_EXP_NEG; EXP_LOG; real_div;
      REAL_EXP_MONO_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < N ==> exp(rh_primes_round_right (log(&q)) N d i (a i)) <= &b`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_EXP_MONO_LE; EXP_LOG]; ALL_TAC] THEN
  MP_TAC(SPECL [`log(&q)`; `N:num`; `d:real`; `a:num->real`; `&0`]
    RH_PRIMES_ROUND_MESH_EXISTS_BAND) THEN
  ASM_REWRITE_TAC[REAL_LE_REFL; REAL_MUL_RZERO; REAL_SUB_RZERO] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`log(&q)`; `N:num`; `d:real`; `a:num->real`; `delta:real`]
    RH_PRIMES_ROUND_MESH_EXISTS_BAND) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`rh_primes_round_mesh_lift (log(&q)) N d a (&0)`;
    `rh_primes_round_mesh_lift (log(&q)) N d a delta`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[RH_PRIMES_ROUND_MESH_SCORE_LE_WEIGHT]] THEN
  ASM_REWRITE_TAC[rh_primes_regular_l; rh_primes_band_fundamental] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RH_PRIMES_ROUND_MESH_ENCODES; IN_REAL_INTERVAL];
    ASM_MESON_TAC[LE_TRANS];
    MATCH_MP_TAC RH_PRIMES_ROUND_MESH_COVERS THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SUBSET; RH_PRIMES_ROUND_MESH_ENCODES;
                REAL_ADD_RID; REAL_SUB_RZERO] THEN
    X_GEN_TAC `x:real` THEN DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THENL
     [EXISTS_TAC `exp(rh_primes_round_left (log(&q)) N d i (a i) + delta)`;
      EXISTS_TAC `exp(rh_primes_round_right (log(&q)) N d i (a i) - delta)`] THEN
    ASM_REWRITE_TAC[REAL_EXP_MONO_LE] THEN ASM_REAL_ARITH_TAC;
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC RH_PRIMES_ROUND_MESH_BUFFER THEN
    MAP_EVERY EXISTS_TAC [`delta:real`; `&1 / &b`; `x:real`] THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;
