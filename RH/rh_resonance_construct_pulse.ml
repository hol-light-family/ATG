(* ========================================================================= *)
(* Building the filtered multiplication circuit (the construction step of    *)
(* the pulse theorem, using the integer splitting theorem; The circuit, ERH  *)
(* paper): RH_RESONANCE_CONSTRUCT. Budgets for log widths (integer units of  *)
(* log(B)^4/10) and birth errors (fees), the two split rules with a common   *)
(* geometry, one branch, the two-branch step and the iteration, reasoning    *)
(* compositionally about birth cost with rh_birth_can; lead and full values  *)
(* run as one circuit over the product ring.                                 *)
(*                                                                           *)
(*   rh_resonance_build_step p             the unit of log width,            *)
(*                                         log(B)^4/10                       *)
(*   rh_resonance_build_fan_fee p n        the fee n (1/W + 1/W)             *)
(*   rh_resonance_build_fee p n            the fee n (1/B^160 + 1/B^160)     *)
(*   rh_resonance_build_room p             10^8 <= log(B)                    *)
(*   rh_resonance_build_allowance p d      d units of log width              *)
(*   rh_resonance_build_width p n Es x d   x is narrow at the allowance of d *)
(*   rh_resonance_build_target p           k log(B)^4                        *)
(*                                                                           *)
(* Encoding (RH/rh_resonance_construct_spec.ml for rh_resonance_narrow and   *)
(* the form of the statement; RH/rh_resonance_birth_defs.ml for              *)
(* rh_birth_born and rh_birth_can; RH/rh_reflection_fan_splitting.ml for     *)
(* rh_fan_splitting).                                                        *)
(* - K = Q: the pairs in O_K x O_K are int#int;                              *)
(*   rh_resonance_build_width p n Es x d, for a signal x with values in      *)
(*   int#int, is rh_resonance_narrow n Es x                                  *)
(*   (rh_resonance_build_allowance p d), with the number n of lanes and the  *)
(*   label set Es explicit. B, W, k are rh_resonance_params_b p,             *)
(*   rh_resonance_params_w p, rh_resonance_params_k p; log(B) is             *)
(*   log(rh_resonance_params_b p) (B >= 10^4 for valid parameters).          *)
(* - The splitting theorem and the construction are statements about number  *)
(*   fields; for K = Q they are the statements of the theorems               *)
(*   RH_FAN_SPLITTING (RH/rh_reflection_fan_theorem.ml, which this file      *)
(*   also needs) and RH_RESONANCE_CONSTRUCT (no constant names them), with   *)
(*   the phantom coefficient types of the cold prices in rh_birth_born and   *)
(*   rh_birth_can as binders (kty:K->bool) (lty:L->bool). The splitting      *)
(*   theorem is not a hypothesis: the proof of RH_RESONANCE_CONSTRUCT cites  *)
(*   RH_FAN_SPLITTING at the same two types; RH_RESONANCE_CONSTRUCT holds    *)
(*   for every pair of types.                                                *)
(* - Lemmas on the budgets (most are also used in                            *)
(*   RH/erh_resonance_construct_pulse.ml): RH_RESONANCE_BUILD_LOG_B,         *)
(*   _STEP_NONNEG, _ROOM_POWS, _ROOM_LOG, _ROOM_BINS, _ROOM_FITS,            *)
(*   _FEE_NONNEG, _FEE_BRANCH, _FEE_TOTAL, _ALLOWANCE. Internal lemmas of    *)
(*   the construction (the calculus of rh_resonance_build_width, the two     *)
(*   split rules, branch, start, fork, the raw split, the run):              *)
(*   RH_RESONANCE_BUILD_PAIR_OPS, _PAIR_SUM, _WIDTH_MONO, _WIDTH_START,      *)
(*   _WIDTH_FINISH, _WIDTH_SCRAMBLE, _WIDTH_SUB, _WIDTH_MUL, _WIDTH_SUM,     *)
(*   _WIDTH_PULL, _FAN, _GAP, _BRANCH, _LATER, _START, _FORK, _SPLIT_RAW,    *)
(*   _RUN (the rule for n lanes of pairs, RH_RESONANCE_BUILD_LANES, stands   *)
(*   with the rules of rh_birth_can in RH/rh_resonance_birth_can.ml).        *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_resonance_construct_spec.ml";;
needs "RH/rh_reflection_fan_splitting.ml";;
needs "RH/rh_resonance_birth_can.ml";;
needs "RH/rh_resonance_circuit_ops.ml";;
needs "RH/rh_resonance_geometry_bin_geometry.ml";;
needs "RH/rh_resonance_geometry_tactic.ml";;
needs "RH/rh_primes_digit_width.ml";;
needs "RH/rh_reflection_fan_theorem.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Budgets for log widths and birth errors.                                  *)
(* ------------------------------------------------------------------------- *)

let rh_resonance_build_step = new_definition
 `rh_resonance_build_step (p:num#real) =
    log(rh_resonance_params_b p) pow 4 / &10`;;

let rh_resonance_build_fan_fee = new_definition
 `rh_resonance_build_fan_fee (p:num#real) (n:num) =
    &n * (&1 / rh_resonance_params_w p + &1 / rh_resonance_params_w p)`;;

let rh_resonance_build_fee = new_definition
 `rh_resonance_build_fee (p:num#real) (n:num) =
    &n * (&1 / rh_resonance_params_b p pow 160 +
          &1 / rh_resonance_params_b p pow 160)`;;

let rh_resonance_build_room = new_definition
 `rh_resonance_build_room (p:num#real) <=>
    &10 pow 8 <= log(rh_resonance_params_b p)`;;

let rh_resonance_build_allowance = new_definition
 `rh_resonance_build_allowance (p:num#real) (d:num) =
    &d * rh_resonance_build_step p`;;

let rh_resonance_build_width = new_definition
 `rh_resonance_build_width (p:num#real) (n:num) (Es:idx->bool)
                           (x:num->idx->int#int) (d:num) <=>
    rh_resonance_narrow n Es x (rh_resonance_build_allowance p d)`;;

let rh_resonance_build_target = new_definition
 `rh_resonance_build_target (p:num#real) =
    &(rh_resonance_params_k p) * log(rh_resonance_params_b p) pow 4`;;

(* ------------------------------------------------------------------------- *)
(* The construction.                                                         *)
(* ------------------------------------------------------------------------- *)

let RH_RESONANCE_BUILD_LOG_B = prove
 (`!q p. rh_resonance_params q p
         ==> &0 < rh_resonance_params_b p /\
             &16 <= rh_resonance_params_b p /\
             &0 < log(rh_resonance_params_b p) /\
             exp(log(rh_resonance_params_b p)) = rh_resonance_params_b p`,
  ASM_SMT_TAC[RH_RESONANCE_GEOMETRY_TACTIC_BOUNDS; LOG_POS_LT; EXP_LOG]);;

let RH_RESONANCE_BUILD_STEP_NONNEG = prove
 (`!q p. rh_resonance_params q p ==> &0 <= rh_resonance_build_step p`,
  ASM_SMT_TAC[rh_resonance_build_step; REAL_POW_LE;
    RH_RESONANCE_BUILD_LOG_B]);;

let RH_RESONANCE_BUILD_ROOM_POWS = prove
 (`!L. &10 pow 8 <= L
       ==> &10 pow 23 * L <= L pow 4 / &10 /\
           &10 pow 15 * L pow 2 <= L pow 4 / &10`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(&10 pow 8) pow 3 <= L pow 3 /\ (&10 pow 8) pow 2 <= L pow 2`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  SIMP_TAC[REAL_LE_RDIV_EQ; REAL_ARITH `&0 < &10`] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `L pow 4 = L * L pow 3` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_POW_ADD; ARITH_RULE `4 = 1 + 3`; REAL_POW_1];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_ARITH `(a * L) * b = L * (a * b)`] THEN
    ASM_SMT_TAC[REAL_LE_LMUL];
    SUBGOAL_THEN `L pow 4 = L pow 2 * L pow 2` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_POW_ADD; ARITH]; ALL_TAC] THEN
    REWRITE_TAC[REAL_ARITH `(a * M) * b = M * (a * b)`] THEN
    ASM_SMT_TAC[REAL_LE_LMUL]]);;

let RH_RESONANCE_BUILD_ROOM_LOG = prove
 (`!q p. rh_resonance_params q p /\ rh_resonance_build_room p
         ==> log(rh_resonance_params_b p) <= rh_resonance_build_step p /\
             &1000 * log(rh_resonance_params_b p) <= rh_resonance_build_step p
               /\
             log(&2) <= rh_resonance_build_step p /\
             &10000 * log(rh_resonance_params_w p) pow 2 <=
             rh_resonance_build_step p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_resonance_build_room] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_BUILD_LOG_B) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_BUILD_ROOM_POWS) THEN
  REWRITE_TAC[rh_resonance_build_step] THEN
  SUBGOAL_THEN `&1000 * log(rh_resonance_params_b p) <=
                log(rh_resonance_params_b p) pow 4 / &10` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    TRANS_TAC REAL_LE_TRANS `log(rh_resonance_params_b p)` THEN
    ASM_SMT_TAC[LOG_MONO_LE_IMP];
    ASM_SIMP_TAC[rh_resonance_params_w; LOG_POW] THEN
    ASM_SMT_TAC[]]);;

let RH_RESONANCE_BUILD_ROOM_BINS = prove
 (`!q p. rh_resonance_params q p /\ rh_resonance_build_room p
         ==> &(CARD (rh_resonance_params_bin p)) <=
             exp(rh_resonance_build_step p)`,
  ASM_SMT_TAC[RH_RESONANCE_BUILD_LOG_B; REAL_LE_TRANS;
    RH_RESONANCE_PARAMS_CARD_BIN_LE; REAL_EXP_N; REAL_EXP_MONO_LE;
    rh_resonance_build_room; RH_RESONANCE_BUILD_ROOM_POWS;
    rh_resonance_build_step]);;

let RH_RESONANCE_BUILD_ROOM_FITS = prove
 (`!q p d. rh_resonance_params q p /\ rh_resonance_build_room p /\
           d <= 10 * rh_resonance_params_k p
           ==> &d * rh_resonance_build_step p <= rh_resonance_params_b p pow 4`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_BUILD_LOG_B) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_GEOMETRY_TACTIC_BOUNDS)
    THEN
  ABBREV_TAC `L = log(rh_resonance_params_b p)` THEN
  ABBREV_TAC `B = rh_resonance_params_b p` THEN
  SUBGOAL_THEN `L pow 4 <= &256 * B` ASSUME_TAC THENL
   [SUBGOAL_THEN `B = exp(L / &4) pow 4` SUBST1_TAC THENL
     [ASM_SMT_TAC[REAL_EXP_N];
      ALL_TAC] THEN
    SUBGOAL_THEN `L pow 4 = &256 * (L / &4) pow 4` SUBST1_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    ASM_SMT_TAC[REAL_LE_LMUL; REAL_POW_LE2; REAL_EXP_LE_X];
    ALL_TAC] THEN
  SUBGOAL_THEN `&256 * B <= B pow 3` ASSUME_TAC THENL
   [SUBGOAL_THEN `B pow 3 = (B * B) * B` SUBST1_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `&16 * &16` THEN CONJ_TAC THENL
       [CONV_TAC REAL_RAT_REDUCE_CONV;
        MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[rh_resonance_build_step] THEN
  TRANS_TAC REAL_LE_TRANS `&(rh_resonance_params_k p) * L pow 4` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[real_div; REAL_MUL_AC; REAL_LE_RMUL; REAL_POW_LE];
    TRANS_TAC REAL_LE_TRANS `B * B pow 3` THEN ASM_SMT_TAC[REAL_LE_MUL2;
      REAL_POW_LE]]);;

let RH_RESONANCE_BUILD_PAIR_OPS = prove
 (`(!x y:int#int. ring_add (prod_ring integer_ring integer_ring) x y =
                  (FST x + FST y,SND x + SND y)) /\
   (!x y:int#int. ring_sub (prod_ring integer_ring integer_ring) x y =
                  (FST x - FST y,SND x - SND y)) /\
   (!x y:int#int. ring_mul (prod_ring integer_ring integer_ring) x y =
                  (FST x * FST y,SND x * SND y)) /\
   ring_carrier (prod_ring integer_ring integer_ring) = (:int#int)`,
  REWRITE_TAC[FORALL_PAIR_THM; ring_sub; PROD_RING; INTEGER_RING; CROSS_UNIV;
    PAIR_EQ] THEN INT_ARITH_TAC);;

let RH_RESONANCE_BUILD_PAIR_SUM = prove
 (`!(f:K->int#int) s.
        FINITE s
        ==> ring_sum (prod_ring integer_ring integer_ring) s f =
            (isum s (\i. FST (f i)),isum s (\i. SND (f i)))`,
  ASM_SMT_TAC[RING_SUM_PROD_RING; RH_RESONANCE_BUILD_PAIR_OPS; INTEGER_RING_SUM;
    o_DEF]);;

let RH_RESONANCE_BUILD_FEE_NONNEG = prove
 (`!q p n. rh_resonance_params q p
           ==> &0 <= rh_resonance_build_fee p n /\
               &0 <= rh_resonance_build_fan_fee p n`,
  ASM_SMT_TAC[RH_RESONANCE_BUILD_LOG_B; rh_resonance_build_fee;
    rh_resonance_build_fan_fee; rh_resonance_params_w; REAL_LE_MUL; REAL_LE_DIV;
      REAL_POW_LE]);;

let RH_RESONANCE_BUILD_FEE_BRANCH = prove
 (`!q p n. rh_resonance_params q p
           ==> &(CARD (rh_resonance_params_bin p)) *
               &(CARD (rh_resonance_params_bin p)) *
               rh_resonance_build_fan_fee p n <=
               rh_resonance_build_fee p n -
               (rh_resonance_build_fan_fee p n +
                rh_resonance_build_fan_fee p n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_BUILD_LOG_B) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_RESONANCE_PARAMS_CARD_BIN_LE) THEN
  ABBREV_TAC `c = &(CARD (rh_resonance_params_bin p))` THEN
  ABBREV_TAC `B = rh_resonance_params_b p` THEN
  ASM_REWRITE_TAC[rh_resonance_build_fee; rh_resonance_build_fan_fee;
    rh_resonance_params_w] THEN
  SUBGOAL_THEN `&0 <= c` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN REWRITE_TAC[REAL_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `(c * c + &2) * inv(B pow 5000) <= inv(B pow 160)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `c * c + &2 <= B pow 763` ASSUME_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `&3 * B pow 762` THEN CONJ_TAC THENL
       [SUBGOAL_THEN `c * c <= B pow 762 /\ &1 <= B pow 762` MP_TAC THENL
         [CONJ_TAC THENL
           [REWRITE_TAC[ARITH_RULE `762 = 381 + 381`; REAL_POW_ADD] THEN
            MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[];
            MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REAL_ARITH_TAC];
          REAL_ARITH_TAC];
        REWRITE_TAC[ARITH_RULE `763 = 1 + 762`; REAL_POW_ADD; REAL_POW_1] THEN
        ASM_SMT_TAC[REAL_LE_RMUL; REAL_POW_LE]];
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `B pow 763 * inv(B pow 5000)` THEN CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_LE_RMUL; REAL_LE_INV_EQ; REAL_POW_LE];
      ALL_TAC] THEN
    SUBGOAL_THEN `B pow 763 * inv(B pow 5000) = inv(B pow 4237)` SUBST1_TAC
      THENL
     [ASM_SIMP_TAC[ARITH_RULE `5000 = 763 + 4237`; REAL_POW_ADD; REAL_INV_MUL;
        REAL_MUL_ASSOC; REAL_MUL_RINV; REAL_POW_LT; REAL_LT_IMP_NZ; REAL_MUL_LID];
      MATCH_MP_TAC REAL_LE_INV2 THEN ASM_SIMP_TAC[REAL_POW_LT] THEN
      MATCH_MP_TAC REAL_POW_MONO THEN CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC; ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&n * &2) * ((c * c + &2) * inv(B pow 5000)) <=
                (&n * &2) * inv(B pow 160)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REAL_ARITH_TAC);;

let RH_RESONANCE_BUILD_FEE_TOTAL = prove
 (`!q p n. rh_resonance_params q p
           ==> &(rh_resonance_params_k p) * (&3 * rh_resonance_build_fee p n) <=
               &n / rh_resonance_params_b p pow 120`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_BUILD_LOG_B) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_GEOMETRY_TACTIC_BOUNDS)
    THEN
  ABBREV_TAC `B = rh_resonance_params_b p` THEN
  ABBREV_TAC `k = &(rh_resonance_params_k p)` THEN
  ASM_REWRITE_TAC[rh_resonance_build_fee] THEN
  SUBGOAL_THEN `&6 * k * inv(B pow 160) <= inv(B pow 120)` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `B pow 40 * inv(B pow 160)` THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      CONJ_TAC THENL
       [TRANS_TAC REAL_LE_TRANS `&6 * B` THEN CONJ_TAC THENL
         [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        REWRITE_TAC[ARITH_RULE `40 = 1 + 39`; REAL_POW_ADD; REAL_POW_1] THEN
        GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
         [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        TRANS_TAC REAL_LE_TRANS `B pow 1` THEN CONJ_TAC THENL
         [REWRITE_TAC[REAL_POW_1] THEN ASM_REAL_ARITH_TAC;
          MATCH_MP_TAC REAL_POW_MONO THEN CONJ_TAC THENL
           [ASM_REAL_ARITH_TAC; ARITH_TAC]];
        ASM_SMT_TAC[REAL_LE_INV_EQ; REAL_POW_LE]];
      ASM_SIMP_TAC[ARITH_RULE `160 = 40 + 120`; REAL_POW_ADD; REAL_INV_MUL;
        REAL_MUL_ASSOC; REAL_MUL_RINV; REAL_POW_LT; REAL_LT_IMP_NZ; REAL_MUL_LID;
        REAL_LE_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&n * (&6 * k * inv(B pow 160)) <= &n * inv(B pow 120)` MP_TAC
  THENL [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_POS]; ALL_TAC] THEN
  REWRITE_TAC[real_div; REAL_MUL_LID] THEN REAL_ARITH_TAC);;

let RH_RESONANCE_BUILD_ALLOWANCE = prove
 (`!q p. rh_resonance_params q p
         ==> (!d. &0 <= rh_resonance_build_allowance p d) /\
             (!d d'. d <= d'
                     ==> rh_resonance_build_allowance p d <=
                         rh_resonance_build_allowance p d') /\
             (!d. rh_resonance_build_allowance p (d + 1) =
                  rh_resonance_build_allowance p d + rh_resonance_build_step p)
                    /\
             (!d d'. rh_resonance_build_allowance p (d + d') =
                     rh_resonance_build_allowance p d +
                     rh_resonance_build_allowance p d')`,
  ASM_SMT_TAC[RH_RESONANCE_BUILD_STEP_NONNEG; rh_resonance_build_allowance;
    REAL_LE_MUL; REAL_LE_RMUL]);;

let RH_RESONANCE_BUILD_WIDTH_MONO = prove
 (`!q p n Es x a b.
        rh_resonance_params q p /\ rh_resonance_build_width p n Es x a /\ a <= b
        ==> rh_resonance_build_width p n Es x b`,
  ASM_SMT_TAC[rh_resonance_build_width; rh_resonance_narrow; RH_WIDTH_LE_MONO;
    RH_RESONANCE_BUILD_ALLOWANCE]);;

let RH_RESONANCE_BUILD_WIDTH_START = prove
 (`!q p n Es x.
        rh_resonance_params q p /\ rh_resonance_build_room p /\
        rh_resonance_narrow n Es x (log(rh_resonance_params_b p))
        ==> rh_resonance_build_width p n Es x 1`,
  REWRITE_TAC[rh_resonance_build_width; rh_resonance_narrow] THEN
  ASM_SMT_TAC[rh_resonance_build_allowance; RH_RESONANCE_BUILD_ROOM_LOG;
    RH_WIDTH_LE_MONO]);;

let RH_RESONANCE_BUILD_WIDTH_FINISH = prove
 (`!p n Es x.
        rh_resonance_build_width p n Es x (10 * rh_resonance_params_k p)
        ==> rh_resonance_narrow n Es x
              (&(rh_resonance_params_k p) * log(rh_resonance_params_b p) pow
                4)`,
  ASM_SMT_TAC[rh_resonance_build_width; rh_resonance_build_allowance;
    rh_resonance_build_step; REAL_OF_NUM_MUL]);;

let RH_RESONANCE_BUILD_WIDTH_SCRAMBLE = prove
 (`!p n Es x a (pm:idx->num->num).
        rh_resonance_build_width p n Es x a /\
        (!e. e IN Es ==> pm e permutes {j | j < n})
        ==> rh_resonance_build_width p n Es (rh_resonance_scramble pm x) a`,
  ASM_SIMP_TAC[rh_resonance_build_width; rh_resonance_narrow;
    rh_resonance_scramble; RH_RESONANCE_BUILD_INVERSE_LANE]);;

let RH_RESONANCE_BUILD_WIDTH_SUB = prove
 (`!q p n Es x y a.
        rh_resonance_params q p /\ rh_resonance_build_room p /\
        rh_resonance_build_width p n Es x a /\ rh_resonance_build_width p n Es y
          a
        ==> rh_resonance_build_width p n Es
              (\i e. ring_sub (prod_ring integer_ring integer_ring) (x i e) (y i
                e))
              (a + 1)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_resonance_build_width; rh_resonance_narrow;
              RH_RESONANCE_BUILD_PAIR_OPS] THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `e:idx`])) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RH_WIDTH_LE_MONO THEN
  EXISTS_TAC `rh_resonance_build_allowance p a + log(&2)` THEN
  ASM_SMT_TAC[RH_WIDTH_LE_SUB_SAME; RH_RESONANCE_BUILD_ALLOWANCE;
    RH_RESONANCE_BUILD_ROOM_LOG]);;

let RH_RESONANCE_BUILD_WIDTH_MUL = prove
 (`!q p n Es x y a b.
        rh_resonance_params q p /\
        rh_resonance_build_width p n Es x a /\ rh_resonance_build_width p n Es y
          b
        ==> rh_resonance_build_width p n Es
              (\i e. ring_mul (prod_ring integer_ring integer_ring) (x i e) (y i
                e))
              (a + b)`,
  ASM_SMT_TAC[rh_resonance_build_width; rh_resonance_narrow;
    RH_RESONANCE_BUILD_PAIR_OPS; RH_RESONANCE_BUILD_ALLOWANCE; RH_WIDTH_LE_MUL]);;

let RH_RESONANCE_BUILD_WIDTH_SUM = prove
 (`!q p n Es (s:K->bool) f a.
        rh_resonance_params q p /\ FINITE s /\
        (!k. k IN s ==> rh_resonance_build_width p n Es (f k) a) /\
        &(CARD s) <= exp(rh_resonance_build_step p)
        ==> rh_resonance_build_width p n Es
              (\i e. ring_sum (prod_ring integer_ring integer_ring) s
                       (\k. f k i e))
              (a + 1)`,
  ASM_SMT_TAC[rh_resonance_build_width; rh_resonance_narrow;
    RH_RESONANCE_BUILD_PAIR_SUM; RH_RESONANCE_BUILD_ALLOWANCE;
    RH_WIDTH_LE_SUM_OF_CARD]);;

let RH_RESONANCE_BUILD_FAN = prove
 (`!q p (kty:K->bool) (lty:L->bool).
        rh_resonance_params q p /\ rh_resonance_build_room p /\
        rh_fan_splitting (rh_resonance_params_w p) kty lty
        ==> ?walls:rh_fan_bin->real^2->bool.
              rh_resonance_walls p walls /\ (!n (S:(real^2)view)
                (U:real^2->bool) (x:num->idx->int#int) d. rh_birth_state S /\
                rh_cell U /\ rh_resonance_held S U n x /\
                rh_resonance_build_width p n (rh_view_carrier S) x d /\ d <= 10
                * rh_resonance_params_k p ==> rh_birth_can S
                (rh_resonance_build_fan_fee p n) (\(Tv:(real^2)view)
                (f:idx->idx) (y:idx->rh_fan_bin->num->int#int). (!a e. a < n /\
                e IN rh_view_carrier Tv ==> ring_sum (prod_ring integer_ring
                integer_ring) (rh_resonance_params_bin p) (\i. y e i a) = x a (f
                e)) /\ (!i. i IN rh_resonance_params_bin p ==> rh_resonance_held
                Tv (rh_cell_sup U (walls i)) n (\a e. y e i a)) /\ (!i. i IN
                rh_resonance_params_bin p ==> rh_resonance_build_width p n
                (rh_view_carrier Tv) (\a e. y e i a) (d + 1))) kty lty)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_BUILD_LOG_B) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`rh_resonance_params_count p`;
    `rh_resonance_params_fan_x`; `rh_resonance_params_fan_y`;
    `rh_resonance_params_fan_cut p`] o CONJUNCT1 o
    GEN_REWRITE_RULE I [rh_fan_splitting]) THEN
  REWRITE_TAC[RH_RESONANCE_PARAMS_FAN] THEN ANTS_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `&(CARD (rh_resonance_params_bin p))` THEN
    ASM_SMT_TAC[RH_RESONANCE_PARAMS_CARD_BIN; REAL_LE_TRANS;
      RH_RESONANCE_PARAMS_CARD_BIN_LE; rh_resonance_params_w; REAL_POW_MONO];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `wall:rh_fan_bin->real^2->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "split")))) THEN
  EXISTS_TAC `wall:rh_fan_bin->real^2->bool` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[rh_resonance_walls; rh_resonance_params_bin_wall;
     rh_resonance_params_bin_sector; rh_resonance_params_bin];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= (rh_resonance_build_allowance p d) /\
    (rh_resonance_build_allowance p d) <= (rh_resonance_params_w p)`
    STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_BUILD_ALLOWANCE; rh_resonance_build_allowance;
     REAL_LE_TRANS; RH_RESONANCE_BUILD_ROOM_FITS; rh_resonance_params_w;
     REAL_POW_MONO];
    ALL_TAC] THEN
  USE_THEN "split" (fun th -> MP_TAC(MATCH_MP RH_RESONANCE_BUILD_LANES (CONJ
    (GEN `j:num` (SPECL [`S:(real^2)view`; `U:real^2->bool`;
       `\e:idx. FST ((x:num->idx->int#int) j e)`;
       `rh_resonance_build_allowance p d`] th))
    (GEN `j:num` (SPECL [`S:(real^2)view`; `U:real^2->bool`;
       `\e:idx. SND ((x:num->idx->int#int) j e)`;
       `rh_resonance_build_allowance p d`] th))))) THEN
  DISCH_THEN(MP_TAC o SPEC `n:num`) THEN ANTS_TAC THENL
   [ASM_SMT_TAC[rh_resonance_build_width; rh_resonance_narrow;
      rh_resonance_held; RH_VIEW_HOLDS_ON_MAP];
    ALL_TAC] THEN
  REWRITE_TAC[rh_resonance_build_fan_fee] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] RH_BIRTH_CAN_MAP))
    THEN
  EXISTS_TAC `(\(t:idx) (z:num->(rh_fan_bin->int)#(rh_fan_bin->int))
    (i:rh_fan_bin) (a:num). (FST (z a) i,SND (z a) i))` THEN
  MAP_EVERY X_GEN_TAC [`Tv:(real^2)view`; `f:idx->idx`;
    `z:idx->num->(rh_fan_bin->int)#(rh_fan_bin->int)`] THEN
  REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM rh_resonance_params_bin]) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_RESONANCE_BUILD_PAIR_SUM; RH_RESONANCE_PARAMS_CARD_BIN];
    ASM_SIMP_TAC[rh_resonance_held; RH_VIEW_HOLDS_ON_PAIR];
    ASM_SMT_TAC[rh_resonance_build_width; rh_resonance_narrow;
      RH_WIDTH_LE_MONO; RH_RESONANCE_BUILD_ALLOWANCE; RH_RESONANCE_BUILD_ROOM_LOG;
        LIB_RLOG_POS; rh_resonance_params_w; REAL_POW_LT]]);;

let RH_RESONANCE_BUILD_GAP = prove
 (`!q p (kty:K->bool) (lty:L->bool).
        rh_resonance_params q p /\ rh_resonance_build_room p /\
        rh_fan_splitting (rh_resonance_params_b p) kty lty
        ==> (!n (S:(real^2)view) (x:num->idx->int#int) d. rh_birth_state S /\
          rh_resonance_held S (rh_resonance_params_kcom p) n x /\
          rh_resonance_build_width p n (rh_view_carrier S) x d /\ d <= 10 *
          rh_resonance_params_k p ==> rh_birth_can S (rh_resonance_build_fee p
          n) (\(Tv:(real^2)view) (f:idx->idx)
          (y:idx->(num->int#int)#(num->int#int)). rh_resonance_gap (prod_ring
          integer_ring integer_ring) p Tv n (\a e. x a (f e)) (\a e. FST (y e)
          a) (\a e. SND (y e) a) /\ rh_resonance_build_width p n
          (rh_view_carrier Tv) (\a e. FST (y e) a) (d + 1) /\
          rh_resonance_build_width p n (rh_view_carrier Tv) (\a e. SND (y e) a)
          (d + 1)) kty lty)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_BUILD_LOG_B) THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [rh_fan_splitting]) THEN
  REWRITE_TAC[rh_fan_binary] THEN DISCH_THEN(LABEL_TAC "split") THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= (rh_resonance_build_allowance p d) /\
    (rh_resonance_build_allowance p d) <= rh_resonance_params_b p pow 4`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_BUILD_ALLOWANCE; rh_resonance_build_allowance;
     RH_RESONANCE_BUILD_ROOM_FITS];
    ALL_TAC] THEN
  USE_THEN "split" (fun th -> MP_TAC(MATCH_MP RH_RESONANCE_BUILD_LANES (CONJ
    (GEN `j:num` (SPECL [`S:(real^2)view`; `rh_resonance_params_kcom p`;
       `\e:idx. FST ((x:num->idx->int#int) j e)`;
       `rh_resonance_build_allowance p d`] th))
    (GEN `j:num` (SPECL [`S:(real^2)view`; `rh_resonance_params_kcom p`;
       `\e:idx. SND ((x:num->idx->int#int) j e)`;
       `rh_resonance_build_allowance p d`] th))))) THEN
  DISCH_THEN(MP_TAC o SPEC `n:num`) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[RH_RESONANCE_PARAMS_CELLS] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[rh_resonance_build_width; rh_resonance_narrow;
                                rh_resonance_held]) THEN
    ASM_SIMP_TAC[RH_VIEW_HOLDS_ON_MAP; ETA_AX];
    ALL_TAC] THEN
  REWRITE_TAC[rh_resonance_build_fee] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] RH_BIRTH_CAN_MAP))
    THEN
  EXISTS_TAC `(\(t:idx) (z:num->(int#int)#(int#int)). ((\a. FST (FST (z a)),FST
    (SND (z a))),(\a. SND (FST (z a)),SND (SND (z a)))))` THEN
  MAP_EVERY X_GEN_TAC [`Tv:(real^2)view`; `f:idx->idx`;
    `z:idx->num->(int#int)#(int#int)`] THEN
  REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[rh_resonance_gap; rh_resonance_held; RH_RESONANCE_BUILD_PAIR_OPS;
              IN_UNIV; rh_resonance_params_kup; rh_resonance_params_kdown;
              rh_resonance_params_up_tip; rh_resonance_params_down_tip;
              rh_resonance_build_width; rh_resonance_narrow] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[RH_VIEW_HOLDS_ON_PAIR];
    ASM_SIMP_TAC[RH_VIEW_HOLDS_ON_PAIR];
    ASM_SMT_TAC[RH_WIDTH_LE_MONO; RH_RESONANCE_BUILD_ALLOWANCE;
      RH_RESONANCE_BUILD_ROOM_LOG; LIB_RLOG_POS];
    ASM_SMT_TAC[RH_WIDTH_LE_MONO; RH_RESONANCE_BUILD_ALLOWANCE;
      RH_RESONANCE_BUILD_ROOM_LOG; LIB_RLOG_POS]]);;

let RH_RESONANCE_BUILD_BRANCH = prove
 (`!q p (kty:K->bool) (lty:L->bool) (walls:rh_fan_bin->real^2->bool) n
    (S:(real^2)view) (X:num->idx->int#int) (Y:num->idx->int#int)
    (U:real^2->bool) d.
        rh_resonance_params q p /\ rh_resonance_build_room p /\ (!n
          (S:(real^2)view) (U:real^2->bool) (x:num->idx->int#int) d.
          rh_birth_state S /\ rh_cell U /\ rh_resonance_held S U n x /\
          rh_resonance_build_width p n (rh_view_carrier S) x d /\ d <= 10 *
          rh_resonance_params_k p ==> rh_birth_can S (rh_resonance_build_fan_fee
          p n) (\(Tv:(real^2)view) (f:idx->idx)
          (y:idx->rh_fan_bin->num->int#int). (!a e. a < n /\ e IN
          rh_view_carrier Tv ==> ring_sum (prod_ring integer_ring integer_ring)
          (rh_resonance_params_bin p) (\i. y e i a) = x a (f e)) /\ (!i. i IN
          rh_resonance_params_bin p ==> rh_resonance_held Tv (rh_cell_sup U
          (walls i)) n (\a e. y e i a)) /\ (!i. i IN rh_resonance_params_bin p
          ==> rh_resonance_build_width p n (rh_view_carrier Tv) (\a e. y e i a)
          (d + 1))) kty lty) /\
        d < rh_resonance_params_k p /\
        rh_birth_state S /\ rh_cell U /\ rh_resonance_params_kcom p SUBSET U /\
        rh_resonance_held S U n X /\
        rh_resonance_held S (rh_resonance_params_kup p) n Y /\
        rh_resonance_build_width p n (rh_view_carrier S) X 2 /\
        rh_resonance_build_width p n (rh_view_carrier S) Y (10 * d)
        ==> rh_birth_can S (rh_resonance_build_fee p n) (\(Tv:(real^2)view)
          (f:idx->idx) (z:idx->num->int#int). rh_resonance_build_width p n
          (rh_view_carrier Tv) (\a e. z e a) (10 * d + 8) /\ ?b.
          rh_resonance_branch_valid (prod_ring integer_ring integer_ring) p Tv n
          b walls U (\a e. X a (f e)) (\a e. Y a (f e)) /\ (!a e. a < n /\ e IN
          rh_view_carrier Tv ==> rh_resonance_branch_out (prod_ring integer_ring
          integer_ring) p b (d + 1) a e = z e a) /\ rh_resonance_branch_narrow p
          n (rh_view_carrier Tv) b (rh_resonance_build_target p)) kty lty`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`n:num`; `S:(real^2)view`;
    `rh_resonance_params_kup p`; `Y:num->idx->int#int`; `10 * d`]) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[RH_RESONANCE_PARAMS_CELLS]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`n:num`; `S:(real^2)view`; `U:real^2->bool`;
    `X:num->idx->int#int`; `2`]) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[IMP_IMP] THEN DISCH_THEN(MP_TAC o MATCH_MP RH_BIRTH_CAN_PROD) THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    RH_BIRTH_CAN_THEN_DO)) THEN
  MAP_EVERY X_GEN_TAC [`Tv:(real^2)view`; `f:idx->idx`;
    `xy:idx->(rh_fan_bin->num->int#int)#(rh_fan_bin->num->int#int)`] THEN
  DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`Tv:(real^2)view`; `I:idx->idx`]) THEN
  REWRITE_TAC[I_O_ID; RH_BIRTH_HOM_ID] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`Tv:(real^2)view`;
    `rh_resonance_params_bin p CROSS rh_resonance_params_bin p`;
    `\ij:rh_fan_bin#rh_fan_bin. rh_resonance_build_fan_fee p n`;
    `\ij:rh_fan_bin#rh_fan_bin. (\(Tv:(real^2)view) (f:idx->idx)
      (y:idx->rh_fan_bin->num->int#int). (!a e. a < n /\ e IN rh_view_carrier Tv
      ==> ring_sum (prod_ring integer_ring integer_ring)
      (rh_resonance_params_bin p) (\i. y e i a) = (\a e. ring_mul (prod_ring
      integer_ring integer_ring) (FST
      ((xy:idx->(rh_fan_bin->num->int#int)#(rh_fan_bin->num->int#int)) e) (FST
      (ij:rh_fan_bin#rh_fan_bin)) a) (SND (xy e) (SND ij) a)) a (f e)) /\ (!i. i
      IN rh_resonance_params_bin p ==> rh_resonance_held Tv (rh_cell_sup
      (rh_resonance_params_kcom p) (walls i)) n (\a e. y e i a)) /\ (!i. i IN
      rh_resonance_params_bin p ==> rh_resonance_build_width p n
      (rh_view_carrier Tv) (\a e. y e i a) ((10 * d + 4) + 1)))`;
    `kty:K->bool`; `lty:L->bool`] RH_BIRTH_CAN_PI) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [SIMP_TAC[FINITE_CROSS; RH_RESONANCE_PARAMS_CARD_BIN]; ALL_TAC] THEN
    X_GEN_TAC `ij:rh_fan_bin#rh_fan_bin` THEN DISCH_TAC THEN
    SUBGOAL_THEN `FST (ij:rh_fan_bin#rh_fan_bin) IN rh_resonance_params_bin p /\
                  SND ij IN rh_resonance_params_bin p` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_CROSS]; ALL_TAC] THEN
    CONV_TAC(RATOR_CONV(RATOR_CONV(RAND_CONV BETA_CONV))) THEN
    CONV_TAC(RATOR_CONV(RATOR_CONV(RATOR_CONV(RAND_CONV BETA_CONV)))) THEN
    FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[RH_RESONANCE_PARAMS_CELLS] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RH_RESONANCE_HELD_MUL THEN
      ASM_SMT_TAC[RH_RESONANCE_HELD_MONO; RH_CELL_LE_SUP;
        RH_RESONANCE_PARAMS_KCOM_LE_KUP];
      MATCH_MP_TAC RH_RESONANCE_BUILD_WIDTH_MONO THEN
      MAP_EVERY EXISTS_TAC [`q:num`; `(2 + 1) + (10 * d + 1)`] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[RH_RESONANCE_BUILD_WIDTH_MUL];
        ARITH_TAC];
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] RH_BIRTH_CAN_MONO)) THEN
  DISCH_THEN(MP_TAC o SPEC `rh_resonance_build_fee p n -
    (rh_resonance_build_fan_fee p n + rh_resonance_build_fan_fee p n)`) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[SUM_CONST; FINITE_CROSS; RH_RESONANCE_PARAMS_CARD_BIN; CARD_CROSS;
     REAL_OF_NUM_MUL; REAL_MUL_ASSOC; RH_RESONANCE_BUILD_FEE_BRANCH];
    ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] RH_BIRTH_CAN_MAP))
    THEN
  EXISTS_TAC `(\(t:idx) (w:rh_fan_bin#rh_fan_bin->rh_fan_bin->num->int#int)
    (a:num). ring_sum (prod_ring integer_ring integer_ring)
    (rh_resonance_params_bin p) (\i. ring_sum (prod_ring integer_ring
    integer_ring) (rh_resonance_params_bin p) (\j. ring_sum (prod_ring
    integer_ring integer_ring) (rh_resonance_retained p (d + 1) i j) (\l. w
    (i,j) l a))))` THEN
  MAP_EVERY X_GEN_TAC [`Tp:(real^2)view`; `g:idx->idx`;
    `w:idx->rh_fan_bin#rh_fan_bin->rh_fan_bin->num->int#int`] THEN
  DISCH_TAC THEN DISCH_TAC THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP (MATCH_MP
    (SPECL [`Tp:(real^2)view`; `g:idx->idx`] th)
    (ASSUME `rh_birth_state (Tp:(real^2)view)`))
    (ASSUME `rh_birth_hom (Tv:(real^2)view) Tp g`))) THEN
  REWRITE_TAC[o_THM] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FORALL_PAIR_THM; IN_CROSS; FST; SND]) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_RESONANCE_BUILD_WIDTH_MONO THEN
    MAP_EVERY EXISTS_TAC [`q:num`; `((((10 * d + 4) + 1) + 1) + 1) + 1`] THEN
    ASM_SIMP_TAC[] THEN
    CONJ_TAC THENL [ALL_TAC; ARITH_TAC] THEN
    MATCH_MP_TAC RH_RESONANCE_BUILD_WIDTH_SUM THEN EXISTS_TAC `q:num` THEN
    ASM_SIMP_TAC[RH_RESONANCE_BUILD_ROOM_BINS; RH_RESONANCE_PARAMS_CARD_BIN] THEN
    X_GEN_TAC `i:rh_fan_bin` THEN DISCH_TAC THEN
    MATCH_MP_TAC RH_RESONANCE_BUILD_WIDTH_SUM THEN EXISTS_TAC `q:num` THEN
    ASM_SIMP_TAC[RH_RESONANCE_BUILD_ROOM_BINS; RH_RESONANCE_PARAMS_CARD_BIN] THEN
    X_GEN_TAC `j:rh_fan_bin` THEN DISCH_TAC THEN
    MATCH_MP_TAC RH_RESONANCE_BUILD_WIDTH_SUM THEN EXISTS_TAC `q:num` THEN
    ASM_SMT_TAC[RH_RESONANCE_RETAINED_FINITE; CARD_SUBSET;
      RH_RESONANCE_BUILD_ROOM_BINS; RH_RESONANCE_PARAMS_CARD_BIN];
    ALL_TAC] THEN
  EXISTS_TAC `rh_resonance_branch_mk
    (\i a e. FST
      ((xy:idx->(rh_fan_bin->num->int#int)#(rh_fan_bin->num->int#int))
      ((g:idx->idx) e)) i a)
    (\j a e. SND
      ((xy:idx->(rh_fan_bin->num->int#int)#(rh_fan_bin->num->int#int)) (g e)) j
      a)
    (\i j l a e. (w:idx->rh_fan_bin#rh_fan_bin->rh_fan_bin->num->int#int) e
      (i,j) l a)` THEN
  ASM_SIMP_TAC[rh_resonance_branch_valid; rh_resonance_branch_typed;
    rh_resonance_branch_x; rh_resonance_branch_y; rh_resonance_branch_w;
    rh_resonance_branch_out; rh_resonance_branch_narrow; IN_UNIV;
    CONJUNCT2(CONJUNCT2(CONJUNCT2 RH_RESONANCE_BUILD_PAIR_OPS));
    rh_resonance_build_target] THEN CONJ_TAC THEN
  X_GEN_TAC `i:rh_fan_bin` THEN DISCH_TAC THEN
  MATCH_MP_TAC RH_RESONANCE_BUILD_WIDTH_FINISH THEN
  MATCH_MP_TAC RH_RESONANCE_BUILD_WIDTH_MONO THEN
  EXISTS_TAC `q:num` THENL
   [EXISTS_TAC `2 + 1`; EXISTS_TAC `10 * d + 1`] THEN
  ASM_SMT_TAC[]);;

let RH_RESONANCE_BUILD_GAP_CONGR = prove
 (`!(r:R ring) (p:num#real) (V:(real^2)view) n x x' u a.
        rh_resonance_gap r p V n x u a /\
        (!b e. b < n /\ e IN rh_view_carrier V ==> x' b e = x b e)
        ==> rh_resonance_gap r p V n x' u a`,
  MATCH_ACCEPT_TAC RH_RESONANCE_CIRCUIT_MAP_GAP_CONGR);;

let RH_RESONANCE_BUILD_LATER = prove
 (`!p (S:(real^2)view) (Tv:(real^2)view) n (s:(int#int)rh_resonance_setup) f.
        rh_resonance_setup (prod_ring integer_ring integer_ring) p S n s /\
          rh_birth_hom S Tv f
        ==> rh_resonance_setup (prod_ring integer_ring integer_ring) p Tv n
          (rh_resonance_setup_mk (rh_resonance_setup_walls
          (s:(int#int)rh_resonance_setup)) (\e. rh_resonance_setup_ctrl
          (s:(int#int)rh_resonance_setup) (f e)) (\a e. rh_resonance_setup_y
          (s:(int#int)rh_resonance_setup) a (f e))) /\
            rh_resonance_setup_walls (rh_resonance_setup_mk
              (rh_resonance_setup_walls (s:(int#int)rh_resonance_setup)) (\e.
              rh_resonance_setup_ctrl (s:(int#int)rh_resonance_setup) (f e)) (\a
              e. rh_resonance_setup_y (s:(int#int)rh_resonance_setup) a (f e)))
              = rh_resonance_setup_walls s /\
            (!e. rh_resonance_setup_ctrl (rh_resonance_setup_mk
              (rh_resonance_setup_walls (s:(int#int)rh_resonance_setup)) (\e.
              rh_resonance_setup_ctrl (s:(int#int)rh_resonance_setup) (f e)) (\a
              e. rh_resonance_setup_y (s:(int#int)rh_resonance_setup) a (f e)))
              e =
                 rh_resonance_setup_ctrl s (f e)) /\
            (!a e. rh_resonance_setup_y (rh_resonance_setup_mk
              (rh_resonance_setup_walls (s:(int#int)rh_resonance_setup)) (\e.
              rh_resonance_setup_ctrl (s:(int#int)rh_resonance_setup) (f e)) (\a
              e. rh_resonance_setup_y (s:(int#int)rh_resonance_setup) a (f e)))
              a e =
                   rh_resonance_setup_y s a (f e)) /\
            (!a e. rh_resonance_setup_b (rh_resonance_setup_mk
              (rh_resonance_setup_walls (s:(int#int)rh_resonance_setup)) (\e.
              rh_resonance_setup_ctrl (s:(int#int)rh_resonance_setup) (f e)) (\a
              e. rh_resonance_setup_y (s:(int#int)rh_resonance_setup) a (f e)))
              a e =
                   rh_resonance_setup_b s a (f e))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[rh_resonance_setup_walls; rh_resonance_setup_ctrl;
              rh_resonance_setup_y; rh_resonance_setup_b; rh_resonance_scramble]
                THEN
  SUBGOAL_THEN `rh_view_le (rh_view_comap (rh_view_carrier (Tv:(real^2)view))
                             (S:(real^2)view) f) (rh_view_center Tv)` ASSUME_TAC
                               THENL
   [ASM_SMT_TAC[RH_VIEW_LE_TRANS; RH_VIEW_COMAP_MONO; RH_VIEW_LE_CENTER;
      rh_birth_hom];
    ALL_TAC] THEN
  SUBGOAL_THEN `!e. e IN rh_view_carrier (Tv:(real^2)view)
                    ==> (f:idx->idx) e IN rh_view_carrier (S:(real^2)view)`
  ASSUME_TAC THENL [ASM_MESON_TAC[rh_birth_hom]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [rh_resonance_setup]) THEN
  REWRITE_TAC[rh_resonance_setup; rh_resonance_setup_walls;
              rh_resonance_setup_ctrl; rh_resonance_setup_y;
              rh_resonance_held] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_VIEW_HOLDS_ON_PULL_CENTER];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_VIEW_HOLDS_ON_PULL_CENTER THEN
    EXISTS_TAC `S:(real^2)view` THEN ASM_SIMP_TAC[]]);;

let RH_RESONANCE_BUILD_START = prove
 (`!q p (kty:K->bool) (lty:L->bool) n (S:(real^2)view)
   (s:(int#int)rh_resonance_setup).
        rh_resonance_params q p /\ rh_resonance_build_room p /\ (!n
          (S:(real^2)view) (x:num->idx->int#int) d. rh_birth_state S /\
          rh_resonance_held S (rh_resonance_params_kcom p) n x /\
          rh_resonance_build_width p n (rh_view_carrier S) x d /\ d <= 10 *
          rh_resonance_params_k p ==> rh_birth_can S (rh_resonance_build_fee p
          n) (\(Tv:(real^2)view) (f:idx->idx)
          (y:idx->(num->int#int)#(num->int#int)). rh_resonance_gap (prod_ring
          integer_ring integer_ring) p Tv n (\a e. x a (f e)) (\a e. FST (y e)
          a) (\a e. SND (y e) a) /\ rh_resonance_build_width p n
          (rh_view_carrier Tv) (\a e. FST (y e) a) (d + 1) /\
          rh_resonance_build_width p n (rh_view_carrier Tv) (\a e. SND (y e) a)
          (d + 1)) kty lty) /\
        rh_birth_state S /\ rh_resonance_setup (prod_ring integer_ring
          integer_ring) p S n s /\
        rh_resonance_build_width p n (rh_view_carrier S)
          (rh_resonance_setup_y s) 1
        ==> rh_birth_can (S:(real^2)view) (&1 * (&3 * rh_resonance_build_fee p
          n)) (\(Tv:(real^2)view) (f:idx->idx)
          (av:idx->(num->int#int)#(num->int#int)). rh_resonance_build_width p n
          (rh_view_carrier Tv) (\a e. FST (av e) a) 2 /\
          rh_resonance_build_width p n (rh_view_carrier Tv) (\a e. SND (av e) a)
          (10 * 1) /\ ?u. rh_resonance_run (prod_ring integer_ring integer_ring)
          p Tv n (rh_resonance_setup_mk (rh_resonance_setup_walls
          (s:(int#int)rh_resonance_setup)) (\e. rh_resonance_setup_ctrl
          (s:(int#int)rh_resonance_setup) (f e)) (\a e. rh_resonance_setup_y
          (s:(int#int)rh_resonance_setup) a (f e))) u (\a e. FST (av e) a) 1 (\a
          e. SND (av e) a)) (kty:K->bool) (lty:L->bool)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`n:num`; `S:(real^2)view`;
    `rh_resonance_setup_b (s:(int#int)rh_resonance_setup)`; `1`]) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_SETUP_HELD_B; rh_resonance_setup_b;
     RH_RESONANCE_BUILD_WIDTH_SCRAMBLE; rh_resonance_setup;
     RH_RESONANCE_PARAMS_K_POS];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] RH_BIRTH_CAN_MONO)) THEN
  DISCH_THEN(MP_TAC o SPEC `&1 * (&3 * rh_resonance_build_fee p n)`) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_BUILD_FEE_NONNEG];
    ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] RH_BIRTH_CAN_MAP))
    THEN
  EXISTS_TAC `\(t:idx) (z:(num->int#int)#(num->int#int)). (SND z,FST z)` THEN
  MAP_EVERY X_GEN_TAC [`Tv:(real^2)view`; `f:idx->idx`;
    `y:idx->(num->int#int)#(num->int#int)`] THEN
  REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  MATCH_MP_TAC(TAUT `(a /\ b) /\ c ==> a /\ b /\ c`) THEN CONJ_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RH_RESONANCE_BUILD_WIDTH_MONO THEN
    MAP_EVERY EXISTS_TAC [`q:num`; `1 + 1`] THEN
    ASM_SIMP_TAC[] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `\a e. FST ((y:idx->(num->int#int)#(num->int#int)) e) a` THEN
  ASM_SMT_TAC[RH_RESONANCE_RUN_RULES; RH_RESONANCE_BUILD_GAP_CONGR;
    RH_RESONANCE_BUILD_LATER]);;

let RH_RESONANCE_BUILD_WIDTH_PULL = prove
 (`!p n Es Es' (x:num->idx->int#int) d (f:idx->idx).
        rh_resonance_build_width p n Es x d /\ (!e. e IN Es' ==> f e IN Es)
        ==> rh_resonance_build_width p n Es' (\a e. x a (f e)) d`,
  ASM_SIMP_TAC[rh_resonance_build_width; rh_resonance_narrow]);;

let RH_RESONANCE_BUILD_BIND_ALT = prove
 (`!(S:(real^2)view) e (P:(real^2)view->(idx->idx)->(idx->A)->bool)
    (kty:K->bool) (lty:L->bool).
        rh_birth_can S e P kty lty
        ==> !d budget (Q:(real^2)view->(idx->idx)->(idx->B)->bool).
              e + d <= budget /\
              (!Tv f x. rh_birth_state Tv /\ rh_birth_hom S Tv f /\
                        (!U g. rh_birth_state U /\ rh_birth_hom Tv U g
                               ==> P U (f o g) (x o g))
                        ==> rh_birth_can Tv d (\U g. Q U (f o g)) kty lty)
              ==> rh_birth_can S budget Q kty lty`,
  ASM_SMT_TAC[RH_BIRTH_CAN_BIND]);;

let RH_RESONANCE_BUILD_FORK = prove
 (`!q p (kty:K->bool) (lty:L->bool) n (S:(real^2)view)
   (s:(int#int)rh_resonance_setup) d.
        rh_resonance_params q p /\ rh_resonance_build_room p /\ (!n
          (S:(real^2)view) (U:real^2->bool) (x:num->idx->int#int) d.
          rh_birth_state S /\ rh_cell U /\ rh_resonance_held S U n x /\
          rh_resonance_build_width p n (rh_view_carrier S) x d /\ d <= 10 *
          rh_resonance_params_k p ==> rh_birth_can S (rh_resonance_build_fan_fee
          p n) (\(Tv:(real^2)view) (f:idx->idx)
          (y:idx->rh_fan_bin->num->int#int). (!a e. a < n /\ e IN
          rh_view_carrier Tv ==> ring_sum (prod_ring integer_ring integer_ring)
          (rh_resonance_params_bin p) (\i. y e i a) = x a (f e)) /\ (!i. i IN
          rh_resonance_params_bin p ==> rh_resonance_held Tv (rh_cell_sup U
          (rh_resonance_setup_walls (s:(int#int)rh_resonance_setup) i)) n (\a e.
          y e i a)) /\ (!i. i IN rh_resonance_params_bin p ==>
          rh_resonance_build_width p n (rh_view_carrier Tv) (\a e. y e i a) (d +
          1))) kty lty) /\
        rh_birth_state S /\ rh_resonance_setup (prod_ring integer_ring
          integer_ring) p S n s /\
        rh_resonance_build_width p n (rh_view_carrier S)
          (rh_resonance_setup_y s) 1 /\
        d < rh_resonance_params_k p /\ rh_birth_can (S:(real^2)view) (&d * (&3 *
          rh_resonance_build_fee p n)) (\(Tv:(real^2)view) (f:idx->idx)
          (av:idx->(num->int#int)#(num->int#int)). rh_resonance_build_width p n
          (rh_view_carrier Tv) (\a e. FST (av e) a) 2 /\
          rh_resonance_build_width p n (rh_view_carrier Tv) (\a e. SND (av e) a)
          (10 * d) /\ ?u. rh_resonance_run (prod_ring integer_ring integer_ring)
          p Tv n (rh_resonance_setup_mk (rh_resonance_setup_walls
          (s:(int#int)rh_resonance_setup)) (\e. rh_resonance_setup_ctrl
          (s:(int#int)rh_resonance_setup) (f e)) (\a e. rh_resonance_setup_y
          (s:(int#int)rh_resonance_setup) a (f e))) u (\a e. FST (av e) a) d (\a
          e. SND (av e) a)) (kty:K->bool) (lty:L->bool)
        ==> rh_birth_can (S:(real^2)view) (&d * (&3 * rh_resonance_build_fee p
          n) + &2 * rh_resonance_build_fee p n) (\(Tv:(real^2)view) (f:idx->idx)
          (ar:idx->(num->int#int)#(num->int#int)). rh_resonance_build_width p n
          (rh_view_carrier Tv) (\a e. FST (ar e) a) 2 /\
          rh_resonance_build_width p n (rh_view_carrier Tv) (\a e. SND (ar e) a)
          (10 * d + 9) /\ ?u v b. rh_resonance_run (prod_ring integer_ring
          integer_ring) p Tv n (rh_resonance_setup_mk (rh_resonance_setup_walls
          (s:(int#int)rh_resonance_setup)) (\e. rh_resonance_setup_ctrl
          (s:(int#int)rh_resonance_setup) (f e)) (\a e. rh_resonance_setup_y
          (s:(int#int)rh_resonance_setup) a (f e))) u (\a e. FST (ar e) a) d v
          /\ rh_resonance_fork_valid (prod_ring integer_ring integer_ring) p Tv
          n b (rh_resonance_setup_mk (rh_resonance_setup_walls
          (s:(int#int)rh_resonance_setup)) (\e. rh_resonance_setup_ctrl
          (s:(int#int)rh_resonance_setup) (f e)) (\a e. rh_resonance_setup_y
          (s:(int#int)rh_resonance_setup) a (f e))) (\a e. FST (ar e) a) v /\
          (!a e. a < n /\ e IN rh_view_carrier Tv ==> rh_resonance_fork_raw
          (prod_ring integer_ring integer_ring) p b (rh_resonance_setup_ctrl
          (rh_resonance_setup_mk (rh_resonance_setup_walls
          (s:(int#int)rh_resonance_setup)) (\e. rh_resonance_setup_ctrl
          (s:(int#int)rh_resonance_setup) (f e)) (\a e. rh_resonance_setup_y
          (s:(int#int)rh_resonance_setup) a (f e)))) (d + 1) a e = SND (ar e) a)
          /\ rh_resonance_branch_narrow p n (rh_view_carrier Tv) (FST b)
          (rh_resonance_build_target p) /\ rh_resonance_branch_narrow p n
          (rh_view_carrier Tv) (SND b) (rh_resonance_build_target p))
          (kty:K->bool) (lty:L->bool)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP RH_RESONANCE_BUILD_BIND_ALT) THEN
  EXISTS_TAC `&2 * rh_resonance_build_fee p n` THEN REWRITE_TAC[REAL_LE_REFL]
    THEN
  MAP_EVERY X_GEN_TAC [`Tv:(real^2)view`; `f:idx->idx`;
    `av:idx->(num->int#int)#(num->int#int)`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`Tv:(real^2)view`; `I:idx->idx`]) THEN
  REWRITE_TAC[I_O_ID; RH_BIRTH_HOM_ID] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_BUILD_LATER) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "later") STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!e. e IN rh_view_carrier (Tv:(real^2)view)
                    ==> rh_resonance_setup_ctrl (s:(int#int)rh_resonance_setup)
                      ((f:idx->idx) e)
                          permutes {j | j < n} /\
                        inverse (rh_resonance_setup_ctrl s (f e))
                          permutes {j | j < n}` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_resonance_setup; PERMUTES_INVERSE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `p:num#real`; `kty:K->bool`; `lty:L->bool`;
    `rh_resonance_setup_walls (s:(int#int)rh_resonance_setup)`; `n:num`;
      `Tv:(real^2)view`;
    `\a e. rh_resonance_setup_y (s:(int#int)rh_resonance_setup) a ((f:idx->idx)
      e)`; `(rh_resonance_scramble (\e. inverse (rh_resonance_setup_ctrl
      (s:(int#int)rh_resonance_setup) ((f:idx->idx) e))) (\a e. SND
      ((av:idx->(num->int#int)#(num->int#int)) e) a))`;
    `rh_resonance_params_kin p`; `d:num`] RH_RESONANCE_BUILD_BRANCH) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RH_RESONANCE_PARAMS_CELLS; RH_RESONANCE_PARAMS_KCOM_LE_KIN]
     THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[rh_resonance_setup; rh_resonance_setup_y];
      MATCH_MP_TAC RH_RESONANCE_HELD_SCRAMBLE THEN ASM_SIMP_TAC[] THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[RH_RESONANCE_RUN_HELD];
        USE_THEN "later" (MP_TAC o MATCH_MP RH_RESONANCE_SETUP_HCTRL_INV) THEN
        ASM_REWRITE_TAC[] THEN
        SMT_TAC[RH_VIEW_HOLDS_ON_SUBSET; RH_RESONANCE_PARAMS_KUP_LE_S]];
      MATCH_MP_TAC RH_RESONANCE_BUILD_WIDTH_MONO THEN
      MAP_EVERY EXISTS_TAC [`q:num`; `1`] THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [ALL_TAC; ARITH_TAC] THEN
      MATCH_MP_TAC RH_RESONANCE_BUILD_WIDTH_PULL THEN
      EXISTS_TAC `rh_view_carrier (S:(real^2)view)` THEN
      ASM_REWRITE_TAC[ETA_AX] THEN
      UNDISCH_TAC `rh_birth_hom (S:(real^2)view) Tv f` THEN
      SIMP_TAC[rh_birth_hom];
      MATCH_MP_TAC RH_RESONANCE_BUILD_WIDTH_SCRAMBLE THEN ASM_SIMP_TAC[]];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `p:num#real`; `kty:K->bool`; `lty:L->bool`;
    `rh_resonance_setup_walls (s:(int#int)rh_resonance_setup)`; `n:num`;
      `Tv:(real^2)view`;
    `\a e. FST ((av:idx->(num->int#int)#(num->int#int)) e) a`; `\a e. SND
      ((av:idx->(num->int#int)#(num->int#int)) e) a`;
    `rh_resonance_params_kdown p`; `d:num`] RH_RESONANCE_BUILD_BRANCH) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_PARAMS_CELLS; RH_RESONANCE_PARAMS_KCOM_LE_KDOWN;
     RH_RESONANCE_RUN_INITIAL; rh_resonance_gap; RH_RESONANCE_RUN_HELD];
    DISCH_TAC] THEN
  FIRST_X_ASSUM(fun th2 -> FIRST_X_ASSUM(fun th1 ->
    MP_TAC(MATCH_MP RH_BIRTH_CAN_PROD (CONJ th1 th2)))) THEN
  REWRITE_TAC[REAL_MUL_2] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] RH_BIRTH_CAN_MAP))
    THEN
  EXISTS_TAC `(\(e:idx) (z:(num->int#int)#(num->int#int)). (FST
    ((av:idx->(num->int#int)#(num->int#int)) e), (\a. ring_sub (prod_ring
    integer_ring integer_ring) (FST z (inverse (rh_resonance_setup_ctrl
    (s:(int#int)rh_resonance_setup) ((f:idx->idx) e)) a)) (SND z a))))` THEN
  MAP_EVERY X_GEN_TAC [`Up:(real^2)view`; `g:idx->idx`;
    `z:idx->(num->int#int)#(num->int#int)`] THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `b1:(int#int)rh_resonance_branch` STRIP_ASSUME_TAC))
    (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `b2:(int#int)rh_resonance_branch` STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(MP_TAC o SPECL [`Up:(real^2)view`; `g:idx->idx`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[o_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_TAC `u1:num->idx->int#int`))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[rh_resonance_scramble]) THEN
  SUBGOAL_THEN `!e. e IN rh_view_carrier (Up:(real^2)view)
                    ==> (g:idx->idx) e IN rh_view_carrier (Tv:(real^2)view)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `rh_birth_hom (Tv:(real^2)view) Up g` THEN
    SIMP_TAC[rh_birth_hom];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBST1_TAC(ARITH_RULE `10 * d + 9 = (10 * d + 8) + 1`) THEN
    MATCH_MP_TAC RH_RESONANCE_BUILD_WIDTH_SUB THEN EXISTS_TAC `q:num` THEN
    MP_TAC(ISPECL [`p:num#real`; `n:num`; `rh_view_carrier (Up:(real^2)view)`;
      `\a e. FST ((z:idx->(num->int#int)#(num->int#int)) e) a`; `10 * d + 8`;
      `\e. rh_resonance_setup_ctrl (s:(int#int)rh_resonance_setup) ((f:idx->idx)
        ((g:idx->idx) e))`]
      RH_RESONANCE_BUILD_WIDTH_SCRAMBLE) THEN
    ASM_SIMP_TAC[rh_resonance_scramble];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`u1:num->idx->int#int`;
    `\a e. SND ((av:idx->(num->int#int)#(num->int#int)) ((g:idx->idx) e)) a`;
    `(b1:(int#int)rh_resonance_branch,b2:(int#int)rh_resonance_branch)`] THEN
  ASM_REWRITE_TAC[rh_resonance_fork_valid; rh_resonance_setup_walls;
                  rh_resonance_setup_ctrl; rh_resonance_setup_y;
                  rh_resonance_scramble] THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_resonance_fork_raw; rh_resonance_scramble] THEN
  SUBGOAL_THEN `inverse (rh_resonance_setup_ctrl (s:(int#int)rh_resonance_setup)
    ((f:idx->idx) ((g:idx->idx) e))) a < n`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RH_RESONANCE_BUILD_INVERSE_LANE THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[]]);;

let RH_RESONANCE_BUILD_SPLIT_RAW = prove
 (`!q p (kty:K->bool) (lty:L->bool) n (S:(real^2)view)
   (s:(int#int)rh_resonance_setup) d.
        rh_resonance_params q p /\ rh_resonance_build_room p /\ (!n
          (S:(real^2)view) (x:num->idx->int#int) d. rh_birth_state S /\
          rh_resonance_held S (rh_resonance_params_kcom p) n x /\
          rh_resonance_build_width p n (rh_view_carrier S) x d /\ d <= 10 *
          rh_resonance_params_k p ==> rh_birth_can S (rh_resonance_build_fee p
          n) (\(Tv:(real^2)view) (f:idx->idx)
          (y:idx->(num->int#int)#(num->int#int)). rh_resonance_gap (prod_ring
          integer_ring integer_ring) p Tv n (\a e. x a (f e)) (\a e. FST (y e)
          a) (\a e. SND (y e) a) /\ rh_resonance_build_width p n
          (rh_view_carrier Tv) (\a e. FST (y e) a) (d + 1) /\
          rh_resonance_build_width p n (rh_view_carrier Tv) (\a e. SND (y e) a)
          (d + 1)) kty lty) /\
        rh_birth_state S /\ rh_resonance_setup (prod_ring integer_ring
          integer_ring) p S n s /\
        d < rh_resonance_params_k p /\ rh_birth_can (S:(real^2)view) (&d * (&3 *
          rh_resonance_build_fee p n) + &2 * rh_resonance_build_fee p n)
          (\(Tv:(real^2)view) (f:idx->idx)
          (ar:idx->(num->int#int)#(num->int#int)). rh_resonance_build_width p n
          (rh_view_carrier Tv) (\a e. FST (ar e) a) 2 /\
          rh_resonance_build_width p n (rh_view_carrier Tv) (\a e. SND (ar e) a)
          (10 * d + 9) /\ ?u v b. rh_resonance_run (prod_ring integer_ring
          integer_ring) p Tv n (rh_resonance_setup_mk (rh_resonance_setup_walls
          (s:(int#int)rh_resonance_setup)) (\e. rh_resonance_setup_ctrl
          (s:(int#int)rh_resonance_setup) (f e)) (\a e. rh_resonance_setup_y
          (s:(int#int)rh_resonance_setup) a (f e))) u (\a e. FST (ar e) a) d v
          /\ rh_resonance_fork_valid (prod_ring integer_ring integer_ring) p Tv
          n b (rh_resonance_setup_mk (rh_resonance_setup_walls
          (s:(int#int)rh_resonance_setup)) (\e. rh_resonance_setup_ctrl
          (s:(int#int)rh_resonance_setup) (f e)) (\a e. rh_resonance_setup_y
          (s:(int#int)rh_resonance_setup) a (f e))) (\a e. FST (ar e) a) v /\
          (!a e. a < n /\ e IN rh_view_carrier Tv ==> rh_resonance_fork_raw
          (prod_ring integer_ring integer_ring) p b (rh_resonance_setup_ctrl
          (rh_resonance_setup_mk (rh_resonance_setup_walls
          (s:(int#int)rh_resonance_setup)) (\e. rh_resonance_setup_ctrl
          (s:(int#int)rh_resonance_setup) (f e)) (\a e. rh_resonance_setup_y
          (s:(int#int)rh_resonance_setup) a (f e)))) (d + 1) a e = SND (ar e) a)
          /\ rh_resonance_branch_narrow p n (rh_view_carrier Tv) (FST b)
          (rh_resonance_build_target p) /\ rh_resonance_branch_narrow p n
          (rh_view_carrier Tv) (SND b) (rh_resonance_build_target p))
          (kty:K->bool) (lty:L->bool)
        ==> rh_birth_can (S:(real^2)view) (&(d + 1) * (&3 *
          rh_resonance_build_fee p n)) (\(Tv:(real^2)view) (f:idx->idx)
          (av:idx->(num->int#int)#(num->int#int)). rh_resonance_build_width p n
          (rh_view_carrier Tv) (\a e. FST (av e) a) 2 /\
          rh_resonance_build_width p n (rh_view_carrier Tv) (\a e. SND (av e) a)
          (10 * (d + 1)) /\ ?u. rh_resonance_run (prod_ring integer_ring
          integer_ring) p Tv n (rh_resonance_setup_mk (rh_resonance_setup_walls
          (s:(int#int)rh_resonance_setup)) (\e. rh_resonance_setup_ctrl
          (s:(int#int)rh_resonance_setup) (f e)) (\a e. rh_resonance_setup_y
          (s:(int#int)rh_resonance_setup) a (f e))) u (\a e. FST (av e) a) (d +
          1) (\a e. SND (av e) a)) (kty:K->bool) (lty:L->bool)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP RH_RESONANCE_BUILD_BIND_ALT) THEN
  EXISTS_TAC `rh_resonance_build_fee p n` THEN
  CONJ_TAC THENL [REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`Tv:(real^2)view`; `f:idx->idx`;
    `ar:idx->(num->int#int)#(num->int#int)`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`Tv:(real^2)view`; `I:idx->idx`]) THEN
  REWRITE_TAC[I_O_ID; RH_BIRTH_HOM_ID] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`n:num`; `Tv:(real^2)view`;
    `\a e. SND ((ar:idx->(num->int#int)#(num->int#int)) e) a`; `10 * d + 9`])
      THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RH_RESONANCE_BUILD_HELD_CONGR THEN
      EXISTS_TAC `rh_resonance_fork_raw (prod_ring integer_ring integer_ring) p
        b
        (rh_resonance_setup_ctrl (rh_resonance_setup_mk
          (rh_resonance_setup_walls (s:(int#int)rh_resonance_setup)) (\e.
          rh_resonance_setup_ctrl (s:(int#int)rh_resonance_setup) (f e)) (\a e.
          rh_resonance_setup_y (s:(int#int)rh_resonance_setup) a (f e)))) (d +
          1)` THEN
      ASM_SIMP_TAC[RH_RESONANCE_BUILD_LATER; RH_RESONANCE_FORK_VALID_HELD_RAW];
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] RH_BIRTH_CAN_MAP))
    THEN
  EXISTS_TAC `\(t:idx) (z:(num->int#int)#(num->int#int)).
                (FST ((ar:idx->(num->int#int)#(num->int#int)) t),FST z)` THEN
  MAP_EVERY X_GEN_TAC [`Up:(real^2)view`; `g:idx->idx`;
    `y:idx->(num->int#int)#(num->int#int)`] THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`Up:(real^2)view`; `g:idx->idx`]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[o_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `u1:num->idx->int#int` (X_CHOOSE_THEN `v1:num->idx->int#int`
      (X_CHOOSE_THEN
        `b1:(int#int)rh_resonance_branch#(int#int)rh_resonance_branch`
        STRIP_ASSUME_TAC))))) THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `u1:num->idx->int#int` THEN
  MATCH_MP_TAC(CONJUNCT2 RH_RESONANCE_RUN_RULES) THEN
  MAP_EVERY EXISTS_TAC [`v1:num->idx->int#int`;
    `\a e. SND ((y:idx->(num->int#int)#(num->int#int)) e) a`;
    `b1:(int#int)rh_resonance_branch#(int#int)rh_resonance_branch`] THEN
  ASM_SMT_TAC[RH_RESONANCE_BUILD_GAP_CONGR]);;

let RH_RESONANCE_BUILD_RUN = prove
 (`!q p (kty:K->bool) (lty:L->bool) n (S:(real^2)view)
   (s:(int#int)rh_resonance_setup).
        rh_resonance_params q p /\ rh_resonance_build_room p /\ (!n
          (S:(real^2)view) (U:real^2->bool) (x:num->idx->int#int) d.
          rh_birth_state S /\ rh_cell U /\ rh_resonance_held S U n x /\
          rh_resonance_build_width p n (rh_view_carrier S) x d /\ d <= 10 *
          rh_resonance_params_k p ==> rh_birth_can S (rh_resonance_build_fan_fee
          p n) (\(Tv:(real^2)view) (f:idx->idx)
          (y:idx->rh_fan_bin->num->int#int). (!a e. a < n /\ e IN
          rh_view_carrier Tv ==> ring_sum (prod_ring integer_ring integer_ring)
          (rh_resonance_params_bin p) (\i. y e i a) = x a (f e)) /\ (!i. i IN
          rh_resonance_params_bin p ==> rh_resonance_held Tv (rh_cell_sup U
          (rh_resonance_setup_walls (s:(int#int)rh_resonance_setup) i)) n (\a e.
          y e i a)) /\ (!i. i IN rh_resonance_params_bin p ==>
          rh_resonance_build_width p n (rh_view_carrier Tv) (\a e. y e i a) (d +
          1))) kty lty) /\
        (!n (S:(real^2)view) (x:num->idx->int#int) d. rh_birth_state S /\
          rh_resonance_held S (rh_resonance_params_kcom p) n x /\
          rh_resonance_build_width p n (rh_view_carrier S) x d /\ d <= 10 *
          rh_resonance_params_k p ==> rh_birth_can S (rh_resonance_build_fee p
          n) (\(Tv:(real^2)view) (f:idx->idx)
          (y:idx->(num->int#int)#(num->int#int)). rh_resonance_gap (prod_ring
          integer_ring integer_ring) p Tv n (\a e. x a (f e)) (\a e. FST (y e)
          a) (\a e. SND (y e) a) /\ rh_resonance_build_width p n
          (rh_view_carrier Tv) (\a e. FST (y e) a) (d + 1) /\
          rh_resonance_build_width p n (rh_view_carrier Tv) (\a e. SND (y e) a)
          (d + 1)) kty lty) /\
        rh_birth_state S /\ rh_resonance_setup (prod_ring integer_ring
          integer_ring) p S n s /\
        rh_resonance_build_width p n (rh_view_carrier S)
          (rh_resonance_setup_y s) 1
        ==> !d. 1 <= d /\ d <= rh_resonance_params_k p ==> rh_birth_can
          (S:(real^2)view) (&d * (&3 * rh_resonance_build_fee p n))
          (\(Tv:(real^2)view) (f:idx->idx)
          (av:idx->(num->int#int)#(num->int#int)). rh_resonance_build_width p n
          (rh_view_carrier Tv) (\a e. FST (av e) a) 2 /\
          rh_resonance_build_width p n (rh_view_carrier Tv) (\a e. SND (av e) a)
          (10 * d) /\ ?u. rh_resonance_run (prod_ring integer_ring integer_ring)
          p Tv n (rh_resonance_setup_mk (rh_resonance_setup_walls
          (s:(int#int)rh_resonance_setup)) (\e. rh_resonance_setup_ctrl
          (s:(int#int)rh_resonance_setup) (f e)) (\a e. rh_resonance_setup_y
          (s:(int#int)rh_resonance_setup) a (f e))) u (\a e. FST (av e) a) d (\a
          e. SND (av e) a)) (kty:K->bool) (lty:L->bool)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  INDUCT_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ADD1] THEN REPEAT DISCH_TAC THEN
  ASM_CASES_TAC `d = 0` THENL
   [ASM_SIMP_TAC[ADD_CLAUSES; RH_RESONANCE_BUILD_START];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_RESONANCE_BUILD_SPLIT_RAW THEN EXISTS_TAC `q:num` THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC RH_RESONANCE_BUILD_FORK THEN EXISTS_TAC `q:num` THEN
  ASM_SMT_TAC[]);;

let RH_RESONANCE_CONSTRUCT = prove
 (`!(kty:K->bool) (lty:L->bool).
    ?C. !q (p:num#real).
          rh_resonance_params q p /\ C <= rh_resonance_params_b p
          ==> !n (S:(real^2)view) (ctrl:idx->num->num) (Y:num->idx->int#int).
                rh_birth_state S /\
                (!e. e IN rh_view_carrier S ==> ctrl e permutes {j | j < n}) /\
                rh_view_holds_on (rh_view_center S) (rh_resonance_params_s p)
                                 ctrl /\
                rh_resonance_held S (rh_resonance_params_kin p) n Y /\
                rh_resonance_narrow n (rh_view_carrier S) Y
                                    (log(rh_resonance_params_b p))
                ==> ?Tv f.
                      rh_birth_born S Tv f
                        (&n / rh_resonance_params_b p pow 120) kty lty /\
                      ?s. rh_resonance_setup
                            (prod_ring integer_ring integer_ring)
                            p Tv n s /\
                          (!e. e IN rh_view_carrier Tv
                               ==> rh_resonance_setup_ctrl s e = ctrl (f e)) /\
                          (!a e. a < n /\ e IN rh_view_carrier Tv
                                 ==> rh_resonance_setup_y s a e = Y a (f e)) /\
                          ?g. rh_resonance_fork_final
                                (prod_ring integer_ring integer_ring)
                                p Tv n g s /\
                              rh_resonance_narrow n (rh_view_carrier Tv)
                                (rh_resonance_fork_raw
                                   (prod_ring integer_ring integer_ring) p g
                                   (rh_resonance_setup_ctrl s)
                                   (rh_resonance_params_k p))
                                (&(rh_resonance_params_k p) *
                                 log(rh_resonance_params_b p) pow 4) /\
                              rh_resonance_branch_narrow p n
                                (rh_view_carrier Tv)
                                (FST g)
                                (&(rh_resonance_params_k p) *
                                 log(rh_resonance_params_b p) pow 4) /\
                              rh_resonance_branch_narrow p n
                                (rh_view_carrier Tv)
                                (SND g)
                                (&(rh_resonance_params_k p) *
                                 log(rh_resonance_params_b p) pow 4)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC_ALL RH_FAN_SPLITTING) THEN
  DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN
  EXISTS_TAC `max C (exp(&10 pow 8))` THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_BUILD_LOG_B) THEN
  SUBGOAL_THEN `rh_resonance_build_room p` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_resonance_build_room; LOG_MONO_LE_IMP; REAL_EXP_POS_LT;
     LOG_EXP];
    ALL_TAC] THEN
  SUBGOAL_THEN `rh_fan_splitting (rh_resonance_params_b p) (kty:K->bool)
    (lty:L->bool) /\
                rh_fan_splitting (rh_resonance_params_w p) kty lty`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `rh_resonance_params_b p` THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[rh_resonance_params_w] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_POW_1] THEN
    MATCH_MP_TAC REAL_POW_MONO THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_BUILD_FAN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `walls:rh_fan_bin->real^2->bool` STRIP_ASSUME_TAC)
    THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_BUILD_GAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `rh_resonance_setup (prod_ring integer_ring integer_ring) p
    (S:(real^2)view) n (rh_resonance_setup_mk (walls:rh_fan_bin->real^2->bool)
    (ctrl:idx->num->num) (Y:num->idx->int#int))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[rh_resonance_setup; rh_resonance_setup_walls;
                    rh_resonance_setup_ctrl; rh_resonance_setup_y;
                    RH_RESONANCE_BUILD_PAIR_OPS; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `rh_resonance_build_width p n (rh_view_carrier (S:(real^2)view))
                  (rh_resonance_setup_y (rh_resonance_setup_mk
                    (walls:rh_fan_bin->real^2->bool) (ctrl:idx->num->num)
                    (Y:num->idx->int#int))) 1` ASSUME_TAC THENL
   [ASM_SIMP_TAC[rh_resonance_setup_y; RH_RESONANCE_BUILD_WIDTH_START];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RH_RESONANCE_PARAMS_K_POS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_GEOMETRY_TACTIC_BOUNDS)
    THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`q:num`; `p:num#real`; `kty:K->bool`; `lty:L->bool`; `n:num`;
    `S:(real^2)view`; `(rh_resonance_setup_mk (walls:rh_fan_bin->real^2->bool)
      (ctrl:idx->num->num) (Y:num->idx->int#int))`] RH_RESONANCE_BUILD_RUN) THEN
  ASM_REWRITE_TAC[rh_resonance_setup_walls] THEN
  DISCH_THEN(MP_TAC o SPEC `rh_resonance_params_k p - 1`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `p:num#real`; `kty:K->bool`; `lty:L->bool`; `n:num`;
    `S:(real^2)view`; `(rh_resonance_setup_mk (walls:rh_fan_bin->real^2->bool)
      (ctrl:idx->num->num) (Y:num->idx->int#int))`; `rh_resonance_params_k p -
      1`]
    RH_RESONANCE_BUILD_FORK) THEN
  ASM_REWRITE_TAC[rh_resonance_setup_walls] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[rh_birth_can] THEN
  DISCH_THEN(X_CHOOSE_THEN `Tv:(real^2)view` (X_CHOOSE_THEN `f:idx->idx`
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC
      `ar:idx->(num->int#int)#(num->int#int)`)))) THEN
  MAP_EVERY EXISTS_TAC [`Tv:(real^2)view`; `f:idx->idx`] THEN
  SUBGOAL_THEN `rh_birth_state (Tv:(real^2)view) /\
                rh_birth_hom (S:(real^2)view) Tv f` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_birth_born]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`Tv:(real^2)view`; `I:idx->idx`]) THEN
  ASM_REWRITE_TAC[I_O_ID; RH_BIRTH_HOM_ID; rh_resonance_setup_ctrl;
                  rh_resonance_setup_y] THEN
  SUBGOAL_THEN `rh_resonance_params_k p - 1 + 1 = rh_resonance_params_k p`
  SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `u:num->idx->int#int` (X_CHOOSE_THEN `v:num->idx->int#int`
      (X_CHOOSE_THEN
        `b:(int#int)rh_resonance_branch#(int#int)rh_resonance_branch`
         STRIP_ASSUME_TAC))))) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_BIRTH_BORN_MONO THEN
    EXISTS_TAC `&(rh_resonance_params_k p - 1) * (&3 * rh_resonance_build_fee p
      n) +
                &2 * rh_resonance_build_fee p n` THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS
      `&(rh_resonance_params_k p) * (&3 * rh_resonance_build_fee p n)` THEN
    ASM_SIMP_TAC[RH_RESONANCE_BUILD_FEE_TOTAL; GSYM REAL_OF_NUM_SUB; LE_1] THEN
    MP_TAC(SPEC_ALL RH_RESONANCE_BUILD_FEE_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `rh_resonance_setup_mk (walls:rh_fan_bin->real^2->bool)
                (\e. (ctrl:idx->num->num) ((f:idx->idx) e))
                (\a e. (Y:num->idx->int#int) a (f e))` THEN
  MP_TAC(ISPECL [`p:num#real`; `S:(real^2)view`; `Tv:(real^2)view`; `n:num`;
    `(rh_resonance_setup_mk (walls:rh_fan_bin->real^2->bool)
      (ctrl:idx->num->num) (Y:num->idx->int#int))`; `f:idx->idx`]
      RH_RESONANCE_BUILD_LATER) THEN
  ASM_REWRITE_TAC[rh_resonance_setup_ctrl; rh_resonance_setup_y;
                  rh_resonance_setup_walls] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `b:(int#int)rh_resonance_branch#(int#int)rh_resonance_branch` THEN
  REWRITE_TAC[rh_resonance_fork_final] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[rh_resonance_build_target]) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `rh_resonance_narrow n (rh_view_carrier (Tv:(real^2)view))
                  (\a e. SND ((ar:idx->(num->int#int)#(num->int#int)) e) a)
                  (&(rh_resonance_params_k p) * log(rh_resonance_params_b p) pow
                    4)`
  MP_TAC THENL
   [MATCH_MP_TAC RH_RESONANCE_BUILD_WIDTH_FINISH THEN
    MATCH_MP_TAC RH_RESONANCE_BUILD_WIDTH_MONO THEN
    MAP_EVERY EXISTS_TAC [`q:num`; `10 * (rh_resonance_params_k p - 1) + 9`]
      THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[rh_resonance_narrow]);;
