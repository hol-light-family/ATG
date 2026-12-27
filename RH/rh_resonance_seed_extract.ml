(* ========================================================================= *)
(* The packet structure of a high seed, extracted from the last fork         *)
(* (Geometry of the last multiplication, ERH paper). The first factors       *)
(* (keys: a branch and a regular bin) and the output packets (a branch and   *)
(* a retained triple) of the final fork, with their clock sectors and wall   *)
(* bounds, form a raw seed bank for the leading output.                      *)
(*                                                                           *)
(*   rh_resonance_extract_keys p        the keys                             *)
(*   rh_resonance_extract_triples p     the retained triples                 *)
(*   RH_RESONANCE_EXTRACT_CARD_LE       the bounds of their numbers          *)
(*   RH_RESONANCE_FORK_FINAL_SEED       the raw seed bank of the final fork  *)
(*                                                                           *)
(* Encoding (K = Q; RH/rh_resonance_seed_bank.ml,                            *)
(* RH/rh_resonance_circuit.ml, RH/rh_resonance_construct_spec.ml).           *)
(* - The bins are the set rh_resonance_params_bin p of rh_fan_bin; that a    *)
(*   bin i is regular is rh_resonance_params_bin_reg i; that a triple x, y,  *)
(*   w of bins is retained is                                                *)
(*   rh_resonance_params_bin_retain p x y w (rh_resonance_params_k p). The   *)
(*   keys (a boolean and a regular bin) and the retained triples of bins     *)
(*   are the finite sets rh_resonance_extract_keys p (a CROSS) and           *)
(*   rh_resonance_extract_triples p; their numbers are CARD (the second      *)
(*   bound is for (:bool) CROSS the triples).                                *)
(* - RH_RESONANCE_FORK_FINAL_SEED: the typing of p and of the setup is       *)
(*   explicit; that a branch of the fork g is narrow with the bound h is     *)
(*   rh_resonance_branch_narrow p n (rh_view_carrier V) (FST g) h; the       *)
(*   logarithm of m is log(&m) as in the seed bank (here m >= 2: the size    *)
(*   hypothesis forces &m pow C > 1); the raw seed bank is                   *)
(*   rh_resonance_seed_bank_raw n S q m C V out (:K) (:B), with the phantom  *)
(*   types of the agreement and localization conditions of the seed bank     *)
(*   (the theorem holds for all K and B); the leading output is              *)
(*   rh_resonance_lead of rh_resonance_fork_raw over                         *)
(*   prod_ring integer_ring integer_ring.                                    *)
(* - Lemmas: the numerical clock geometry (RH_RESONANCE_EXTRACT_SEED_M with  *)
(*   the bounds of rh_resonance_params_b p pow 210, _RATIO, _REG_CLOCK for   *)
(*   the clock sectors of regular bins, _TO_CLOCK for retained triples) and  *)
(*   the packet lemmas (RH_RESONANCE_EXTRACT_OVERLAP, _PASS, _LOCALIZE,      *)
(*   _AGREE, _OUT_EQ, _OF_PACKETS, _FLIP_OUT); the seed bank of              *)
(*   RH_RESONANCE_EXTRACT_OF_PACKETS has as X and W idx codes of the keys    *)
(*   and of the branches with triples.                                       *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 27 of the 28 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_resonance_seed_bank.ml";;
needs "RH/rh_resonance_construct_spec.ml";;
needs "RH/rh_resonance_seed_endpoint_stable.ml";;
needs "RH/rh_resonance_seed_rigid_support.ml";;
needs "RH/rh_resonance_geometry_wall.ml";;
needs "RH/rh_resonance_geometry_tactic.ml";;
needs "RH/rh_activation_transfer_spectral_algebra.ml";;
needs "RH/rh_resonance_circuit_map.ml";;
needs "RH/rh_primes_digit_width.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Keys and triples.                                                         *)
(* ------------------------------------------------------------------------- *)

let rh_resonance_extract_keys = new_definition
 `rh_resonance_extract_keys (p:num#real) =
    (:bool) CROSS
    {i | i IN rh_resonance_params_bin p /\ rh_resonance_params_bin_reg i}`;;

let rh_resonance_extract_triples = new_definition
 `rh_resonance_extract_triples (p:num#real) =
    {(x,y,w) | x,y,w | x IN rh_resonance_params_bin p /\
                       y IN rh_resonance_params_bin p /\
                       w IN rh_resonance_params_bin p /\
                       rh_resonance_params_bin_retain p x y w
                         (rh_resonance_params_k p)}`;;

let RH_RESONANCE_EXTRACT_SEED_M = prove
 (`!q p. rh_resonance_params q p
         ==> &1000 * &q <= rh_resonance_params_b p pow 210 /\
             rh_resonance_params_b p pow 210 <= rh_resonance_params_b p pow 2000
               /\
             (rh_resonance_params_b p pow 210) pow 10 <= rh_resonance_params_w p
               /\
             &1 <= rh_resonance_params_b p pow 210 /\
             rh_resonance_params_u p <= rh_resonance_params_b p pow 210 /\
             inv(rh_resonance_params_b p pow 210) <= rh_resonance_params_g p`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  RH_RESONANCE_PULSE_BOUND_TAC `q:num` `p:num#real` THEN
  ABBREV_TAC `B = rh_resonance_params_b p` THEN
  SUBGOAL_THEN `&1 <= B` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_POW] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `&10 * B` THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `B pow 2` THEN CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_POW_2; REAL_LE_RMUL];
      MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN ARITH_TAC];
    MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN ARITH_TAC]]);;

let RH_RESONANCE_EXTRACT_RATIO = prove
 (`!q p u v a.
        rh_resonance_params q p /\ rh_resonance_params_g p <= v - u /\
        abs((v - a) / (v - u) - &1 / &q) <= &2 * rh_resonance_params_chi p
        ==> &1 - &2 / &q <= (a - u) / (v - u) /\
            (a - u) / (v - u) <= &1 - &1 / (&2 * &q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < v - u` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_PARAMS_G_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a - u) / (v - u) = &1 - (v - a) / (v - u)` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < v - u` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `&2 * rh_resonance_params_chi p <= &1 / (&2 * &q)` ASSUME_TAC
    THENL
   [RH_RESONANCE_PULSE_BOUND_TAC `q:num` `p:num#real` THEN
    ABBREV_TAC `B = rh_resonance_params_b p` THEN
    SUBGOAL_THEN `&0 < &q /\ &q <= B /\ &1 <= B` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LT] THEN
      CONJ_TAC THENL [ASM_ARITH_TAC; ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `&2 * inv(B pow 12) = inv(B pow 12 / &2)` SUBST1_TAC THENL
     [SUBGOAL_THEN `~(B pow 12 = &0)` MP_TAC THENL
       [MATCH_MP_TAC REAL_POW_NZ THEN ASM_REAL_ARITH_TAC; CONV_TAC REAL_FIELD];
      ALL_TAC] THEN
    REWRITE_TAC[real_div; REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `B pow 2 <= B pow 12` MP_TAC THENL
     [MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC]
       THEN
    SUBGOAL_THEN `&4 * B <= B pow 2` MP_TAC THENL
     [ASM_SMT_TAC[REAL_POW_2; REAL_LE_RMUL];
      ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 / (&2 * &q) <= &1 / &q - &1 / (&2 * &q) /\
                &1 / &q + &1 / (&2 * &q) <= &2 / &q` MP_TAC THENL
   [SUBGOAL_THEN `&0 < &q` MP_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LT] THEN
      RH_RESONANCE_PULSE_BOUND_TAC `q:num` `p:num#real` THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SIMP_TAC[REAL_FIELD `&0 < q ==> &1 / q - &1 / (&2 * q) = &1 / (&2 * q)`;
             REAL_FIELD `&0 < q ==> &1 / q + &1 / (&2 * q) = (&3 / &2) / q`]
               THEN
    ASM_SMT_TAC[REAL_LE_DIV2_EQ];
    ASM_REAL_ARITH_TAC]);;

let RH_RESONANCE_EXTRACT_REG_CLOCK = prove
 (`!q p i. rh_resonance_params q p /\ i IN rh_resonance_params_bin p /\
           rh_resonance_params_bin_reg i
           ==> rh_clock_sector (rh_resonance_params_bin_lo p i,
                                rh_resonance_params_bin_hi p i) /\
               rh_clock_sector_m_bound (rh_resonance_params_bin_lo p i,
                                        rh_resonance_params_bin_hi p i)
                                       (rh_resonance_params_b p pow 210) /\
               (!P:real^2. rh_clock_sector_interior
                             (rh_resonance_params_bin_lo p i,
                              rh_resonance_params_bin_hi p i) P <=>
                           P IN rh_resonance_params_bin_sector p i)`,
  ASM_SMT_TAC[rh_clock_sector; rh_clock_sector_m_bound; rh_clock_sector_interior;
    RH_RESONANCE_PARAMS_BIN_REG_LO_LT_HI; RH_RESONANCE_PARAMS_BIN_REG_SECTOR_IFF;
    IN_REAL_INTERVAL; rh_resonance_slope; RH_RESONANCE_PARAMS_BIN_REG_NEG_U_LE_LO;
    RH_RESONANCE_PARAMS_BIN_REG_HI_LE_U; RH_RESONANCE_EXTRACT_SEED_M]);;

let RH_RESONANCE_EXTRACT_TO_CLOCK = prove
 (`!q p x y w.
        rh_resonance_params q p /\ rh_resonance_params_k p = q /\
        x IN rh_resonance_params_bin p /\ y IN rh_resonance_params_bin p /\
        w IN rh_resonance_params_bin p /\
        rh_resonance_params_bin_retain p x y w (rh_resonance_params_k p)
        ==> rh_clock_triple (&q) (rh_resonance_params_b p pow 210)
              (rh_resonance_params_bin_lo p x, rh_resonance_params_bin_hi p x)
              (rh_resonance_params_bin_lo p y, rh_resonance_params_bin_hi p y)
              (rh_resonance_params_bin_lo p w, rh_resonance_params_bin_hi p w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_PARAMS_BIN_RETAIN_REG)
    THEN
  SUBGOAL_THEN `rh_resonance_params_bin_accept_x p x /\
                rh_resonance_params_bin_accept_y p y` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[rh_resonance_params_bin_retain]; ALL_TAC] THEN
  MP_TAC(SPECL [`q:num`; `p:num#real`; `x:rh_fan_bin`]
    RH_RESONANCE_EXTRACT_REG_CLOCK) THEN
  MP_TAC(SPECL [`q:num`; `p:num#real`; `y:rh_fan_bin`]
    RH_RESONANCE_EXTRACT_REG_CLOCK) THEN
  MP_TAC(SPECL [`q:num`; `p:num#real`; `w:rh_fan_bin`]
    RH_RESONANCE_EXTRACT_REG_CLOCK) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[rh_clock_triple] THEN
  SUBGOAL_THEN `rh_resonance_params_g p <=
                rh_resonance_params_bin_lo p y - rh_resonance_params_bin_hi p x`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RH_RESONANCE_PARAMS_BIN_GAP THEN
    MAP_EVERY EXISTS_TAC [`q:num`; `x:rh_fan_bin`; `y:rh_fan_bin`] THEN
    ASM_SMT_TAC[rh_resonance_params_bin_i; IN_REAL_INTERVAL;
      RH_RESONANCE_PARAMS_BIN_REG_LO_LT_HI];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_EXTRACT_SEED_M) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `rh_resonance_params_mesh p <=
                (rh_resonance_params_bin_lo p y - rh_resonance_params_bin_hi p
                  x) /
                &q pow 2` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `rh_resonance_params_wf p` THEN
    ASM_SIMP_TAC[RH_RESONANCE_PARAMS_MESH_LE] THEN
    TRANS_TAC REAL_LE_TRANS `rh_resonance_params_g p / &q pow 2` THEN CONJ_TAC THENL
     [RH_RESONANCE_PULSE_BOUND_TAC `q:num` `p:num#real` THEN
      ABBREV_TAC `B = rh_resonance_params_b p` THEN
      SUBGOAL_THEN `&0 < &q /\ &q <= B /\ &1 <= B` STRIP_ASSUME_TAC THENL
       [REWRITE_TAC[REAL_OF_NUM_LT] THEN CONJ_TAC THENL
         [ASM_ARITH_TAC; ASM_REAL_ARITH_TAC];
        ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_POW_LT] THEN
      TRANS_TAC REAL_LE_TRANS `inv(B pow 250) * B pow 2` THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_INV; REAL_POW_LE; REAL_POW_LE2];
        ALL_TAC] THEN
      SUBGOAL_THEN `inv(B pow 250) * B pow 2 = inv(B pow 248)` SUBST1_TAC THENL
       [SUBGOAL_THEN `~(B = &0)` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        CONV_TAC REAL_FIELD;
        ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN ARITH_TAC];
      ASM_SMT_TAC[real_div; REAL_LE_RMUL; REAL_LE_INV; REAL_LE_POW_2]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[real_div; REAL_MUL_LID] THEN ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[RH_RESONANCE_PARAMS_BIN_REG_LENGTH];
    ASM_SIMP_TAC[RH_RESONANCE_PARAMS_BIN_REG_LENGTH];
    X_GEN_TAC `a:real` THEN STRIP_TAC THEN
    MATCH_MP_TAC RH_RESONANCE_EXTRACT_RATIO THEN EXISTS_TAC `p:num#real` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RH_RESONANCE_PARAMS_BIN_RETAIN_STABLE THEN
    MAP_EVERY EXISTS_TAC [`q:num`; `x:rh_fan_bin`; `y:rh_fan_bin`;
      `w:rh_fan_bin`] THEN
    ASM_SMT_TAC[rh_resonance_params_bin_i; IN_REAL_INTERVAL;
      RH_RESONANCE_PARAMS_BIN_REG_LO_LT_HI]]);;

let RH_RESONANCE_EXTRACT_TRIPLES_SUBSET = prove
 (`!p. rh_resonance_extract_triples p SUBSET
       rh_resonance_params_bin p CROSS
       (rh_resonance_params_bin p CROSS rh_resonance_params_bin p)`,
  REWRITE_TAC[rh_resonance_extract_triples; SUBSET; IN_ELIM_THM;
                           IN_CROSS; FORALL_PAIR_THM] THEN
  SMT_TAC[]);;

let RH_RESONANCE_EXTRACT_FINITE = prove
 (`!p. FINITE (rh_resonance_extract_keys p) /\
       FINITE (rh_resonance_extract_triples p) /\
       FINITE ((:bool) CROSS rh_resonance_extract_triples p)`,
  ASM_SMT_TAC[FINITE_SUBSET; RH_RESONANCE_EXTRACT_TRIPLES_SUBSET; FINITE_CROSS;
    RH_RESONANCE_PARAMS_CARD_BIN; rh_resonance_extract_keys; FINITE_BOOL]);;

let RH_RESONANCE_EXTRACT_CARD_LE = prove
 (`!q (p:num#real) m C.
        rh_resonance_params q p /\
        rh_resonance_params_b p pow 2000 <= &m pow C
        ==> CARD (rh_resonance_extract_keys p) <= m EXP C /\
            CARD ((:bool) CROSS rh_resonance_extract_triples p) <= m EXP C`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_PARAMS_CARD_BIN_LE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `N = CARD (rh_resonance_params_bin p)` THEN
  SUBGOAL_THEN `&1 <= rh_resonance_params_b p` ASSUME_TAC THENL
   [RH_RESONANCE_PULSE_BOUND_TAC `q:num` `p:num#real` THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `B = rh_resonance_params_b p` THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_POW] THEN
  CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `&2 * &N` THEN CONJ_TAC THENL
     [SIMP_TAC[rh_resonance_extract_keys; CARD_CROSS; FINITE_BOOL; CARD_BOOL;
        FINITE_RESTRICT; RH_RESONANCE_PARAMS_CARD_BIN] THEN
      ASM_SMT_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_LE; LE_MULT2; CARD_SUBSET;
        RH_RESONANCE_PARAMS_CARD_BIN];
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `B pow 2000` THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS `&2 * B pow 381` THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `B pow 382` THEN CONJ_TAC THENL
     [REWRITE_TAC[ARITH_RULE `382 = SUC 381`; real_pow] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN
      CONJ_TAC THENL [ALL_TAC; MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC]
        THEN
      RH_RESONANCE_PULSE_BOUND_TAC `q:num` `p:num#real` THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN ARITH_TAC];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `&2 * &N pow 3` THEN CONJ_TAC THENL
   [SIMP_TAC[CARD_CROSS; FINITE_BOOL; CARD_BOOL; RH_RESONANCE_EXTRACT_FINITE;
      REAL_OF_NUM_MUL; REAL_OF_NUM_POW; REAL_OF_NUM_LE] THEN
    MATCH_MP_TAC LE_MULT2 THEN REWRITE_TAC[LE_REFL] THEN
    TRANS_TAC LE_TRANS `CARD (rh_resonance_params_bin p CROSS
      (rh_resonance_params_bin p CROSS rh_resonance_params_bin p))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[CARD_SUBSET; RH_RESONANCE_EXTRACT_TRIPLES_SUBSET; FINITE_CROSS;
       RH_RESONANCE_PARAMS_CARD_BIN];
      SIMP_TAC[CARD_CROSS; FINITE_CROSS; RH_RESONANCE_PARAMS_CARD_BIN] THEN
      SUBGOAL_THEN `N = rh_resonance_params_count p + 3` SUBST1_TAC THENL
       [EXPAND_TAC "N" THEN REWRITE_TAC[RH_RESONANCE_PARAMS_CARD_BIN]; ALL_TAC] THEN
      REWRITE_TAC[NUM_RING `!x. x * x * x = x EXP 3`; LE_REFL]];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `B pow 2000` THEN
  ASM_REWRITE_TAC[] THEN
  TRANS_TAC REAL_LE_TRANS `&2 * (B pow 381) pow 3` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LMUL; REAL_POW_LE2];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_POW] THEN CONV_TAC NUM_REDUCE_CONV THEN
  TRANS_TAC REAL_LE_TRANS `B pow 1144` THEN CONJ_TAC THENL
   [REWRITE_TAC[ARITH_RULE `1144 = SUC 1143`; real_pow] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    CONJ_TAC THENL [ALL_TAC; MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC]
      THEN
    RH_RESONANCE_PULSE_BOUND_TAC `q:num` `p:num#real` THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* A raw seed bank for the leading output of the last multiplication.        *)
(* ------------------------------------------------------------------------- *)

let RH_RESONANCE_EXTRACT_SMALL = prove
 (`!q p. rh_resonance_params q p
         ==> rh_resonance_params_eta p <= &9 / &10 /\
             &3 / &4 <= rh_resonance_params_b p pow 4`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  RH_RESONANCE_PULSE_BOUND_TAC `q:num` `p:num#real` THEN
  ABBREV_TAC `B = rh_resonance_params_b p` THEN
  SUBGOAL_THEN `B <= B pow 2 /\ B <= B pow 4` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN GEN_REWRITE_TAC LAND_CONV [GSYM REAL_POW_1] THEN
    MATCH_MP_TAC REAL_POW_MONO THEN (CONJ_TAC THENL [ASM_REAL_ARITH_TAC;
      ARITH_TAC]);
    ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `inv(&2)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]);;

let RH_RESONANCE_EXTRACT_PASS = prove
 (`!q p (V:(real^2)view) walls (k:K ring) m (A:B ring) alg spec red ph
    (z:idx->int) i P.
        rh_resonance_params q p /\ rh_resonance_walls p walls /\
        i IN rh_resonance_params_bin p /\
        rh_spectral_algebra k m A alg spec /\
        rh_core_test k A alg (rh_view_carrier V) red ph /\
        rh_core_test_available k spec m ph V /\
        rh_view_holds_on (rh_view_center V) (walls i) z /\
        rh_momentum_clock_horiz P /\
        eventually (\r. ~(r IN rh_resonance_params_bin_sector p i))
                   (rh_momentum_rigid P)
        ==> rh_spectral_algebra_pass spec m (rh_core_test_eval red ph z) P`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[rh_spectral_algebra_pass] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `m:num`; `A:B ring`; `alg:K->B`;
    `spec:num->B->momentum->bool`;
                 `rh_view_carrier (V:(real^2)view)`; `red:int->K`;
                   `ph:(idx->K)->B`;
                 `V:(real^2)view`; `(walls:rh_fan_bin->real^2->bool) i`;
                   `z:idx->int`;
                 `m:num`; `P:momentum`]
         RH_CORE_TEST_AVAILABLE_EVENTUALLY_SUPPORT_LE) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`rh_momentum_rigid P`;
                 `\r:real^2. rh_pl_fun (rh_cell_support
                   ((walls:rh_fan_bin->real^2->bool) i)) r
                             <= &3 / &4 /\
                             rh_momentum_clock_horiz (rh_momentum_of r) /\
                             ~(r IN rh_resonance_params_bin_sector p i)`]
         EVENTUALLY_HAPPENS) THEN
  ASM_SIMP_TAC[EVENTUALLY_AND; RH_MOMENTUM_RIGID_NE_BOT; ETA_AX;
    RH_MOMENTUM_STABLE_EVENTUALLY;
      RH_MOMENTUM_STABLE_CLOCK_HORIZ] THEN
  ASM_SMT_TAC[RH_MOMENTUM_CLOCK_HORIZ_OF; RH_RESONANCE_PARAMS_BIN_WALL_SECTOR;
    RH_RESONANCE_EXTRACT_SMALL; rh_resonance_walls]);;

let RH_RESONANCE_EXTRACT_LOCALIZE = prove
 (`!q p (V:(real^2)view) walls (k:K ring) m (A:B ring) alg spec red ph
    (z:idx->int) i P.
        rh_resonance_params q p /\ rh_resonance_walls p walls /\
        i IN rh_resonance_params_bin p /\ rh_resonance_params_bin_reg i /\
        rh_spectral_algebra k m A alg spec /\
        rh_core_test k A alg (rh_view_carrier V) red ph /\
        rh_core_test_available k spec m ph V /\
        rh_view_holds_on (rh_view_center V) (walls i) z /\
        rh_momentum_clock_horiz P /\
        ~rh_clock_sector_endpoint (rh_resonance_params_bin_lo p i,
                                   rh_resonance_params_bin_hi p i) P
        ==> rh_spectral_algebra_pass spec m (rh_core_test_eval red ph z) P`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC RH_RESONANCE_EXTRACT_PASS THEN
  MAP_EVERY EXISTS_TAC [`q:num`; `p:num#real`; `V:(real^2)view`;
                        `walls:rh_fan_bin->real^2->bool`; `k:K ring`; `A:B
                          ring`;
                        `alg:K->B`; `i:rh_fan_bin`] THEN
  MP_TAC(ISPECL [`rh_momentum_clock_horiz`; `P:momentum`]
         RH_MOMENTUM_STABLE_EVENTUALLY) THEN
  ASM_REWRITE_TAC[RH_MOMENTUM_STABLE_CLOCK_HORIZ] THEN
  MP_TAC(ISPECL [`\P:momentum. ~rh_clock_sector_endpoint
                    (rh_resonance_params_bin_lo p i, rh_resonance_params_bin_hi
                      p i) P`;
                 `P:momentum`] RH_MOMENTUM_STABLE_EVENTUALLY) THEN
  ASM_SIMP_TAC[RH_MOMENTUM_STABLE_NOT; RH_CLOCK_SECTOR_STABLE_ENDPOINT; ETA_AX;
    IMP_IMP; GSYM EVENTUALLY_AND] THEN
  ASM_SMT_TAC[EVENTUALLY_MONO; RH_MOMENTUM_CLOCK_HORIZ_OF;
    RH_CLOCK_SECTOR_ENDPOINT_OF; RH_RESONANCE_EXTRACT_REG_CLOCK]);;

let RH_RESONANCE_EXTRACT_AGREE = prove
 (`!q p (V:(real^2)view) n walls (k:K ring) m (A:B ring) alg spec red ph
    (z:rh_fan_bin->num->idx->int) x y i j P.
        rh_resonance_params q p /\ rh_resonance_walls p walls /\
        i IN rh_resonance_params_bin p /\ rh_resonance_params_bin_reg i /\
        rh_spectral_algebra k m A alg spec /\
        rh_core_test k A alg (rh_view_carrier V) red ph /\
        rh_core_test_available k spec m ph V /\
        (!a e. a < n /\ e IN rh_view_carrier V
               ==> isum (rh_resonance_params_bin p) (\l. z l a e) = x a e * y a
                 e) /\
        (!l. l IN rh_resonance_params_bin p
             ==> rh_resonance_held V (walls l) n (z l)) /\
        j < n /\
        rh_clock_sector_endpoint (rh_resonance_params_bin_lo p i,
                                  rh_resonance_params_bin_hi p i) P
        ==> rh_spectral_algebra_pass spec m
              (rh_core_test_eval red ph (\e. z i j e - x j e * y j e)) P`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (k:K ring,A:B ring) alg` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_SPECTRAL_ALGEBRA_AXIOMS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_core_test_eval (red:int->K) (ph:(idx->K)->B)
      (\e. (z:rh_fan_bin->num->idx->int) i j e -
           (x:num->idx->int) j e * (y:num->idx->int) j e) =
    rh_core_test_eval red ph
      (\e. -- &1 * isum (rh_resonance_params_bin p DELETE i) (\l. z l j e))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_EXTRACT_EVAL_CONGR; ISUM_DELETE;
      RH_RESONANCE_PARAMS_CARD_BIN];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_CORE_TEST_EVAL_SMUL] THEN
  MATCH_MP_TAC RH_SPECTRAL_ALGEBRA_PASS_SMUL THEN
  MAP_EVERY EXISTS_TAC [`k:K ring`; `m:num`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `rh_core_test (k:K ring) (A:B ring) alg
                   (rh_view_carrier (V:(real^2)view)) red ph` THEN
    REWRITE_TAC[rh_core_test] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RH_CORE_TEST_RED o CONJUNCT1) THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_RESONANCE_EXTRACT_EVAL_ISUM; FINITE_DELETE;
    RH_RESONANCE_PARAMS_CARD_BIN] THEN
  MP_TAC(ISPECL [`k:K ring`; `A:B ring`; `alg:K->B`; `rh_view_carrier
    (V:(real^2)view)`;
                 `red:int->K`; `ph:(idx->K)->B`] RH_CORE_TEST_EVAL_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_REWRITE_TAC[RING_SUM] THEN
  MATCH_MP_TAC RH_SPECTRAL_ALGEBRA_PASS_SUM THEN
  MAP_EVERY EXISTS_TAC [`k:K ring`; `m:num`; `alg:K->B`] THEN
  ASM_SIMP_TAC[FINITE_DELETE; RH_RESONANCE_PARAMS_CARD_BIN; IN_DELETE] THEN
  X_GEN_TAC `l:rh_fan_bin` THEN STRIP_TAC THEN
  MATCH_MP_TAC RH_RESONANCE_EXTRACT_PASS THEN
  MAP_EVERY EXISTS_TAC [`q:num`; `p:num#real`; `V:(real^2)view`;
                        `walls:rh_fan_bin->real^2->bool`; `k:K ring`; `A:B
                          ring`;
                        `alg:K->B`; `l:rh_fan_bin`] THEN
  ASM_REWRITE_TAC[ETA_AX] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[rh_resonance_held];
    ASM_SMT_TAC[rh_clock_sector_endpoint];
    ASM_SMT_TAC[RH_MOMENTUM_STABLE_EVENTUALLY; RH_CLOCK_SECTOR_STABLE_ENDPOINT;
      EVENTUALLY_MONO; RH_CLOCK_SECTOR_ENDPOINT_OF;
      RH_RESONANCE_EXTRACT_REG_CLOCK; RH_RESONANCE_PARAMS_BIN_EQ_OF_SECTOR]]);;

let RH_RESONANCE_EXTRACT_MEM_TRIPLES = prove
 (`!p x y w. (x,y,w) IN rh_resonance_extract_triples p <=>
             x IN rh_resonance_params_bin p /\ y IN rh_resonance_params_bin p /\
             w IN rh_resonance_params_bin p /\
             rh_resonance_params_bin_retain p x y w (rh_resonance_params_k p)`,
  REWRITE_TAC[rh_resonance_extract_triples; IN_ELIM_THM; PAIR_EQ] THEN
    MESON_TAC[]);;

(* The output of a branch as a sum over the retained triples, in any ring    *)
(* (RH_RESONANCE_EXTRACT_OUT_EQ is the case of the integers).                *)

let ERH_RESONANCE_EXTRACT_OUT_EQ = prove
 (`!(r:A ring) p (f:rh_fan_bin->rh_fan_bin->rh_fan_bin->A).
     (!x y w. x IN rh_resonance_params_bin p /\ y IN rh_resonance_params_bin p /\
              w IN rh_resonance_params_bin p ==> f x y w IN ring_carrier r)
     ==> ring_sum r (rh_resonance_params_bin p)
           (\x. ring_sum r (rh_resonance_params_bin p)
                  (\y. ring_sum r
                         (rh_resonance_retained p (rh_resonance_params_k p) x y)
                         (\w. f x y w))) =
         ring_sum r (rh_resonance_extract_triples p) (\(x,y,w). f x y w)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r (rh_resonance_params_bin p)
      (\x. ring_sum r {y,w | y IN rh_resonance_params_bin p /\
                             w IN rh_resonance_retained p
                                    (rh_resonance_params_k p) x y}
             (\(y,w). (f:rh_fan_bin->rh_fan_bin->rh_fan_bin->A) x y w))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN
    ASM_SIMP_TAC[RING_SUM_SUM_PRODUCT; RH_RESONANCE_PARAMS_CARD_BIN;
      RH_RESONANCE_RETAINED_FINITE; RH_RESONANCE_MEM_RETAINED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `rh_resonance_params_bin p`;
                 `\x. {y,w | y IN rh_resonance_params_bin p /\
                             w IN rh_resonance_retained p
                                    (rh_resonance_params_k p) x y}`;
                 `\x t. (\(y,w). (f:rh_fan_bin->rh_fan_bin->rh_fan_bin->A)
                                   x y w) t`]
         RING_SUM_SUM_PRODUCT) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RH_RESONANCE_PARAMS_CARD_BIN] THEN REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN
      REWRITE_TAC[RH_RESONANCE_PARAMS_CARD_BIN; RH_RESONANCE_RETAINED_FINITE];
      POP_ASSUM MP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[RH_RESONANCE_MEM_RETAINED]];
    ALL_TAC] THEN
  REWRITE_TAC[ETA_AX] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ_GENERAL_INVERSES THEN
  MAP_EVERY EXISTS_TAC [`\t:rh_fan_bin#rh_fan_bin#rh_fan_bin. t`;
                        `\t:rh_fan_bin#rh_fan_bin#rh_fan_bin. t`] THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM; RH_RESONANCE_EXTRACT_MEM_TRIPLES;
              RH_RESONANCE_MEM_RETAINED; PAIR_EQ] THEN
  ASM_SMT_TAC[]);;

let RH_RESONANCE_EXTRACT_OUT_EQ = prove
 (`!p (f:rh_fan_bin->rh_fan_bin->rh_fan_bin->int).
     isum (rh_resonance_params_bin p)
       (\x. isum (rh_resonance_params_bin p)
              (\y. isum (rh_resonance_retained p (rh_resonance_params_k p) x y)
                     (\w. f x y w))) =
     isum (rh_resonance_extract_triples p) (\(x,y,w). f x y w)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `p:num#real`;
                 `f:rh_fan_bin->rh_fan_bin->rh_fan_bin->int`]
         ERH_RESONANCE_EXTRACT_OUT_EQ) THEN
  REWRITE_TAC[INTEGER_RING_SUM; INTEGER_RING; IN_UNIV]);;

let RH_RESONANCE_EXTRACT_BIT_INJ = prove
 (`!b b'. Ixn (if b then 1 else 0) = Ixn (if b' then 1 else 0) <=> b = b'`,
  ASM_SMT_TAC[]);;

let RH_RESONANCE_EXTRACT_CODES = prove
 (`!p. (!k k'. k IN rh_resonance_extract_keys p /\ k' IN
   rh_resonance_extract_keys p /\
               (\k:bool#rh_fan_bin. ixpair (Ixn (if FST k then 1 else 0)) (Ixn
                 (rh_fan_bin_rank (rh_resonance_params_count p) (SND k)))) k =
                 (\k:bool#rh_fan_bin. ixpair (Ixn (if FST k then 1 else 0)) (Ixn
                 (rh_fan_bin_rank (rh_resonance_params_count p) (SND k)))) k'
                 ==> k = k') /\
       (!t t'. t IN (:bool) CROSS rh_resonance_extract_triples p /\
               t' IN (:bool) CROSS rh_resonance_extract_triples p /\
               (\t:bool#rh_fan_bin#rh_fan_bin#rh_fan_bin. ixpair (Ixn (if FST t
                 then 1 else 0)) (ixpair (Ixn (rh_fan_bin_rank
                 (rh_resonance_params_count p) (FST (SND t)))) (ixpair (Ixn
                 (rh_fan_bin_rank (rh_resonance_params_count p) (FST (SND (SND
                 t))))) (Ixn (rh_fan_bin_rank (rh_resonance_params_count p) (SND
                 (SND (SND t)))))))) t =
                 (\t:bool#rh_fan_bin#rh_fan_bin#rh_fan_bin. ixpair (Ixn (if FST
                 t then 1 else 0)) (ixpair (Ixn (rh_fan_bin_rank
                 (rh_resonance_params_count p) (FST (SND t)))) (ixpair (Ixn
                 (rh_fan_bin_rank (rh_resonance_params_count p) (FST (SND (SND
                 t))))) (Ixn (rh_fan_bin_rank (rh_resonance_params_count p) (SND
                 (SND (SND t)))))))) t' ==> t = t') /\
       (!k. k IN rh_resonance_extract_keys p ==> (\a:idx. @k. k IN
         rh_resonance_extract_keys p /\ (\k:bool#rh_fan_bin. ixpair (Ixn (if FST
         k then 1 else 0)) (Ixn (rh_fan_bin_rank (rh_resonance_params_count p)
         (SND k)))) k = a) ((\k:bool#rh_fan_bin. ixpair (Ixn (if FST k then 1
         else 0)) (Ixn (rh_fan_bin_rank (rh_resonance_params_count p) (SND k))))
         k) = k) /\
       (!t. t IN (:bool) CROSS rh_resonance_extract_triples p
            ==> (\a:idx. @t. t IN (:bool) CROSS rh_resonance_extract_triples p
              /\ (\t:bool#rh_fan_bin#rh_fan_bin#rh_fan_bin. ixpair (Ixn (if FST
              t then 1 else 0)) (ixpair (Ixn (rh_fan_bin_rank
              (rh_resonance_params_count p) (FST (SND t)))) (ixpair (Ixn
              (rh_fan_bin_rank (rh_resonance_params_count p) (FST (SND (SND
              t))))) (Ixn (rh_fan_bin_rank (rh_resonance_params_count p) (SND
              (SND (SND t)))))))) t = a)
              ((\t:bool#rh_fan_bin#rh_fan_bin#rh_fan_bin. ixpair (Ixn (if FST t
              then 1 else 0)) (ixpair (Ixn (rh_fan_bin_rank
              (rh_resonance_params_count p) (FST (SND t)))) (ixpair (Ixn
              (rh_fan_bin_rank (rh_resonance_params_count p) (FST (SND (SND
              t))))) (Ixn (rh_fan_bin_rank (rh_resonance_params_count p) (SND
              (SND (SND t)))))))) t) = t)`,
  GEN_TAC THEN
  MATCH_MP_TAC(TAUT `(a /\ b) /\ (a /\ b ==> c /\ d) ==> a /\ b /\ c /\ d`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[rh_resonance_extract_keys; FORALL_PAIR_THM; IN_CROSS; IN_UNIV;
                IN_ELIM_THM; RH_RESONANCE_EXTRACT_MEM_TRIPLES; TR_BASIC_IXPAIR;
                RH_RESONANCE_EXTRACT_BIT_INJ; PAIR_EQ] THEN
    ASM_SMT_TAC[RH_FAN_BIN_RANK_INJECTIVE;
      rh_resonance_params_bin];
    ASM_SMT_TAC[]]);;

let RH_RESONANCE_EXTRACT_CODE_EXISTS = prove
 (`!p:num#real.
     ?(KC:bool#rh_fan_bin->idx) (WC:bool#rh_fan_bin#rh_fan_bin#rh_fan_bin->idx)
      (KD:idx->bool#rh_fan_bin) (WD:idx->bool#rh_fan_bin#rh_fan_bin#rh_fan_bin).
        (!k. k IN rh_resonance_extract_keys p ==> KD (KC k) = k) /\
        (!t. t IN (:bool) CROSS rh_resonance_extract_triples p ==> WD (WC t) =
          t)`,
  GEN_TAC THEN MP_TAC(SPEC_ALL RH_RESONANCE_EXTRACT_CODES) THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`(\k:bool#rh_fan_bin. ixpair (Ixn (if FST k then 1 else
    0)) (Ixn (rh_fan_bin_rank (rh_resonance_params_count p) (SND k))))`;
    `(\t:bool#rh_fan_bin#rh_fan_bin#rh_fan_bin. ixpair (Ixn (if FST t then 1
    else 0)) (ixpair (Ixn (rh_fan_bin_rank (rh_resonance_params_count p) (FST
    (SND t)))) (ixpair (Ixn (rh_fan_bin_rank (rh_resonance_params_count p) (FST
    (SND (SND t))))) (Ixn (rh_fan_bin_rank (rh_resonance_params_count p) (SND
    (SND (SND t))))))))`; `(\a:idx. @k. k IN rh_resonance_extract_keys p /\
    (\k:bool#rh_fan_bin. ixpair (Ixn (if FST k then 1 else 0)) (Ixn
    (rh_fan_bin_rank (rh_resonance_params_count p) (SND k)))) k = a)`; `(\a:idx.
    @t. t IN (:bool) CROSS rh_resonance_extract_triples p /\
    (\t:bool#rh_fan_bin#rh_fan_bin#rh_fan_bin. ixpair (Ixn (if FST t then 1 else
    0)) (ixpair (Ixn (rh_fan_bin_rank (rh_resonance_params_count p) (FST (SND
    t)))) (ixpair (Ixn (rh_fan_bin_rank (rh_resonance_params_count p) (FST (SND
    (SND t))))) (Ixn (rh_fan_bin_rank (rh_resonance_params_count p) (SND (SND
    (SND t)))))))) t = a)`] THEN
  CONJ_TAC THEN FIRST_ASSUM MATCH_ACCEPT_TAC);;

let RH_RESONANCE_EXTRACT_MEM_KEYS = prove
 (`!(p:num#real) b i.
        (b,i) IN rh_resonance_extract_keys p <=>
        i IN rh_resonance_params_bin p /\ rh_resonance_params_bin_reg i`,
  REWRITE_TAC[rh_resonance_extract_keys; IN_CROSS; IN_UNIV; IN_ELIM_THM]);;

let RH_RESONANCE_EXTRACT_MEM_CROSS = prove
 (`!(p:num#real) b x y w.
        (b,x,y,w) IN (:bool) CROSS rh_resonance_extract_triples p <=>
        x IN rh_resonance_params_bin p /\ y IN rh_resonance_params_bin p /\
        w IN rh_resonance_params_bin p /\
        rh_resonance_params_bin_retain p x y w (rh_resonance_params_k p) /\
        rh_resonance_params_bin_reg x /\ rh_resonance_params_bin_reg y /\
        rh_resonance_params_bin_reg w`,
  REWRITE_TAC[IN_CROSS; IN_UNIV; RH_RESONANCE_EXTRACT_MEM_TRIPLES] THEN
  SMT_TAC[RH_RESONANCE_PARAMS_BIN_RETAIN_REG]);;

let RH_RESONANCE_EXTRACT_OVERLAP = prove
 (`!q (p:num#real) (KC:bool#rh_fan_bin->idx) (KD:idx->bool#rh_fan_bin)
   (P:real^2).
     rh_resonance_params q p /\
     (!k. k IN rh_resonance_extract_keys p ==> KD (KC k) = k)
     ==> CARD {i | i IN IMAGE KC (rh_resonance_extract_keys p) /\
                   rh_clock_sector_interior
                     (rh_resonance_params_bin_lo p (SND (KD i)),
                      rh_resonance_params_bin_hi p (SND (KD i))) P} <= 2`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `s = {k | k IN rh_resonance_extract_keys p /\
             rh_clock_sector_interior
               (rh_resonance_params_bin_lo p (SND k),
                rh_resonance_params_bin_hi p (SND k)) (P:real^2)}` THEN
  SUBGOAL_THEN `FINITE (s:bool#rh_fan_bin->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN MATCH_MP_TAC FINITE_RESTRICT THEN
    REWRITE_TAC[RH_RESONANCE_EXTRACT_FINITE]; ALL_TAC] THEN
  TRANS_TAC LE_TRANS `CARD (IMAGE (KC:bool#rh_fan_bin->idx) s)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET THEN ASM_SIMP_TAC[FINITE_IMAGE] THEN
    EXPAND_TAC "s" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE] THEN
    ASM_SMT_TAC[]; ALL_TAC] THEN
  TRANS_TAC LE_TRANS `CARD (s:bool#rh_fan_bin->bool)` THEN
  ASM_SIMP_TAC[CARD_IMAGE_LE] THEN
  MP_TAC(ISPECL [`FST:bool#rh_fan_bin->bool`; `s:bool#rh_fan_bin->bool`]
         CARD_IMAGE_INJ) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[CARD_BOOL; CARD_SUBSET; FINITE_BOOL]] THEN
  EXPAND_TAC "s" THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; FORALL_PAIR_THM; RH_RESONANCE_EXTRACT_MEM_KEYS;
                  PAIR_EQ] THEN ASM_SMT_TAC[RH_RESONANCE_PARAMS_BIN_EQ_OF_SECTOR;
    RH_RESONANCE_EXTRACT_REG_CLOCK]);;

let RH_RESONANCE_EXTRACT_EQ = prove
 (`!(p:num#real) n (V:(real^2)view)
    (WC:bool#rh_fan_bin#rh_fan_bin#rh_fan_bin->idx)
    (WD:idx->bool#rh_fan_bin#rh_fan_bin#rh_fan_bin)
    (G:bool->(int)rh_resonance_branch) (pm:bool->idx->num->num)
      (out:num->idx->int).
     (!t. t IN (:bool) CROSS rh_resonance_extract_triples p ==> WD (WC t) = t)
       /\
     (!j e. j < n /\ e IN rh_view_carrier V
            ==> out j e =
                isum (:bool) (\b. rh_resonance_scramble (pm b)
                   (rh_resonance_branch_out integer_ring p (G b)
                      (rh_resonance_params_k p)) j e))
     ==> !j e. j < n /\ e IN rh_view_carrier V
            ==> out j e =
                isum (IMAGE WC ((:bool) CROSS rh_resonance_extract_triples p))
                  (\i. rh_resonance_scramble (pm (FST (WD i)))
                         (rh_resonance_branch_w (G (FST (WD i))) (FST (SND (WD
                           i)))
                            (FST (SND (SND (WD i)))) (SND (SND (SND (WD i))))) j
                              e)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand) ISUM_IMAGE (rand w))) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[o_DEF] THEN
  TRANS_TAC EQ_TRANS
   `isum ((:bool) CROSS rh_resonance_extract_triples p)
      (\t. rh_resonance_scramble (pm (FST t))
             (rh_resonance_branch_w (G (FST t)) (FST (SND t))
                (FST (SND (SND t))) (SND (SND (SND t)))) j (e:idx))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC ISUM_EQ THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]] THEN
  TRANS_TAC EQ_TRANS
   `isum (:bool) (\b. isum (rh_resonance_extract_triples p)
       (\t. rh_resonance_scramble (pm b)
              (rh_resonance_branch_w (G b) (FST t) (FST (SND t)) (SND (SND t)))
              j (e:idx)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `b:bool` THEN DISCH_THEN(K ALL_TAC) THEN
    REWRITE_TAC[rh_resonance_scramble; rh_resonance_branch_out; INTEGER_RING_SUM;
      RH_RESONANCE_EXTRACT_OUT_EQ] THEN
    MATCH_MP_TAC ISUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM];
    ALL_TAC] THEN
  SIMP_TAC[ISUM_ISUM_PRODUCT; FINITE_BOOL; RH_RESONANCE_EXTRACT_FINITE;
    GSYM CROSS] THEN
  MATCH_MP_TAC ISUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM]);;

let RH_RESONANCE_EXTRACT_OF_PACKETS = prove
 (`!q (p:num#real) (V:(real^2)view) n m C (walls:rh_fan_bin->real^2->bool)
    (G:bool->(int)rh_resonance_branch) (pm:bool->idx->num->num)
      (out:num->idx->int)
    (kty:K->bool) (bty:B->bool).
        rh_resonance_params q p /\ rh_resonance_params_k p = q /\
        rh_resonance_params_b p pow 2000 <= &m pow C /\
        rh_resonance_walls p walls /\
        (!b i. i IN rh_resonance_params_bin p
               ==> rh_resonance_held V (walls i) n (rh_resonance_branch_x (G b)
                 i)) /\
        (!b i. i IN rh_resonance_params_bin p
               ==> rh_resonance_held V (walls i) n (rh_resonance_branch_y (G b)
                 i)) /\
        (!b i i' i''. i IN rh_resonance_params_bin p /\ i' IN
          rh_resonance_params_bin p /\ i'' IN rh_resonance_params_bin p
               ==> rh_resonance_held V (walls i'') n
                     (rh_resonance_branch_w (G b) i i' i'')) /\
        (!b. rh_view_holds_on (rh_view_center V) (rh_resonance_params_s p) (pm
          b)) /\
        (!b e. e IN rh_view_carrier V ==> pm b e permutes {j | j < n}) /\
        (!b i i' a e. i IN rh_resonance_params_bin p /\ i' IN
          rh_resonance_params_bin p /\ a < n /\
                      e IN rh_view_carrier V
               ==> isum (rh_resonance_params_bin p) (\i''. rh_resonance_branch_w
                 (G b) i i' i'' a e) =
                   rh_resonance_branch_x (G b) i a e * rh_resonance_branch_y (G
                     b) i' a e) /\
        (!b i j e. i IN rh_resonance_params_bin p /\ j < n /\ e IN
          rh_view_carrier V
               ==> rh_width_le (rh_resonance_branch_x (G b) i j e) (log(&m) pow
                 C)) /\
        (!b i j e. i IN rh_resonance_params_bin p /\ j < n /\ e IN
          rh_view_carrier V
               ==> rh_width_le (rh_resonance_branch_y (G b) i j e) (log(&m) pow
                 C)) /\
        (!j e. j < n /\ e IN rh_view_carrier V
               ==> out j e =
                   isum (:bool) (\b. rh_resonance_scramble (pm b)
                     (rh_resonance_branch_out integer_ring p (G b)
                        (rh_resonance_params_k p)) j e))
        ==> ?S. rh_resonance_seed_bank_raw n S q m C V out kty bty`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_CHOOSE_THEN `KC:bool#rh_fan_bin->idx`
   (X_CHOOSE_THEN `WC:bool#rh_fan_bin#rh_fan_bin#rh_fan_bin->idx`
     (X_CHOOSE_THEN `KD:idx->bool#rh_fan_bin`
       (X_CHOOSE_THEN `WD:idx->bool#rh_fan_bin#rh_fan_bin#rh_fan_bin`
          (fun th -> STRIP_ASSUME_TAC th THEN STRIP_ASSUME_TAC(REWRITE_RULE
            [FORALL_PAIR_THM; RH_RESONANCE_EXTRACT_MEM_KEYS;
             RH_RESONANCE_EXTRACT_MEM_CROSS] th)))))
   (SPEC_ALL RH_RESONANCE_EXTRACT_CODE_EXISTS) THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_EXTRACT_SEED_M) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC `rh_resonance_seed_bank_mk (rh_resonance_params_b p pow 210)
     (IMAGE (KC:bool#rh_fan_bin->idx) (rh_resonance_extract_keys p))
     (IMAGE (WC:bool#rh_fan_bin#rh_fan_bin#rh_fan_bin->idx)
            ((:bool) CROSS rh_resonance_extract_triples p))
     (\a. KC (FST (WD a), FST (SND (WD a))))
     (\a. rh_resonance_params_bin_lo p (SND (KD a)),
          rh_resonance_params_bin_hi p (SND (KD a)))
     (\a. rh_resonance_params_bin_lo p (FST (SND (SND (WD a)))),
          rh_resonance_params_bin_hi p (FST (SND (SND (WD a)))))
     (\a. rh_resonance_params_bin_lo p (SND (SND (SND (WD a)))),
          rh_resonance_params_bin_hi p (SND (SND (SND (WD a)))))
     (\a. walls (SND (KD a)))
     (\a. walls (FST (SND (SND (WD a)))))
     (\a. rh_resonance_branch_x (G (FST (KD a))) (SND (KD a)))
     (\a. rh_resonance_branch_y (G (FST (WD a))) (FST (SND (SND (WD a)))))
     (\a. rh_resonance_branch_w (G (FST (WD a))) (FST (SND (WD a)))
            (FST (SND (SND (WD a)))) (SND (SND (SND (WD a)))))
     (\a. pm (FST (WD a)))` THEN
  REWRITE_TAC[rh_resonance_seed_bank_raw; rh_resonance_seed_bank_valid_at;
    rh_resonance_seed_bank; rh_resonance_seed_bank_raw_z;
    rh_resonance_seed_bank_big_m; rh_resonance_seed_bank_big_x;
    rh_resonance_seed_bank_big_w; rh_resonance_seed_bank_key;
    rh_resonance_seed_bank_ix; rh_resonance_seed_bank_iy; rh_resonance_seed_bank_iw;
    rh_resonance_seed_bank_ux; rh_resonance_seed_bank_uy; rh_resonance_seed_bank_x;
    rh_resonance_seed_bank_y; rh_resonance_seed_bank_w; rh_resonance_seed_bank_perm;
    IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE; FORALL_PAIR_THM;
    RH_RESONANCE_EXTRACT_MEM_KEYS; RH_RESONANCE_EXTRACT_MEM_CROSS] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[FINITE_IMAGE; RH_RESONANCE_EXTRACT_FINITE];
    SIMP_TAC[FINITE_IMAGE; RH_RESONANCE_EXTRACT_FINITE];
    ASM_SMT_TAC[FUN_IN_IMAGE; RH_RESONANCE_EXTRACT_MEM_KEYS];
    ASM_SMT_TAC[RH_RESONANCE_EXTRACT_REG_CLOCK];
    ASM_SMT_TAC[RH_RESONANCE_EXTRACT_REG_CLOCK];
    ASM_SMT_TAC[rh_resonance_walls];
    ASM_SMT_TAC[rh_resonance_walls];
    ASM_SMT_TAC[];
    ASM_REWRITE_TAC[];
    ASM_SMT_TAC[];
    ASM_SMT_TAC[CARD_IMAGE_LE; RH_RESONANCE_EXTRACT_FINITE;
      RH_RESONANCE_EXTRACT_CARD_LE];
    ASM_SMT_TAC[CARD_IMAGE_LE; RH_RESONANCE_EXTRACT_FINITE;
      RH_RESONANCE_EXTRACT_CARD_LE];
    ASM_SMT_TAC[RH_RESONANCE_EXTRACT_TO_CLOCK];
    ASM_SMT_TAC[RH_RESONANCE_EXTRACT_REG_CLOCK];
    GEN_TAC THEN ASM_SIMP_TAC[RH_RESONANCE_EXTRACT_OVERLAP];
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[];
    ASM_SMT_TAC[rh_resonance_held];
    ASM_SMT_TAC[rh_resonance_held];
    ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    ASM_SMT_TAC[REAL_LE_RMUL; NORM_POS_LE; RH_RESONANCE_EXTRACT_REG_CLOCK;
      rh_resonance_walls; rh_resonance_params_bin_wall];
    ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    ASM_SMT_TAC[REAL_LE_RMUL; NORM_POS_LE; RH_RESONANCE_EXTRACT_REG_CLOCK;
      rh_resonance_walls; rh_resonance_params_bin_wall];
    ASM_SMT_TAC[rh_view_holds_on; RH_RESONANCE_PARAMS_SMUL_AXIS_MEM_S];
    ASM_SMT_TAC[rh_view_holds_on; RH_RESONANCE_PARAMS_NEG_SMUL_AXIS_MEM_S];
    REWRITE_TAC[IMP_IMP; GSYM RIGHT_FORALL_IMP_THM] THEN
    MATCH_MP_TAC RH_RESONANCE_EXTRACT_EQ THEN ASM_REWRITE_TAC[];
    ALL_TAC;
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  GEN_TAC THEN GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  X_GEN_TAC `w:rh_fan_bin` THEN REPEAT DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC RH_RESONANCE_EXTRACT_AGREE THEN
    MAP_EVERY EXISTS_TAC [`q:num`; `p:num#real`; `V:(real^2)view`; `n:num`;
      `walls:rh_fan_bin->real^2->bool`; `k:K ring`; `A:B ring`; `alg:K->B`] THEN
    ASM_SIMP_TAC[];
    ASM_SMT_TAC[RH_RESONANCE_EXTRACT_LOCALIZE; rh_resonance_held]]);;

let RH_RESONANCE_EXTRACT_ISUM_BOOL = prove
 (`!f:bool->int. isum (:bool) f = f T + f F`,
  SUBGOAL_THEN `(:bool) = {T,F}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNIV; IN_INSERT; NOT_IN_EMPTY; EXCLUDED_MIDDLE];
    SIMP_TAC[ISUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; INT_ADD_RID]]);;

let RH_RESONANCE_EXTRACT_FLIP_OUT = prove
 (`!(p:num#real) (g:(int)rh_resonance_branch) d a e.
        rh_resonance_branch_out integer_ring p
          (rh_resonance_branch_mk (rh_resonance_branch_x g)
             (\j a e. --(rh_resonance_branch_y g j a e))
             (\i j l a e. --(rh_resonance_branch_w g i j l a e))) d a e =
        --(rh_resonance_branch_out integer_ring p g d a e)`,
  REWRITE_TAC[rh_resonance_branch_out; rh_resonance_branch_w;
              INTEGER_RING_SUM; ISUM_NEG]);;

let RH_RESONANCE_FORK_FINAL_SEED = prove
 (`!q (p:num#real) (V:(real^2)view) n m C setup g h
    (kty:K->bool) (bty:B->bool).
        rh_resonance_params q p /\
        rh_resonance_setup (prod_ring integer_ring integer_ring) p V n setup /\
        rh_resonance_fork_final (prod_ring integer_ring integer_ring) p V n g
          setup /\
        rh_resonance_branch_narrow p n (rh_view_carrier V) (FST g) h /\
        rh_resonance_branch_narrow p n (rh_view_carrier V) (SND g) h /\
        h <= log(&m) pow C /\ rh_resonance_params_k p = q /\
        rh_resonance_params_b p pow 2000 <= &m pow C
        ==> ?S. rh_resonance_seed_bank_raw n S q m C V
                  (rh_resonance_lead
                     (rh_resonance_fork_raw
                        (prod_ring integer_ring integer_ring) p g
                        (rh_resonance_setup_ctrl setup)
                        (rh_resonance_params_k p)))
                  kty bty`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_resonance_setup]) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `u:num->idx->int#int`
    (X_CHOOSE_THEN `a:num->idx->int#int`
      (X_CHOOSE_THEN `v:num->idx->int#int` STRIP_ASSUME_TAC)) o
    GEN_REWRITE_RULE I [rh_resonance_fork_final]) THEN
  SUBGOAL_THEN
   `rh_resonance_branch_typed (prod_ring integer_ring integer_ring) p
      (rh_view_carrier (V:(real^2)view)) n
      (FST (g:(int#int)rh_resonance_branch#(int#int)rh_resonance_branch)) /\
    rh_resonance_branch_typed (prod_ring integer_ring integer_ring) p
      (rh_view_carrier V) n (SND g)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_resonance_fork_valid; rh_resonance_branch_valid]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[rh_resonance_branch_narrow;
    rh_resonance_narrow]) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (REWRITE_RULE
   [RING_HOMOMORPHISM_FST; RH_VIEW_LE_REFL] (ISPECL
     [`prod_ring integer_ring integer_ring`; `integer_ring`;
      `FST:int#int->int`; `p:num#real`; `V:(real^2)view`;
      `V:(real^2)view`] RH_RESONANCE_FORK_VALID_MAP))) THEN
  REWRITE_TAC[rh_resonance_fork_valid; rh_resonance_fork_map;
              rh_resonance_setup_map; rh_resonance_setup_walls;
                rh_resonance_branch_valid; INTEGER_RING_SUM; INTEGER_RING] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC RH_RESONANCE_EXTRACT_OF_PACKETS THEN
  MAP_EVERY EXISTS_TAC
   [`p:num#real`;
    `rh_resonance_setup_walls (setup:(int#int)rh_resonance_setup)`;
    `\b. if b then rh_resonance_branch_map (FST:int#int->int)
                     (FST
                       (g:(int#int)rh_resonance_branch#(int#int)rh_resonance_branch))
         else rh_resonance_branch_mk
                (rh_resonance_branch_x (rh_resonance_branch_map
                  (FST:int#int->int) (SND g)))
                (\j a e. --(rh_resonance_branch_y
                              (rh_resonance_branch_map (FST:int#int->int) (SND
                                g)) j a e))
                (\i j l a e. --(rh_resonance_branch_w
                              (rh_resonance_branch_map (FST:int#int->int) (SND
                                g))
                              i j l a e))`;
    `\b. if b then rh_resonance_setup_ctrl (setup:(int#int)rh_resonance_setup)
         else (\e:idx. I:num->num)`] THEN
  ASM_REWRITE_TAC[FORALL_BOOL_THM; rh_resonance_branch_x;
                  rh_resonance_branch_y; rh_resonance_branch_w] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_HELD_MONO; RH_CELL_LE_SUP];
    ASM_SMT_TAC[RH_RESONANCE_HELD_MONO; RH_CELL_LE_SUP];
    ASM_SMT_TAC[RH_RESONANCE_HELD_MONO; RH_CELL_LE_SUP];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_RESONANCE_HELD_POSTCOMP THEN
    REWRITE_TAC[ETA_AX] THEN
    ASM_SMT_TAC[RH_RESONANCE_HELD_MONO; RH_CELL_LE_SUP];
    ASM_SMT_TAC[RH_RESONANCE_HELD_MONO; RH_CELL_LE_SUP];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_RESONANCE_HELD_POSTCOMP THEN
    REWRITE_TAC[ETA_AX] THEN
    ASM_SMT_TAC[RH_RESONANCE_HELD_MONO; RH_CELL_LE_SUP];
    REWRITE_TAC[rh_view_holds_on; RH_VIEW_HOLDS_CONST];
    REWRITE_TAC[PERMUTES_I];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ISUM_NEG; INT_MUL_RNEG];
    REWRITE_TAC[rh_resonance_branch_map; rh_resonance_branch_x;
      rh_resonance_sig_map] THEN ASM_SMT_TAC[RH_WIDTH_LE_MONO];
    REWRITE_TAC[rh_resonance_branch_map; rh_resonance_branch_x;
      rh_resonance_sig_map] THEN ASM_SMT_TAC[RH_WIDTH_LE_MONO];
    REWRITE_TAC[rh_resonance_branch_map; rh_resonance_branch_y;
      rh_resonance_sig_map] THEN ASM_SMT_TAC[RH_WIDTH_LE_MONO];
    REWRITE_TAC[rh_resonance_branch_map; rh_resonance_branch_y;
      rh_resonance_sig_map] THEN ASM_SMT_TAC[RH_WIDTH_LE_NEG; RH_WIDTH_LE_MONO];
    REPEAT STRIP_TAC THEN REWRITE_TAC[RH_RESONANCE_EXTRACT_ISUM_BOOL] THEN
    MP_TAC(ISPECL [`prod_ring integer_ring integer_ring`; `integer_ring`;
                   `FST:int#int->int`; `p:num#real`;
                   `rh_view_carrier (V:(real^2)view)`; `n:num`;
                   `g:(int#int)rh_resonance_branch#(int#int)rh_resonance_branch`;
                   `rh_resonance_setup_ctrl
                     (setup:(int#int)rh_resonance_setup)`;
                   `q:num`; `j:num`; `e:idx`]
           RH_RESONANCE_FORK_MAP_RAW) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[RING_HOMOMORPHISM_FST]; ALL_TAC] THEN
    REWRITE_TAC[rh_resonance_sig_map; rh_resonance_lead; rh_resonance_fork_raw;
      rh_resonance_fork_map; INTEGER_RING_SUB; rh_resonance_scramble; INVERSE_I;
      I_THM; RH_RESONANCE_EXTRACT_FLIP_OUT] THEN INT_ARITH_TAC]);;
