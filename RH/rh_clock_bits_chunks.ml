(* ========================================================================= *)
(* Frequency bands for the high-digit low signals: one low signal per clock  *)
(* bit and per chunk; the dilation l in the tag test selects a chunk, for    *)
(* which the scale condition forces l times s into the low band (band (a)    *)
(* of the ERH paper, with ratio 16 for the chunks).                          *)
(*                                                                           *)
(* Encoding. Chunks are naturals i. The start of a chunk and its frequency   *)
(* are rh_clock_bits_chunk_start p u i and rh_clock_bits_freq p u i. The     *)
(* theorems assume rh_clock_params p. RH_CLOCK_BITS_FREQ_POS and             *)
(* RH_CLOCK_BITS_INV_FREQ_LE hold for every natural i;                       *)
(* RH_CLOCK_BITS_EXISTS_GOOD_FREQ gives i < rh_clock_params_big_b p.         *)
(* RH_CLOCK_BITS_EXISTS_CHUNK is an internal lemma.                          *)
(*                                                                           *)
(* Priority: prioritize_real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_clock_params.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_clock_bits_chunk_start = new_definition
 `rh_clock_bits_chunk_start (p:rh_clock_params) (u:real) (i:num) =
        &16 pow i / u`;;

let rh_clock_bits_freq = new_definition
 `rh_clock_bits_freq (p:rh_clock_params) (u:real) (i:num) =
        (rh_clock_bits_chunk_start p u i * rh_clock_params_a p) / &8`;;

let RH_CLOCK_BITS_PARAMS = prove
 (`!p. rh_clock_params p
       ==> &1000000 <= &(rh_clock_params_q p) /\
           &(rh_clock_params_q p) <= &(rh_clock_params_big_b p) /\
           &(rh_clock_params_big_b p) <= &(rh_clock_params_m p) /\
           &1000 * &(rh_clock_params_q p) <= rh_clock_params_big_m p /\
           &(rh_clock_params_m p) <= exp(&(rh_clock_params_big_b p)) /\
           &(rh_clock_params_k p) =
           &4 * &(rh_clock_params_m p) * &(rh_clock_params_big_b p)`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP RH_CLOCK_PARAMS_BOUNDS) THEN
  REWRITE_TAC[rh_clock_params_k; REAL_OF_NUM_MUL; REAL_OF_NUM_LE] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  TRANS_TAC LE_TRANS `rh_clock_params_big_b p EXP 500` THEN ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM EXP_1] THEN REWRITE_TAC[LE_EXP] THEN
  ASM_ARITH_TAC);;

let RH_CLOCK_BITS_A_POS = prove
 (`!p. rh_clock_params p
       ==> &0 < &(rh_clock_params_q p) /\ &0 < &(rh_clock_params_big_b p) /\
           &1 <= &(rh_clock_params_m p) /\ &0 < &(rh_clock_params_k p) /\
           &0 < rh_clock_params_a p`,
  ASM_SMT_TAC[RH_CLOCK_BITS_PARAMS; REAL_LT_MUL; rh_clock_params_a; REAL_LT_DIV]);;

let RH_CLOCK_BITS_FREQ_POS = prove
 (`!p u i. rh_clock_params p /\ &0 < u ==> &0 < rh_clock_bits_freq p u i`,
  ASM_SMT_TAC[RH_CLOCK_BITS_A_POS; rh_clock_bits_freq; rh_clock_bits_chunk_start;
    REAL_LT_DIV; REAL_LT_MUL; REAL_POW_LT]);;

let RH_CLOCK_BITS_EXP_1_SQ = prove
 (`exp(&1) pow 2 < &16`,
  MP_TAC E_APPROX_32 THEN REWRITE_TAC[REAL_POW_2] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN DISCH_TAC THEN
  TRANS_TAC REAL_LET_TRANS `&3 * &3` THEN
  CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
                  REAL_ARITH_TAC]);;

let RH_CLOCK_BITS_EXISTS_CHUNK = prove
 (`!x. &1 <= x ==> ?i. &16 pow i <= x /\ x < &16 pow (SUC i)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`&16`; `x:real`] REAL_ARCH_POW) THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  ASM_CASES_TAC `n = 0` THENL
   [UNDISCH_TAC `x < &16 pow n` THEN
    ASM_REWRITE_TAC[real_pow; GSYM REAL_NOT_LE];
    ALL_TAC] THEN
  EXISTS_TAC `n - 1` THEN
  ASM_SMT_TAC[]);;

let RH_CLOCK_BITS_EXISTS_GOOD_FREQ = prove
 (`!p u l.
        rh_clock_params p /\ &0 < u /\ u <= &(rh_clock_params_m p) /\
        &1 / u <= l /\ l <= u
        ==> ?i. i < rh_clock_params_big_b p /\
                !s. rh_clock_params_a p / &4 <= s /\
                    s <= &8 * rh_clock_params_b p
                    ==> rh_clock_bits_freq p u i < l * s /\
                        l * s < &(rh_clock_params_q p) * rh_clock_bits_freq p u i /\
                        &1 < rh_clock_params_v p * s`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_BITS_PARAMS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_BITS_A_POS) THEN
  SUBGOAL_THEN `&1 <= l * u` ASSUME_TAC THENL
   [UNDISCH_TAC `&1 / u <= l` THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < l` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_DIV];
    ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC o
    MATCH_MP RH_CLOCK_BITS_EXISTS_CHUNK) THEN
  EXISTS_TAC `i:num` THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM NOT_LE] THEN DISCH_TAC THEN
    SUBGOAL_THEN `&16 pow (rh_clock_params_big_b p) <= l * u` MP_TAC THENL
     [ASM_SMT_TAC[REAL_POW_MONO];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_NOT_LE] THEN MATCH_MP_TAC REAL_LET_TRANS THEN
    EXISTS_TAC `exp(&(rh_clock_params_big_b p)) * exp(&(rh_clock_params_big_b p))` THEN
    ASM_SMT_TAC[REAL_LE_MUL2; REAL_POW_2; REAL_EXP_N; REAL_POW_POW;
      REAL_POW_LT2; RH_CLOCK_BITS_EXP_1_SQ; REAL_LE_POW_2];
    ALL_TAC] THEN
  X_GEN_TAC `s:real` THEN STRIP_TAC THEN
  ABBREV_TAC `X = rh_clock_bits_chunk_start p u i` THEN
  SUBGOAL_THEN `&0 < X /\ X <= l /\ l < &16 * X` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "X" THEN REWRITE_TAC[rh_clock_bits_chunk_start] THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_POW_LT; REAL_ARITH `&0 < &16`;
                 REAL_LE_LDIV_EQ] THEN
    REWRITE_TAC[real_div; REAL_MUL_ASSOC] THEN
    REWRITE_TAC[GSYM real_div] THEN
    ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN
    ASM_SMT_TAC[real_pow];
    ALL_TAC] THEN
  ASM_SIMP_TAC[rh_clock_bits_freq] THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `X * rh_clock_params_a p / &8 < X * s /\ X * s <= l * s`
    MP_TAC THENL
     [ASM_SMT_TAC[REAL_LT_LMUL; REAL_LE_RMUL];
      REAL_ARITH_TAC];
    SUBGOAL_THEN `&1024 * rh_clock_params_b p <=
                  &(rh_clock_params_q p) * rh_clock_params_a p`
    ASSUME_TAC THENL
     [REWRITE_TAC[rh_clock_params_a; rh_clock_params_b] THEN
      SUBGOAL_THEN
       `&(rh_clock_params_q p) *
        &1 / (&10 * &(rh_clock_params_q p) * &(rh_clock_params_k p)) -
        &1024 * &10 / (&(rh_clock_params_q p) * &(rh_clock_params_k p)) =
        (&(rh_clock_params_q p) - &102400) /
        (&10 * &(rh_clock_params_q p) * &(rh_clock_params_k p))`
      MP_TAC THENL
       [UNDISCH_TAC `&0 < &(rh_clock_params_q p)` THEN
        UNDISCH_TAC `&0 < &(rh_clock_params_k p)` THEN CONV_TAC REAL_FIELD;
        ALL_TAC] THEN
      ASM_SMT_TAC[REAL_LE_DIV; REAL_LE_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN `l * s < (&16 * X) * s /\
                  (&16 * X) * s <= (&16 * X) * (&8 * rh_clock_params_b p) /\
                  X * (&1024 * rh_clock_params_b p) <=
                  X * (&(rh_clock_params_q p) * rh_clock_params_a p)`
    MP_TAC THENL
     [ASM_SMT_TAC[REAL_LT_RMUL; REAL_LE_LMUL];
      REAL_ARITH_TAC];
    REWRITE_TAC[rh_clock_params_v] THEN
    ABBREV_TAC `V = (&(rh_clock_params_m p) * rh_clock_params_big_m p) pow 40` THEN
    SUBGOAL_THEN `&40 * &(rh_clock_params_q p) * &(rh_clock_params_k p) < V`
    ASSUME_TAC THENL
     [EXPAND_TAC "V" THEN
      ABBREV_TAC `Y = &(rh_clock_params_m p) * rh_clock_params_big_m p` THEN
      SUBGOAL_THEN `&1000 * &(rh_clock_params_q p) * &(rh_clock_params_m p) <= Y`
      ASSUME_TAC THENL
       [EXPAND_TAC "Y" THEN ONCE_REWRITE_TAC[REAL_ARITH
         `&1000 * q * m = m * (&1000 * q)`] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `&1 <= Y` ASSUME_TAC THENL
       [MATCH_MP_TAC REAL_LE_TRANS THEN
        EXISTS_TAC `&1000 * &(rh_clock_params_q p) * &(rh_clock_params_m p)` THEN
        ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `&1 <= &(rh_clock_params_q p) * &(rh_clock_params_m p)`
        MP_TAC THENL
         [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
          MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
          REAL_ARITH_TAC];
        ALL_TAC] THEN
      TRANS_TAC REAL_LTE_TRANS `Y pow 2` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LTE_TRANS THEN
        EXISTS_TAC `(&1000 * &(rh_clock_params_q p) * &(rh_clock_params_m p)) pow 2` THEN
        CONJ_TAC THENL
         [ASM_REWRITE_TAC[REAL_POW_2] THEN
          SUBGOAL_THEN
           `&40 * &(rh_clock_params_q p) *
            &4 * &(rh_clock_params_m p) * &(rh_clock_params_big_b p) <=
            &160 * (&(rh_clock_params_q p) * &(rh_clock_params_m p) *
                    &(rh_clock_params_m p))`
          MP_TAC THENL
           [ONCE_REWRITE_TAC[REAL_ARITH
             `&40 * q * &4 * m * b = (&160 * q * m) * b`] THEN
            ONCE_REWRITE_TAC[REAL_ARITH
             `&160 * (q * m * m') = (&160 * q * m) * m'`] THEN
            ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_MUL];
            ALL_TAC] THEN
          SUBGOAL_THEN
           `&160 * (&(rh_clock_params_q p) * &(rh_clock_params_m p) *
                    &(rh_clock_params_m p)) <
            (&1000000 * &(rh_clock_params_q p)) *
            (&(rh_clock_params_q p) * &(rh_clock_params_m p) *
             &(rh_clock_params_m p))`
          MP_TAC THENL
           [ASM_SMT_TAC[REAL_LT_RMUL; REAL_LT_MUL];
            REAL_ARITH_TAC];
          ASM_SMT_TAC[REAL_POW_LE2; REAL_LE_MUL]];
        MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `rh_clock_params_a p / &4 =
                  inv(&40 * &(rh_clock_params_q p) * &(rh_clock_params_k p))`
    ASSUME_TAC THENL
     [REWRITE_TAC[rh_clock_params_a] THEN
      UNDISCH_TAC `&0 < &(rh_clock_params_q p)` THEN
      UNDISCH_TAC `&0 < &(rh_clock_params_k p)` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LTE_TRANS THEN
    EXISTS_TAC `V * inv(&40 * &(rh_clock_params_q p) * &(rh_clock_params_k p))` THEN
    ASM_SMT_TAC[real_div; REAL_LT_RDIV_EQ; REAL_LE_LMUL; REAL_LT_MUL]]);;

let RH_CLOCK_BITS_INV_FREQ_LE = prove
 (`!p u i.
        rh_clock_params p /\ &0 < u
        ==> inv(rh_clock_bits_freq p u i) <=
            &(rh_clock_params_m p) * &(rh_clock_params_big_b p) pow 3 * u`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_BITS_PARAMS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_BITS_A_POS) THEN
  SUBGOAL_THEN `&1 <= &16 pow i` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE_1 THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `inv(rh_clock_bits_freq p u i) =
    (&80 * &(rh_clock_params_q p) * &(rh_clock_params_k p) * u) / &16 pow i`
  SUBST1_TAC THENL
   [REWRITE_TAC[rh_clock_bits_freq; rh_clock_bits_chunk_start;
                rh_clock_params_a] THEN
    UNDISCH_TAC `&1 <= &16 pow i` THEN UNDISCH_TAC `&0 < u` THEN
    UNDISCH_TAC `&0 < &(rh_clock_params_q p)` THEN
    UNDISCH_TAC `&0 < &(rh_clock_params_k p)` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `&80 * &(rh_clock_params_q p) * &(rh_clock_params_k p) * u` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&1 <= x ==> &0 < x`] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
    ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_MUL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&320 * &(rh_clock_params_q p) <=
                &(rh_clock_params_big_b p) pow 2`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_POW_2; REAL_LE_MUL2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&(rh_clock_params_m p) * &(rh_clock_params_big_b p) pow 3 * u -
    &80 * &(rh_clock_params_q p) *
    (&4 * &(rh_clock_params_m p) * &(rh_clock_params_big_b p)) * u =
    (&(rh_clock_params_m p) * &(rh_clock_params_big_b p) * u) *
    (&(rh_clock_params_big_b p) pow 2 - &320 * &(rh_clock_params_q p))`
  MP_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_MUL]);;
