(* ========================================================================= *)
(* Uniform fixed-length signed binary expansion of integers of bounded log   *)
(* width, and its existence for all large B.                                 *)
(*                                                                           *)
(* Encoding (K = Q, so the ring of integers is Z and the width bound is      *)
(* rh_width_le of RH/rh_primes_digit_defs.ml). The data of an expansion      *)
(* are J:idx->bool (the index set, a finite set of the universal index type  *)
(* of Tensor/tr_basic.ml, so that products of index sets can be formed),     *)
(* bit:idx->int->int and c:idx->int, with the predicate                      *)
(* rh_clock_bits_expansion B J bit c: J is finite; the bits are 0 or 1 (for  *)
(* indices in J); CARD J is at most B^3; every x of log width at most B is   *)
(* the sum of the c i times bit i x (the sum is isum over J); the c i have   *)
(* log width at most B^2.                                                    *)
(*                                                                           *)
(* In RH_CLOCK_BITS_EXPANSION, for all large B is written with an explicit   *)
(* threshold B0. The lemmas on the binary digits are internal.               *)
(*                                                                           *)
(* Priority: prioritize_real; integers are typed.                            *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_primes_digit_defs.ml";;
needs "RH/rh_primes_digit_width.ml";;
needs "Tensor/tr_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_clock_bits_expansion = new_definition
 `rh_clock_bits_expansion (B:num) (J:idx->bool) (bit:idx->int->int)
                          (c:idx->int) <=>
        FINITE J /\
        (!i x. i IN J ==> bit i x = &0 \/ bit i x = &1) /\
        CARD J <= B EXP 3 /\
        (!x. rh_width_le x (&B) ==> isum J (\i. c i * bit i x) = x) /\
        (!i. i IN J ==> rh_width_le (c i) (&B pow 2))`;;

let RH_CLOCK_BITS_ISUM_DIGITS = prove
 (`!L n. isum {k | k < L} (\k. (&2:int) pow k * &((n DIV 2 EXP k) MOD 2)) =
         &(n MOD (2 EXP L))`,
  INDUCT_TAC THENL
   [REWRITE_TAC[LT; EMPTY_GSPEC; ISUM_CLAUSES; EXP; MOD_1];
    GEN_TAC THEN
    SUBGOAL_THEN `{k | k < SUC L} = L INSERT {k | k < L}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM] THEN ARITH_TAC;
      ALL_TAC] THEN
    SIMP_TAC[ISUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL] THEN
    ASM_SMT_TAC[EXP; MOD_MULT_MOD; INT_OF_NUM_POW]]);;

let RH_CLOCK_BITS_IXN_SELECT = prove
 (`!k. (@k'. Ixn k = Ixn k') = k`,
  ASM_SMT_TAC[]);;

let RH_CLOCK_BITS_EXP_1_BOUNDS = prove
 (`&27 / &10 < exp(&1) /\ exp(&1) < &3`,
  MP_TAC E_APPROX_32 THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC);;

let RH_CLOCK_BITS_EXP_LT_16 = prove
 (`!B. ~(B = 0) ==> exp(&B) < &2 pow (4 * B)`,
  REPEAT STRIP_TAC THEN
  ASM_SMT_TAC[REAL_EXP_N; REAL_POW_POW; REAL_POW_LT2; RH_CLOCK_BITS_EXP_1_BOUNDS]);;

let RH_CLOCK_BITS_POW2_LE = prove
 (`!B k. 3 <= B /\ k <= 4 * B ==> &2 pow k <= exp(&B pow 2)`,
  REPEAT STRIP_TAC THEN TRANS_TAC REAL_LE_TRANS `&2 pow (4 * B)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_POW_POW] THEN
  CONV_TAC(LAND_CONV(LAND_CONV REAL_RAT_REDUCE_CONV)) THEN
  ASM_SIMP_TAC[REAL_POW_2; REAL_EXP_N] THEN
  MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `exp(&1) pow 3` THEN CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `(&27 / &10) pow 3` THEN
    CONJ_TAC THENL
     [CONV_TAC REAL_RAT_REDUCE_CONV;
      MATCH_MP_TAC REAL_POW_LE2 THEN MP_TAC RH_CLOCK_BITS_EXP_1_BOUNDS THEN
      REAL_ARITH_TAC];
    ASM_SMT_TAC[REAL_EXP_N; REAL_POW_MONO; RH_CLOCK_BITS_EXP_1_BOUNDS]]);;

let RH_CLOCK_BITS_POS_PART_LT = prove
 (`!B x. ~(B = 0) /\ abs(real_of_int x) <= exp(&B)
         ==> num_of_int(max x (&0)) < 2 EXP (4 * B) /\
             num_of_int(max (--x) (&0)) < 2 EXP (4 * B)`,
  ASM_SMT_TAC[RH_CLOCK_BITS_EXP_LT_16; REAL_OF_NUM_POW]);;

let RH_CLOCK_BITS_EXPANSION = prove
 (`?B0. !B. B0 <= B ==> ?J bit c. rh_clock_bits_expansion B J bit c`,
  EXISTS_TAC `3` THEN X_GEN_TAC `B:num` THEN DISCH_TAC THEN
  EXISTS_TAC `IMAGE Ixn {k | k < 4 * B} UNION
              IMAGE (\k. Ixn(k + 4 * B)) {k | k < 4 * B}` THEN
  EXISTS_TAC `\(i:idx) (x:int).
     &((num_of_int(if (@k. i = Ixn k) < 4 * B then max x (&0)
                   else max (--x) (&0)) DIV
        2 EXP (if (@k. i = Ixn k) < 4 * B then (@k. i = Ixn k)
               else (@k. i = Ixn k) - 4 * B)) MOD 2):int` THEN
  EXISTS_TAC `\i:idx. if (@k. i = Ixn k) < 4 * B then (&2:int) pow (@k. i = Ixn k)
                      else --((&2:int) pow ((@k. i = Ixn k) - 4 * B))` THEN
  REWRITE_TAC[rh_clock_bits_expansion] THEN
  SUBGOAL_THEN `DISJOINT (IMAGE Ixn {k | k < 4 * B})
                         (IMAGE (\k. Ixn(k + 4 * B)) {k | k < 4 * B})`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[DISJOINT; IN_IMAGE];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_IN_UNION; FORALL_IN_IMAGE; IN_ELIM_THM;
              RH_CLOCK_BITS_IXN_SELECT] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[FINITE_UNION; FINITE_IMAGE; FINITE_NUMSEG_LT];
    ASM_SMT_TAC[];
    W(MP_TAC o PART_MATCH (lhand o rand) CARD_UNION o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT; GSYM DISJOINT];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; injectivity "idx"; ARITH_RULE `k + n = k' + n <=> k = k':num`;
    CARD_IMAGE_INJ; CARD_NUMSEG_LT] THEN
  TRANS_TAC LE_TRANS `((B:num) * B) * B` THEN CONJ_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `9 * (B:num) <= (B * B) * B ==> 4 * B + 4 * B <= (B * B) * B`) THEN
    REWRITE_TAC[LE_MULT_RCANCEL] THEN DISJ1_TAC THEN
    MP_TAC(SPECL [`3`; `B:num`; `3`; `B:num`] LE_MULT2) THEN ASM_SIMP_TAC[] THEN
    ARITH_TAC;
    REWRITE_TAC[num_CONV `3`; num_CONV `2`; num_CONV `1`; EXP; MULT_CLAUSES] THEN
    ARITH_TAC];
    X_GEN_TAC `x:int` THEN REWRITE_TAC[rh_width_le] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL RH_CLOCK_BITS_POS_PART_LT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; STRIP_TAC] THEN
  ASM_SIMP_TAC[ISUM_UNION; FINITE_IMAGE; FINITE_NUMSEG_LT; ISUM_IMAGE; injectivity "idx";
    ARITH_RULE `k + n = k' + n <=> k = k':num`] THEN
  REWRITE_TAC[o_DEF; RH_CLOCK_BITS_IXN_SELECT] THEN
  TRANS_TAC EQ_TRANS
   `isum {k | k < 4 * B}
      (\k. (&2:int) pow k * &((num_of_int(max x (&0)) DIV 2 EXP k) MOD 2)) +
    isum {k | k < 4 * B}
      (\k. --((&2:int) pow k *
              &((num_of_int(max (--x) (&0)) DIV 2 EXP k) MOD 2)))` THEN
  CONJ_TAC THENL
   [BINOP_TAC THEN MATCH_MP_TAC ISUM_EQ THEN ASM_SMT_TAC[];
    ASM_SIMP_TAC[ISUM_NEG; RH_CLOCK_BITS_ISUM_DIGITS; MOD_LT; INT_OF_NUM_OF_INT;
      INT_ARITH `&0 <= max x (&0):int`] THEN
    INT_ARITH_TAC];
    ASM_SMT_TAC[rh_width_le; REAL_ABS_POW; RH_CLOCK_BITS_POW2_LE];
    ASM_SMT_TAC[rh_width_le; int_pow_th; int_of_num_th; REAL_ABS_NEG; REAL_ABS_POW;
      RH_CLOCK_BITS_POW2_LE]]);;
