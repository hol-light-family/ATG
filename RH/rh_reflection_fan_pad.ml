(* ========================================================================= *)
(* A finite padding group for the integer split, for K = Q: bounded-width    *)
(* pads with a small-loss alphabet, and their existence for all large Q.     *)
(*                                                                           *)
(* Encoding (K = Q: the ring of integers is Z and the width bound is         *)
(* rh_width_le of RH/rh_primes_digit_defs.ml). A pad has two alphabets:      *)
(* the finite abelian group G and the finite set H. The file that uses the   *)
(* pads (RH/rh_reflection_fan_binary.ml) puts views and shares on them,      *)
(* which have idx-coded data (RH/rh_label_shares.ml), so G is an abelian     *)
(* group G:idx group with finite carrier and H a finite set H:idx->bool.     *)
(* The data red, rep and tag are functions red:int->idx, rep:idx->int,       *)
(* tag:int->idx, and the predicate rh_fan_pad Q h G H red rep tag is: G      *)
(* abelian with finite carrier, H finite, red a group homomorphism from      *)
(* integer_group (the additive group of Z) to G, tag maps into H, then the   *)
(* conditions: red (rep g) = g, tag is injective on the differences          *)
(* x - rep g, the bounds for log (CARD (group_carrier G)) and                *)
(* log (CARD H), and the width bounds for rep g and for x - rep g, for       *)
(* elements g, g' of the carrier of G. RH_FAN_PADS_EXIST has an existential  *)
(* pad.                                                                      *)
(*                                                                           *)
(* The other theorems RH_FAN_PAD_... are lemmas of the proof of              *)
(* RH_FAN_PADS_EXIST: numerical estimates for the logarithms and the         *)
(* widths, and the segment of the integers 0 .. L - 1 (RH_FAN_PAD_NAT_NEAR,  *)
(* _POW_GE, _LOG_L and _INT_SEG_CARD are also used in                        *)
(* RH/erh_reflection_fan_pad.ml, the general version).                       *)
(*                                                                           *)
(* Priority: prioritize_real; integers and idx codes are typed.              *)
(* ========================================================================= *)
(* Pruned for this repository: 11 of the 12 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Library/grouptheory.ml";;
needs "Tensor/tr_basic.ml";;
needs "RH/rh_primes_digit_width.ml";;

prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_fan_pad = new_definition
 `rh_fan_pad (Q:real) (h:real) (G:idx group) (H:idx->bool) (red:int->idx)
             (rep:idx->int) (tag:int->idx) <=>
        abelian_group G /\ FINITE (group_carrier G) /\ FINITE H /\
        group_homomorphism (integer_group,G) red /\
        (!x. tag x IN H) /\
        (!g. g IN group_carrier G ==> red (rep g) = g) /\
        (!x y g g'. rh_width_le x h /\ rh_width_le y h /\
                    g IN group_carrier G /\ g' IN group_carrier G /\
                    tag (x - rep g) = tag (y - rep g')
                    ==> x - rep g = y - rep g') /\
        log(&(CARD (group_carrier G))) <= Q pow 6 /\
        log(&(CARD H)) <= log(&(CARD (group_carrier G))) + &1 / Q pow 496 /\
        (!g. g IN group_carrier G
             ==> rh_width_le (rep g) (h + &1000 * log Q)) /\
        (!x g. rh_width_le x h /\ g IN group_carrier G
               ==> rh_width_le (x - rep g) (h + &1000 * log Q))`;;

let RH_FAN_PAD_NAT_NEAR = prove
 (`!x. &0 <= x ==> ?n. x <= &n /\ &n <= x + &1`,
  REPEAT STRIP_TAC THEN MP_TAC(SPEC `x:real` REAL_ARCH_SIMPLE) THEN
  GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
  ASM_SMT_TAC[REAL_OF_NUM_SUB]);;

let RH_FAN_PAD_EXP_LOG_POW = prove
 (`!Q h n. &0 < Q ==> exp(h + &n * log Q) = exp h * Q pow n`,
  SIMP_TAC[REAL_EXP_ADD; REAL_EXP_N; EXP_LOG]);;

let RH_FAN_PAD_POW_GE = prove
 (`!Q n. &1000 <= Q /\ 1 <= n ==> &1000 <= Q pow n`,
  ASM_SMT_TAC[REAL_POW_MONO]);;

let RH_FAN_PAD_LOG_L = prove
 (`!Q h L. &1000 <= Q /\ &1 <= &L /\ &L <= &4 * exp h * Q pow 497
           ==> log(&L) <= h + &499 * log Q`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Q` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `log(&4 * exp h * Q pow 497)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[LOG_MUL; REAL_LT_MUL; REAL_EXP_POS_LT; REAL_POW_LT;
               REAL_ARITH `&0 < &4`; LOG_POW; LOG_EXP] THEN
  SUBGOAL_THEN `log(&4) <= log(Q pow 2)` MP_TAC THENL
   [MATCH_MP_TAC LOG_MONO_LE_IMP THEN
    MP_TAC(SPECL [`Q:real`; `2`] RH_FAN_PAD_POW_GE) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REAL_ARITH_TAC;
    ASM_SIMP_TAC[LOG_POW] THEN REAL_ARITH_TAC]);;

let RH_FAN_PAD_LOG_G = prove
 (`!Q h. &1000 <= Q /\ h <= Q pow 4 ==> h + &499 * log Q <= Q pow 6`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Q` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `log Q <= Q` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_IMP_LE THEN MATCH_MP_TAC LOG_LT_X THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `Q pow 6 = Q pow 4 * Q pow 2 /\ Q pow 4 = Q * Q pow 3`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[GSYM REAL_POW_ADD; GSYM(CONJUNCT2 real_pow)] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC(SPECL [`Q:real`; `3`] RH_FAN_PAD_POW_GE) THEN
  MP_TAC(SPECL [`Q:real`; `2`] RH_FAN_PAD_POW_GE) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `(Q * Q pow 3) * &2 <= (Q * Q pow 3) * Q pow 2 /\
                Q * &499 <= Q * Q pow 3`
  MP_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LMUL];
    ASM_REAL_ARITH_TAC]);;

let RH_FAN_PAD_LOG_H = prove
 (`!Q t L M. &1000 <= Q /\ &1 <= t /\ &3 * t * Q pow 497 <= &L /\
             &M <= &L + &2 * t + &1 /\ &1 <= &M
             ==> log(&M) <= log(&L) + &1 / Q pow 496`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Q /\ &0 < Q pow 496` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; MATCH_MP_TAC REAL_POW_LT] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= t * Q pow 497` ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    MP_TAC(SPECL [`Q:real`; `497`] RH_FAN_PAD_POW_GE) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&M <= &L * exp(&1 / Q pow 496)` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `&L * (&1 + &1 / Q pow 496)` THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN `&3 * t * Q <= &L * (&1 / Q pow 496)` MP_TAC THENL
       [SUBGOAL_THEN `&3 * t * Q = (&3 * t * Q pow 497) * (&1 / Q pow 496)`
        SUBST1_TAC THENL
         [SUBGOAL_THEN `Q pow 497 = Q pow 496 * Q` SUBST1_TAC THENL
           [
            REWRITE_TAC[REAL_MUL_SYM];
            ALL_TAC] THEN
          UNDISCH_TAC `&0 < Q pow 496` THEN CONV_TAC REAL_FIELD;
          ASM_SIMP_TAC[REAL_LE_RMUL; REAL_LE_DIV; REAL_POS; REAL_LT_IMP_LE]];
        SUBGOAL_THEN `t <= t * Q` MP_TAC THENL
         [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
          MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
          ASM_REAL_ARITH_TAC]];
      ASM_SMT_TAC[REAL_LE_LMUL; REAL_EXP_LE_X]];
    ALL_TAC] THEN
  ASM_SMT_TAC[LOG_MONO_LE_IMP; LOG_MUL; REAL_EXP_POS_LT; LOG_EXP]);;

let RH_FAN_PAD_WIDTHS = prove
 (`!Q h L. &1000 <= Q /\ &L <= &4 * exp h * Q pow 497
           ==> &L <= exp(h + &1000 * log Q) /\
               exp h + &L <= exp(h + &1000 * log Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Q` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[RH_FAN_PAD_EXP_LOG_POW] THEN
  SUBGOAL_THEN `exp h + &4 * exp h * Q pow 497 <= exp h * Q pow 1000` MP_TAC THENL
   [MP_TAC(SPECL [`Q:real`; `497`] RH_FAN_PAD_POW_GE) THEN
    MP_TAC(SPECL [`Q:real`; `503`] RH_FAN_PAD_POW_GE) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `(exp h * Q pow 497) * &5 <= (exp h * Q pow 497) * Q pow 503 /\
                  exp h * &1 <= exp h * Q pow 497`
    MP_TAC THENL
     [ASM_SMT_TAC[REAL_LE_LMUL];
      REAL_ARITH_TAC];
    SUBGOAL_THEN `&0 <= exp h` MP_TAC THENL [REWRITE_TAC[REAL_EXP_POS_LE]; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC]);;

let RH_FAN_PAD_INT_SEG = prove
 (`!L. {m:int | &0 <= m /\ m < &L} = IMAGE (\n. &n) {n | n < L}`,
  ASM_SMT_TAC[IN_IMAGE; INT_OF_NUM_OF_INT]);;

let RH_FAN_PAD_INT_SEG_CARD = prove
 (`!L. FINITE {m:int | &0 <= m /\ m < &L} /\
       CARD {m:int | &0 <= m /\ m < &L} = L /\
       FINITE (IMAGE ixint {m:int | &0 <= m /\ m < &L}) /\
       CARD (IMAGE ixint {m:int | &0 <= m /\ m < &L}) = L`,
  GEN_TAC THEN REWRITE_TAC[RH_FAN_PAD_INT_SEG; GSYM IMAGE_o] THEN
  ASM_SMT_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT; CARD_IMAGE_INJ; CARD_NUMSEG_LT; o_DEF;
    TR_BASIC_IXNUM_INJ]);;

let RH_FAN_PADS_EXIST = prove
 (`?C. !Q h. C <= Q /\ &0 <= h /\ h <= Q pow 4
             ==> ?G H red rep tag. rh_fan_pad Q h G H red rep tag`,
  EXISTS_TAC `&1000` THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= exp h` ASSUME_TAC THENL
   [MP_TAC(SPEC `h:real` REAL_EXP_LE_X) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= exp h * Q pow 497` ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    MP_TAC(SPECL [`Q:real`; `497`] RH_FAN_PAD_POW_GE) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `&3 * exp h * Q pow 497` RH_FAN_PAD_NAT_NEAR) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `L:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `&L + &2 * exp h` RH_FAN_PAD_NAT_NEAR) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `0 < L /\ 0 < M /\ L <= M` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_LT; GSYM REAL_OF_NUM_LE] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_mod_group L`;
                 `IMAGE ixint {m:int | &0 <= m /\ m < &L}`]
                ISOMORPHIC_COPY_OF_GROUP) THEN
  MATCH_MP_TAC(TAUT `q /\ (p ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[INTEGER_MOD_GROUP] THEN ONCE_REWRITE_TAC[CARD_EQ_SYM] THEN
    MATCH_MP_TAC CARD_EQ_IMAGE THEN SIMP_TAC[TR_BASIC_IXNUM_INJ];
    REWRITE_TAC[isomorphic_group; group_isomorphism; GROUP_ISOMORPHISMS] THEN
    DISCH_THEN(X_CHOOSE_THEN `G:idx group` (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `f:int->idx` (X_CHOOSE_THEN `finv:idx->int` STRIP_ASSUME_TAC)))) THEN
    SUBGOAL_THEN `group_carrier(integer_mod_group L) = {m:int | &0 <= m /\ m < &L}`
  ASSUME_TAC THENL [ASM_SIMP_TAC[INTEGER_MOD_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `!g. g IN group_carrier G ==> &0 <= finv g /\ finv g < &L /\ (f:int->idx)(finv g) = g`
  (LABEL_TAC "fv") THENL
   [X_GEN_TAC `g:idx` THEN DISCH_TAC THEN
    SUBGOAL_THEN `finv(g:idx) IN group_carrier (integer_mod_group L) /\
                  (f:int->idx) (finv g) = g` MP_TAC THENL
     [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&L <= &4 * exp h * Q pow 497` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`G:idx group`; `IMAGE ixint {m:int | &0 <= m /\ m < &M}`;
    `\x:int. (f:int->idx)(x rem &L)`; `finv:idx->int`;
    `\x:int. ixint(x rem &M)`] THEN
  ASM_REWRITE_TAC[rh_fan_pad; RH_FAN_PAD_INT_SEG_CARD] THEN
  REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`integer_mod_group L`; `G:idx group`] ISOMORPHIC_GROUP_ABELIANNESS) THEN
  REWRITE_TAC[ABELIAN_INTEGER_MOD_GROUP] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SMT_TAC[isomorphic_group; group_isomorphism; GROUP_ISOMORPHISMS];
      SUBGOAL_THEN `(\x:int. (f:int->idx)(x rem &L)) = f o (\x. x rem &L)` SUBST1_TAC THENL
   [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  ASM_SMT_TAC[GROUP_HOMOMORPHISM_COMPOSE; GROUP_HOMOMORPHISM_INTEGER_MOD_GROUP_REM; DIVIDES_0;
    integer_mod_group];
      X_GEN_TAC `x:int` THEN REWRITE_TAC[IN_IMAGE; TR_BASIC_IXNUM_INJ; IN_ELIM_THM] THEN
  EXISTS_TAC `x rem &M` THEN ASM_SMT_TAC[];
      X_GEN_TAC `g:idx` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= finv(g:idx) /\ finv g < &L /\ (f:int->idx)(finv g) = g`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `finv(g:idx) rem &L = finv g` (fun th -> ASM_REWRITE_TAC[th]) THEN
  REWRITE_TAC[INT_REM_UNIQUE] THEN CONJ_TAC THENL
   [ASM_INT_ARITH_TAC; CONV_TAC INTEGER_RULE];
      REPEAT GEN_TAC THEN
  REWRITE_TAC[TR_BASIC_IXNUM_INJ; INT_REM_EQ; rh_width_le] THEN ASM_SMT_TAC[INT_CONG_IMP_EQ];
      TRANS_TAC REAL_LE_TRANS `h + &499 * log Q` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_FAN_PAD_LOG_L THEN ASM_SMT_TAC[];
    MATCH_MP_TAC RH_FAN_PAD_LOG_G THEN ASM_REWRITE_TAC[]];
      MATCH_MP_TAC RH_FAN_PAD_LOG_H THEN ASM_SMT_TAC[];
      ASM_SMT_TAC[rh_width_le; RH_FAN_PAD_WIDTHS];
      ASM_SMT_TAC[rh_width_le; RH_FAN_PAD_WIDTHS]]]);;
