(* ========================================================================= *)
(* Decoder dimensions (paper, section 6.2, the equation of the decoder       *)
(* counts), with s^3 as an upper bound for the number of slots: the size of  *)
(* the ambient set (ABC_DECODER_AMBIENT_POP), its size relative to the       *)
(* aperture (ABC_DECODER_AMBIENT_DIM), and the growth of the aperture in the *)
(* small-parameter regime needed for transport (ABC_DECODER_APERTURE_GROW).  *)
(* Lemmas: ABC_DECODER_COUNT_POW_SMALL ((1 + x)^n <= 1 + 2 n x for 0 <= x    *)
(* and n x <= 1) and ABC_DECODER_APERTURE_RATIO (used for the last two).     *)
(*                                                                           *)
(* Encoding: that of ABC/abc_decoder_slot_defs.ml; the real sigma of         *)
(* ABC_DECODER_APERTURE_GROW is sg.                                          *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_decoder_slot.ml";;
needs "ABC/abc_decoder_ratio.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ABC_DECODER_AMBIENT_POP = prove
 (`!p s q.
        prime p
        ==> CARD (abc_decoder_ambient p s q) <=
            (4 * s EXP 2 * q * p EXP s + 1) EXP (s EXP 3)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC LE_TRANS `(4 * s EXP 2 * q * p EXP (s - 1) + 1) EXP (s EXP 3)` THEN
  ASM_SIMP_TAC[ABC_DECODER_AMBIENT_CARD_LE] THEN
  MATCH_MP_TAC EXP_MONO_LE_IMP THEN ASM_SMT_TAC[LE_ADD_RCANCEL;
    LE_MULT_LCANCEL; LE_EXP; PRIME_IMP_NZ]);;

let ABC_DECODER_COUNT_POW_SMALL = prove
 (`!n x. &0 <= x /\ &n * x <= &1
         ==> (&1 + x) pow n <= &1 + &2 * (&n * x)`,
  SUBGOAL_THEN
   `!n x. &0 <= x /\ &n * x <= &1
          ==> (&1 + x) pow n <= &1 + &n * x + (&n * x) pow 2`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[real_pow] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `x:real` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:real`) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `(&1 + x) * (&1 + x) pow n <=
      (&1 + x) * (&1 + &n * x + (&n * x) pow 2)`
    MP_TAC THENL
     [ASM_SMT_TAC[REAL_LE_LMUL];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= &n * x /\ &n * x <= &1 /\ &0 <= x * x`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[REAL_LE_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN `(&n * x) * (&n * x * x) <= &n * x * x` MP_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `a * b <= &1 * b ==> a * b <= b`) THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LE_MUL; REAL_POS];
      ALL_TAC] THEN
    REWRITE_TAC[real_pow; GSYM REAL_OF_NUM_SUC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `x:real`]) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(&n * x) pow 2 <= &n * x` MP_TAC THENL
   [ASM_SMT_TAC[REAL_POW_2; REAL_MUL_RID; REAL_LE_LMUL; REAL_LE_MUL; REAL_POS];
    REAL_ARITH_TAC]);;

let ABC_DECODER_APERTURE_RATIO = prove
 (`!p s q a C (xx:B->bool) (f:B->(num#num)#num->num) d.
        prime p /\ &0 < a /\ &1 <= C /\ FINITE xx /\
        (!x. x IN xx ==> monomial_vars (f x) SUBSET abc_decoder_slot s) /\
        (!x y. x IN xx /\ y IN xx /\ f x = f y ==> x = y) /\
        (!x. x IN xx
             ==> abc_witt_weight (abc_decoder_small_wt p) (f x) <=
                 d * &p pow (s - 1)) /\
        d + &s pow 3 <= a * &q * C
        ==> &(CARD xx) <=
            C pow (s EXP 3) * &(CARD (abc_decoder_aperture p s q a))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`abc_decoder_slot s`; `xx:B->bool`;
                 `abc_decoder_small_wt p`; `f:B->(num#num)#num->num`;
                 `a * &q * &p pow (s - 1)`; `C:real`]
    ABC_DECODER_COUNT_RATIO) THEN
  REWRITE_TAC[GSYM abc_decoder_aperture] THEN
  SUBGOAL_THEN `&0 <= &p pow (s - 1)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC[REAL_POS]; ALL_TAC] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[FINITE_ABC_DECODER_SLOT; FINITE_ABC_DECODER_APERTURE;
                 ABC_DECODER_SMALL_WT_NONNEG;
                 REAL_ARITH `&1 <= C ==> &0 < C`] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE; REAL_POS];
      ALL_TAC] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`abc_decoder_slot s`; `abc_decoder_small_wt p`;
                   `&p pow (s - 1)`] SUM_BOUND) THEN
    ASM_SIMP_TAC[FINITE_ABC_DECODER_SLOT; ABC_DECODER_SMALL_WT_LE] THEN
    SUBGOAL_THEN `&(CARD(abc_decoder_slot s)) <= &s pow 3` MP_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LE; ABC_DECODER_SLOT_CARD_LE];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(d + &s pow 3) * &p pow (s - 1) <= (a * &q * C) * &p pow (s - 1)`
    MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `&(CARD(abc_decoder_slot s)) * &p pow (s - 1) <=
      &s pow 3 * &p pow (s - 1)`
    MP_TAC THENL
     [ASM_SMT_TAC[REAL_LE_RMUL; REAL_OF_NUM_POW; ABC_DECODER_SLOT_CARD_LE];
      ALL_TAC] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z`) THEN
  ASM_SMT_TAC[REAL_LE_RMUL; REAL_POW_MONO; ABC_DECODER_SLOT_CARD_LE]);;

let ABC_DECODER_AMBIENT_DIM = prove
 (`!p s q a.
        prime p /\ ~(s = 0) /\ &0 < a /\ a <= &1 /\ s EXP 3 <= q
        ==> &(CARD (abc_decoder_ambient p s q)) <=
            (&8 * &s pow 2 / a) pow (s EXP 3) *
            &(CARD (abc_decoder_aperture p s q a))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_DECODER_APERTURE_RATIO THEN
  EXISTS_TAC `\m:(num#num)#num->num. m` THEN
  EXISTS_TAC `&4 * &s pow 2 * &q` THEN
  ASM_SIMP_TAC[FINITE_ABC_DECODER_AMBIENT] THEN
  SUBGOAL_THEN `&1 <= &s pow 2 /\ &s pow 3 <= &q` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE_1 THEN
      REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC;
      ASM_REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LE]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `&s pow 2 <= &s pow 2 / a` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
      MATCH_MP_TAC(REAL_ARITH `x * a <= x * &1 ==> x * a <= x`) THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_POS];
      ASM_REAL_ARITH_TAC];
    SIMP_TAC[abc_decoder_ambient; IN_ELIM_THM];
    X_GEN_TAC `m:(num#num)#num->num` THEN
    REWRITE_TAC[abc_decoder_ambient; IN_ELIM_THM] THEN
    ASM_SMT_TAC[ABC_DECODER_WEIGHT_SMALL_WT_LE];
    ASM_SIMP_TAC[REAL_LT_IMP_NZ; REAL_FIELD
     `~(a = &0) ==> a * q * (&8 * (x / a)) = &8 * x * q`] THEN
    SUBGOAL_THEN `&s pow 3 <= &4 * &s pow 2 * &q` MP_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `&q` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REAL_ARITH
       `q <= x * q /\ &0 <= x * q ==> q <= &4 * x * q`) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC(REAL_ARITH `&1 * q <= x * q ==> q <= x * q`) THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_POS];
        ASM_SMT_TAC[REAL_LE_MUL]];
      REAL_ARITH_TAC]]);;

let ABC_DECODER_APERTURE_GROW = prove
 (`!p s q a sg.
        prime p /\ ~(s = 0) /\ &0 < a /\ &0 < sg /\
        sg <= a / (&2 * &s pow 3) /\ &s pow 3 <= sg * &q
        ==> &(CARD (abc_decoder_aperture p s q (a + sg))) <=
            (&1 + &4 * &s pow 3 * sg / a) *
            &(CARD (abc_decoder_aperture p s q a))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= sg / a` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `(&1 + &2 * sg / a) pow (s EXP 3) *
    &(CARD (abc_decoder_aperture p s q a))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ABC_DECODER_APERTURE_RATIO THEN
    EXISTS_TAC `\m:(num#num)#num->num. m` THEN
    EXISTS_TAC `(a + sg) * &q` THEN
    ASM_SIMP_TAC[FINITE_ABC_DECODER_APERTURE] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      SIMP_TAC[abc_decoder_aperture; IN_ELIM_THM];
      SIMP_TAC[abc_decoder_aperture; IN_ELIM_THM; REAL_MUL_ASSOC];
      ASM_SIMP_TAC[REAL_LT_IMP_NZ; REAL_FIELD `~(a = &0) ==> a * q * (&1 + &2 *
        sg / a) = a * q + &2 * sg * q`] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_POS] THEN
  MP_TAC(SPECL [`s EXP 3`; `&2 * sg / a`] ABC_DECODER_COUNT_POW_SMALL) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_POW] THEN
    SUBGOAL_THEN `&2 * &s pow 3 * sg <= a` MP_TAC THENL
     [ASM_SMT_TAC[REAL_LE_RDIV_EQ; REAL_POW_LT];
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ; REAL_FIELD `~(a = &0) ==> x * &2 * sg / a =
      (&2 * x * sg) / a`; REAL_LE_LDIV_EQ] THEN
    REAL_ARITH_TAC;
    REWRITE_TAC[GSYM REAL_OF_NUM_POW] THEN REAL_ARITH_TAC]);;
