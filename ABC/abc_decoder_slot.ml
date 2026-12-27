(* ========================================================================= *)
(* Comparing the weights on slots: small weight <= Carnot weight <= s times  *)
(* small weight; the aperture lies in the ambient set; both are finite and   *)
(* nonempty, and the ambient set has at most                                 *)
(* (4 s^2 q p^(s-1) + 1)^(s^3) elements.                                     *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Encodings of ABC/abc_decoder_slot_defs.ml.                              *)
(* - That the aperture lies in the ambient set is the inclusion of sets      *)
(*   ABC_DECODER_APERTURE_EMBED.                                             *)
(* - Finiteness is FINITE_ABC_DECODER_AMBIENT and                            *)
(*   FINITE_ABC_DECODER_APERTURE (prime p); the bounding box behind them is  *)
(*   that of ABC_DECODER_SLOT_BOX (finite: ABC_DECODER_SLOT_FINITE_BOX).     *)
(*   That the ambient set is not empty is ABC_DECODER_AMBIENT_NONEMPTY.      *)
(* - The hypotheses are explicit: v IN abc_decoder_slot s for slots,         *)
(*   monomial_vars m SUBSET abc_decoder_slot s for exponent vectors, and     *)
(*   prime p. The counts are CARD.                                           *)
(* Priority: real.                                                           *)
(* ========================================================================= *)
(* Pruned for this repository: 22 of the 24 theorems of this file are kept.  *)

type_invention_error := false;;
needs "ABC/abc_decoder_slot_defs.ml";;
needs "ABC/abc_decoder_root.ml";;
needs "ABC/abc_witt_weights_support.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ABC_DECODER_SLOT_CARD_LE = prove
 (`!s. CARD (abc_decoder_slot s) <= s EXP 3`,
  GEN_TAC THEN
  TRANS_TAC LE_TRANS `CARD(abc_decoder_root s CROSS {j:num | j < s})` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET THEN
    SIMP_TAC[FINITE_CROSS; FINITE_ABC_DECODER_ROOT; FINITE_NUMSEG_LT] THEN
    REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_ABC_DECODER_SLOT; IN_CROSS;
                IN_ELIM_THM] THEN
    ASM_SMT_TAC[ABC_DECODER_ROOT_STEP_LE];
    SIMP_TAC[CARD_CROSS; FINITE_ABC_DECODER_ROOT; FINITE_NUMSEG_LT;
             CARD_NUMSEG_LT] THEN
    MP_TAC(SPEC `s:num` ABC_DECODER_ROOT_CARD_LE) THEN
    SIMP_TAC[ARITH_RULE `s EXP 3 = s EXP 2 * s`; LE_MULT_RCANCEL]]);;

(* ------------------------------------------------------------------------- *)
(* Comparing the weights.                                                    *)
(* ------------------------------------------------------------------------- *)

let ABC_DECODER_SMALL_WT_NONNEG = prove
 (`!p v. &0 <= abc_decoder_small_wt p v`,
  SIMP_TAC[abc_decoder_small_wt; REAL_POW_LE; REAL_POS]);;

let ABC_DECODER_SMALL_WT_LE_CARNOT = prove
 (`!s p v. v IN abc_decoder_slot s
           ==> abc_decoder_small_wt p v <= abc_decoder_carnot p v`,
  ASM_SMT_TAC[IN_ABC_DECODER_SLOT; abc_decoder_carnot; REAL_MUL_LID;
    REAL_LE_RMUL; abc_decoder_small_wt; REAL_POW_LE]);;

let ABC_DECODER_CARNOT_LE = prove
 (`!s p v. v IN abc_decoder_slot s
           ==> abc_decoder_carnot p v <= &s * abc_decoder_small_wt p v`,
  ASM_SMT_TAC[IN_ABC_DECODER_SLOT; abc_decoder_carnot; REAL_LE_RMUL;
    abc_decoder_small_wt; REAL_POW_LE; ABC_DECODER_ROOT_STEP_LE]);;

let ABC_DECODER_WEIGHT_SMALL_WT_LE = prove
 (`!s p m. monomial_vars m SUBSET abc_decoder_slot s
           ==> abc_witt_weight (abc_decoder_small_wt p) m <=
               abc_witt_weight (abc_decoder_carnot p) m`,
  ASM_SMT_TAC[ABC_WITT_WEIGHT_SUPERSET; SUM_LE; FINITE_ABC_DECODER_SLOT;
    REAL_LE_LMUL; ABC_DECODER_SMALL_WT_LE_CARNOT]);;

let ABC_DECODER_WEIGHT_CARNOT_LE = prove
 (`!s p m. monomial_vars m SUBSET abc_decoder_slot s
           ==> abc_witt_weight (abc_decoder_carnot p) m <=
               &s * abc_witt_weight (abc_decoder_small_wt p) m`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ABC_WITT_WEIGHT_SUPERSET; GSYM SUM_LMUL] THEN
  ASM_SMT_TAC[SUM_LE; FINITE_ABC_DECODER_SLOT; REAL_LE_LMUL; REAL_POS;
    ABC_DECODER_CARNOT_LE]);;

(* ------------------------------------------------------------------------- *)
(* Aperture and ambient set.                                                 *)
(* ------------------------------------------------------------------------- *)

let ABC_DECODER_APERTURE_CARNOT_LE = prove
 (`!p s q a m.
        a <= &1 /\ m IN abc_decoder_aperture p s q a
        ==> abc_witt_weight (abc_decoder_carnot p) m <=
            &s pow 2 * &q * &p pow (s - 1)`,
  REWRITE_TAC[abc_decoder_aperture; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `&s * abc_witt_weight (abc_decoder_small_wt p) m` THEN
  ASM_SIMP_TAC[ABC_DECODER_WEIGHT_CARNOT_LE] THEN
  TRANS_TAC REAL_LE_TRANS `&s * &q * &p pow (s - 1)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
    TRANS_TAC REAL_LE_TRANS `a * &q * &p pow (s - 1)` THEN
    ASM_SIMP_TAC[] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    ASM_SIMP_TAC[REAL_LE_RMUL; REAL_POW_LE; REAL_POS; REAL_LE_MUL];
    ASM_SMT_TAC[REAL_LE_RMUL; REAL_OF_NUM_POW; EXP_2; REAL_LE_MUL]]);;

let ABC_DECODER_APERTURE_EMBED = prove
 (`!p s q a.
        a <= &1
        ==> abc_decoder_aperture p s q a SUBSET abc_decoder_ambient p s q`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SUBSET] THEN X_GEN_TAC
      `m:(num#num)#num->num` THEN
  DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ABC_DECODER_APERTURE_CARNOT_LE o CONJ (ASSUME
      `a <= &1`)) THEN
  UNDISCH_TAC `m IN abc_decoder_aperture p s q a` THEN
  REWRITE_TAC[abc_decoder_aperture; abc_decoder_ambient; IN_ELIM_THM] THEN
  ASM_SMT_TAC[REAL_LE_MUL; REAL_POW_LE]);;

let ABC_DECODER_SLOT_MONOMIAL_VARS_ZERO = prove
 (`monomial_vars (\v:(num#num)#num. 0) = {}`,
  REWRITE_TAC[monomial_vars; EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY]);;

let ABC_DECODER_SLOT_WEIGHT_ZERO = prove
 (`!w. abc_witt_weight w (\v:(num#num)#num. 0) = &0`,
  REWRITE_TAC[abc_witt_weight; ABC_DECODER_SLOT_MONOMIAL_VARS_ZERO;
      SUM_CLAUSES]);;

let ABC_DECODER_AMBIENT_NONEMPTY = prove
 (`!p s q. ~(abc_decoder_ambient p s q = {})`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
  EXISTS_TAC `\v:(num#num)#num. 0` THEN
  REWRITE_TAC[abc_decoder_ambient; IN_ELIM_THM;
      ABC_DECODER_SLOT_MONOMIAL_VARS_ZERO;
              EMPTY_SUBSET; ABC_DECODER_SLOT_WEIGHT_ZERO] THEN
  REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
  SIMP_TAC[REAL_POW_LE; REAL_POS]);;

let ABC_DECODER_APERTURE_NONEMPTY = prove
 (`!p s q a. &0 <= a ==> ~(abc_decoder_aperture p s q a = {})`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
  EXISTS_TAC `\v:(num#num)#num. 0` THEN
  ASM_SIMP_TAC[abc_decoder_aperture; IN_ELIM_THM;
    ABC_DECODER_SLOT_MONOMIAL_VARS_ZERO; EMPTY_SUBSET;
    ABC_DECODER_SLOT_WEIGHT_ZERO; REAL_LE_MUL; REAL_POW_LE; REAL_POS]);;

let ABC_DECODER_ONE_LE_SMALL_WT = prove
 (`!p v. prime p ==> &1 <= abc_decoder_small_wt p v`,
  ASM_SMT_TAC[abc_decoder_small_wt; REAL_POW_LE_1; PRIME_IMP_NZ]);;

let ABC_DECODER_SMALL_WT_LE = prove
 (`!s p v. prime p /\ v IN abc_decoder_slot s
           ==> abc_decoder_small_wt p v <= &p pow (s - 1)`,
  ASM_SMT_TAC[IN_ABC_DECODER_SLOT; abc_decoder_small_wt; REAL_POW_MONO;
    PRIME_IMP_NZ; ABC_DECODER_ROOT_STEP_LE]);;

let ABC_DECODER_ONE_LE_CARNOT = prove
 (`!s p v. prime p /\ v IN abc_decoder_slot s
           ==> &1 <= abc_decoder_carnot p v`,
  MESON_TAC[ABC_DECODER_ONE_LE_SMALL_WT; ABC_DECODER_SMALL_WT_LE_CARNOT;
      REAL_LE_TRANS]);;

let ABC_DECODER_SLOT_BOX = prove
 (`!s w (B:num) (X:((num#num)#num->num)->bool).
        (!i. &0 <= w i) /\
        (!v. v IN abc_decoder_slot s ==> &1 <= w v) /\
        (!m. m IN X ==> monomial_vars m SUBSET abc_decoder_slot s /\
                        abc_witt_weight w m <= &B)
        ==> X SUBSET
            {m:(num#num)#num->num |
               (!v. v IN abc_decoder_slot s ==> m v IN (0..B)) /\
               (!v. ~(v IN abc_decoder_slot s) ==> m v = 0)}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_NUMSEG; LE_0] THEN
  X_GEN_TAC `m:(num#num)#num->num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m:(num#num)#num->num`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `v:(num#num)#num` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN
    TRANS_TAC REAL_LE_TRANS `abc_witt_weight w (m:(num#num)#num->num)` THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS `&((m:(num#num)#num->num) v) * w v` THEN
    CONJ_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_POS];
      MATCH_MP_TAC ABC_WITT_NSMUL_LE_WEIGHT THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[FINITE_SUBSET; FINITE_ABC_DECODER_SLOT]];
    X_GEN_TAC `v:(num#num)#num` THEN DISCH_TAC THEN
    UNDISCH_TAC `monomial_vars (m:(num#num)#num->num) SUBSET abc_decoder_slot
        s` THEN
    REWRITE_TAC[SUBSET; monomial_vars; IN_ELIM_THM] THEN ASM_MESON_TAC[]]);;

let ABC_DECODER_CARNOT_NONNEG = prove
 (`!p v. &0 <= abc_decoder_carnot p v`,
  SIMP_TAC[abc_decoder_carnot; abc_decoder_small_wt; REAL_LE_MUL; REAL_POS;
    REAL_POW_LE]);;

let ABC_DECODER_SLOT_FINITE_BOX = prove
 (`!s B. FINITE {m:(num#num)#num->num |
                   (!v. v IN abc_decoder_slot s ==> m v IN (0..B)) /\
                   (!v. ~(v IN abc_decoder_slot s) ==> m v = 0)}`,
  ASM_SIMP_TAC[FINITE_FUNSPACE; FINITE_ABC_DECODER_SLOT; FINITE_NUMSEG]);;

let ABC_DECODER_AMBIENT_BOX = prove
 (`!p s q.
        prime p
        ==> abc_decoder_ambient p s q SUBSET
            {m:(num#num)#num->num |
               (!v. v IN abc_decoder_slot s
                    ==> m v IN (0..4 * s EXP 2 * q * p EXP (s - 1))) /\
               (!v. ~(v IN abc_decoder_slot s) ==> m v = 0)}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_DECODER_SLOT_BOX THEN
  EXISTS_TAC `abc_decoder_carnot p` THEN
  ASM_SIMP_TAC[ABC_DECODER_CARNOT_NONNEG; ABC_DECODER_ONE_LE_CARNOT;
    abc_decoder_ambient; IN_ELIM_THM; REAL_OF_NUM_MUL; REAL_OF_NUM_POW]);;

let FINITE_ABC_DECODER_AMBIENT = prove
 (`!p s q. prime p ==> FINITE (abc_decoder_ambient p s q)`,
  MESON_TAC[ABC_DECODER_AMBIENT_BOX; ABC_DECODER_SLOT_FINITE_BOX;
      FINITE_SUBSET]);;

let FINITE_ABC_DECODER_APERTURE = prove
 (`!p s q a. prime p ==> FINITE (abc_decoder_aperture p s q a)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `a * &q * &p pow (s - 1)` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `B:num`) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{m:(num#num)#num->num |
       (!v. v IN abc_decoder_slot s ==> m v IN (0..B)) /\
       (!v. ~(v IN abc_decoder_slot s) ==> m v = 0)}` THEN
  REWRITE_TAC[ABC_DECODER_SLOT_FINITE_BOX] THEN MATCH_MP_TAC
      ABC_DECODER_SLOT_BOX THEN
  EXISTS_TAC `abc_decoder_small_wt p` THEN
  ASM_SIMP_TAC[ABC_DECODER_SMALL_WT_NONNEG; ABC_DECODER_ONE_LE_SMALL_WT] THEN
  REWRITE_TAC[abc_decoder_aperture; IN_ELIM_THM] THEN
  ASM_MESON_TAC[REAL_LE_TRANS]);;

let ABC_DECODER_AMBIENT_CARD_LE = prove
 (`!p s q.
        prime p
        ==> CARD (abc_decoder_ambient p s q) <=
            (4 * s EXP 2 * q * p EXP (s - 1) + 1) EXP (s EXP 3)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC LE_TRANS
   `CARD {m:(num#num)#num->num |
            (!v. v IN abc_decoder_slot s
                 ==> m v IN (0..4 * s EXP 2 * q * p EXP (s - 1))) /\
            (!v. ~(v IN abc_decoder_slot s) ==> m v = 0)}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET THEN ASM_SIMP_TAC[ABC_DECODER_AMBIENT_BOX;
       ABC_DECODER_SLOT_FINITE_BOX];
    SIMP_TAC[CARD_FUNSPACE; FINITE_ABC_DECODER_SLOT; FINITE_NUMSEG;
             CARD_NUMSEG; SUB_0] THEN
    ASM_SMT_TAC[LE_EXP; ABC_DECODER_SLOT_CARD_LE]]);;
