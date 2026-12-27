(* ========================================================================= *)
(* Polynomial forms determined by the codes: a code (digit counts minus one  *)
(* for each factor) determines the digit form                                *)
(* abc_rational_probes_digit_form P c, whose factor g l x is the digit       *)
(* polynomial with base coordinate ixnone and digit coordinates              *)
(* abc_rational_probes_coord l x j, j < abc_rational_probes_len c l x =      *)
(* c l x + 1, with degree budget abc_rational_probes_len c l x and global    *)
(* budget K the largest entry budget; and numerical facts on the parameters  *)
(* (10 <= k, eps <= 1/2, s^3 <= k, 100 s^2 <= eps k, ...).                   *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Parameters, codes and the axis as in ABC/abc_rational_base.ml and       *)
(*   ABC/abc_rational_probe.ml (codes c:num->num->num, the axis an idx       *)
(*   format); digit polynomials and the norm as in                           *)
(*   ABC/abc_rational_probes_digits.ml; forms as in                          *)
(*   ABC/abc_rational_form.ml.                                               *)
(* - abc_rational_probes_coord l x j does not depend on the code;            *)
(*   abc_rational_probes_digit_form P c has the parameters P as an argument  *)
(*   (for abc_rational_param_e P). The global budget is the MAX of the       *)
(*   three entry budgets. ABC_RATIONAL_PROBES_DIGIT_FORM: the digit form is  *)
(*   a form over the axis for every code.                                    *)
(* - Hypotheses: abc_rational_param P and c IN abc_rational_param_code P     *)
(*   where needed; ABC_RATIONAL_PROBES_K_LE_T and                            *)
(*   ABC_RATIONAL_PROBES_NORM_G hold without them.                           *)
(* - The parameter T is the variable Td (T is a HOL constant).               *)
(* Priority: real.                                                           *)
(* ========================================================================= *)
(* Pruned for this repository: 23 of the 24 theorems of this file are kept.  *)

type_invention_error := false;;
needs "ABC/abc_rational_probe.ml";;
needs "ABC/abc_rational_probes_digits.ml";;
needs "ABC/abc_rational_base_bounds.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Numerical facts.                                                          *)
(* ------------------------------------------------------------------------- *)

let ABC_RATIONAL_PROBES_TEN_LE_K = prove
 (`!P. abc_rational_param P ==> &10 <= &(abc_rational_param_k P)`,
  ASM_SMT_TAC[ABC_RATIONAL_PARAM_K_LOWER; ABC_RATIONAL_PARAM_S_LOWER]);;

let ABC_RATIONAL_PROBES_K_POS = prove
 (`!P. abc_rational_param P ==> &0 < &(abc_rational_param_k P)`,
  ASM_SMT_TAC[ABC_RATIONAL_PROBES_TEN_LE_K]);;

let ABC_RATIONAL_PROBES_EPS_LE_HALF = prove
 (`!P. abc_rational_param P ==> abc_rational_param_eps P <= &1 / &2`,
  REWRITE_TAC[abc_rational_param] THEN REAL_ARITH_TAC);;

let ABC_RATIONAL_PROBES_S_CUBE_LE = prove
 (`!P. abc_rational_param P
       ==> &(abc_rational_param_s P) pow 3 <= &(abc_rational_param_k P)`,
  GEN_TAC THEN DISCH_TAC THEN
  TRANS_TAC REAL_LE_TRANS `&(abc_rational_param_s P) pow 10` THEN
  ASM_SMT_TAC[REAL_POW_MONO; ABC_RATIONAL_PARAM_ONE_LE_S; abc_rational_param]);;

let ABC_RATIONAL_PROBES_HEADROOM = prove
 (`!P. abc_rational_param P
       ==> &100 * &(abc_rational_param_s P) pow 2 <=
           abc_rational_param_eps P * &(abc_rational_param_k P)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL ABC_RATIONAL_PARAM_LARGE) THEN
  MP_TAC(SPEC_ALL ABC_RATIONAL_PARAM_ONE_LE_S) THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[abc_rational_param]) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`abc_rational_param_eps P`,`e:real`) THEN
  SPEC_TAC(`&(abc_rational_param_s P):real`,`s:real`) THEN
  SPEC_TAC(`&(abc_rational_param_k P):real`,`k:real`) THEN
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `e * s pow 10` THEN CONJ_TAC THENL
   [ALL_TAC; MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC] THEN
  SUBGOAL_THEN `e * s pow 10 = (e * s) * s pow 9` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `&10 pow 10 * s pow 9` THEN CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[REAL_LE_RMUL; REAL_POW_LE]] THEN
  TRANS_TAC REAL_LE_TRANS `&100 * s pow 9` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
    MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ASM_SMT_TAC[REAL_POW_LE]]);;

let ABC_RATIONAL_PROBES_HUNDRED_LE_EPS_MUL_K = prove
 (`!P. abc_rational_param P
       ==> &100 <= abc_rational_param_eps P * &(abc_rational_param_k P)`,
  ASM_SMT_TAC[ABC_RATIONAL_PROBES_HEADROOM; ABC_RATIONAL_PARAM_ONE_LE_S;
    REAL_POW_LE_1]);;

let ABC_RATIONAL_PROBES_K_LE_T = prove
 (`!P Td. abc_rational_param_k P EXP 2 <= Td ==> abc_rational_param_k P <= Td`,
  ASM_SMT_TAC[LE_SQUARE_REFL]);;

let ABC_RATIONAL_PROBES_T_POS = prove
 (`!P Td. abc_rational_param P /\ abc_rational_param_k P EXP 2 <= Td
          ==> 0 < Td`,
  ASM_SMT_TAC[ABC_RATIONAL_PARAM_ONE_LE_K; EXP_EQ_0]);;

let ABC_RATIONAL_PROBES_ROUGH_PRODUCT = prove
 (`!P. abc_rational_param P
       ==> 3 * (abc_rational_param_s P EXP 2 * (abc_rational_param_k P + 1)) +
           3 <= abc_rational_param_k P EXP 2`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[abc_rational_param]) THEN
  MP_TAC(SPEC_ALL ABC_RATIONAL_PARAM_S_LOWER) THEN
  MP_TAC(SPEC_ALL ABC_RATIONAL_PARAM_ONE_LE_K) THEN
  ASM_REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL;
    GSYM REAL_OF_NUM_POW] THEN
  UNDISCH_TAC `&(abc_rational_param_s P) pow 10 <= &(abc_rational_param_k P)` THEN
  SPEC_TAC(`&(abc_rational_param_s P):real`,`s:real`) THEN
  SPEC_TAC(`&(abc_rational_param_k P):real`,`k:real`) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&9 * s pow 2 <= k` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `s pow 10` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `s pow 10 = s pow 8 * s pow 2` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_POW_ADD] THEN CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `s pow 1` THEN CONJ_TAC THENL
       [ASM_SMT_TAC[];
        MATCH_MP_TAC REAL_POW_MONO THEN ASM_SMT_TAC[]];
      ASM_SMT_TAC[REAL_POW_LE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= s pow 2` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_POW_LE_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `s pow 2 * &1 <= s pow 2 * k` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(&9 * s pow 2) * k <= k * k` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let ABC_RATIONAL_PROBES_SUM_POW_IDX = prove
 (`!P. abc_rational_param P
       ==> nsum {x | x < abc_rational_param_e P} abc_rational_pow_idx <=
           abc_rational_param_s P EXP 2`,
  GEN_TAC THEN DISCH_TAC THEN
  TRANS_TAC LE_TRANS
   `nsum {x | x < abc_rational_param_e P} (\x. abc_rational_param_e P)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[NSUM_LE; FINITE_NUMSEG_LT; ABC_RATIONAL_POW_IDX_LE];
    SIMP_TAC[NSUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT; EXP_2] THEN
    MATCH_MP_TAC LE_MULT2 THEN ASM_SIMP_TAC[ABC_RATIONAL_PARAM_E_LE]]);;

let ABC_RATIONAL_PROBES_AXIS_LE = prove
 (`!P. abc_rational_param P
       ==> CARD (abc_rational_param_axis P) <= abc_rational_param_k P EXP 2`,
  GEN_TAC THEN DISCH_TAC THEN SIMP_TAC[abc_rational_param_axis; TR_BASIC_CARD_IXOPTION;
    TR_BASIC_CARD_IXPROD; TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXNUMS;
    TR_BASIC_CARD_IXNUMS] THEN
  MP_TAC(SPEC_ALL ABC_RATIONAL_PROBES_ROUGH_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(ARITH_RULE
   `a <= b ==> 3 * b + 3 <= c ==> 3 * a + 1 <= c`) THEN
  ASM_SMT_TAC[LE_MULT_RCANCEL; ABC_RATIONAL_PARAM_E_LE; EXP_2; LE_SQUARE_REFL]);;

(* ------------------------------------------------------------------------- *)
(* The digit form of a code.                                                 *)
(* ------------------------------------------------------------------------- *)

let abc_rational_probes_len = new_definition
 `abc_rational_probes_len (c:num->num->num) (l:num) (x:num) = c l x + 1`;;

let ABC_RATIONAL_PROBES_LEN_LE = prove
 (`!P c l x. c IN abc_rational_param_code P /\ l < 3 /\
             x < abc_rational_param_e P
             ==> abc_rational_probes_len c l x <= abc_rational_param_k P + 1`,
  REWRITE_TAC[abc_rational_param_code; IN_ELIM_THM; abc_rational_probes_len] THEN
  ASM_SMT_TAC[]);;

let abc_rational_probes_coord = new_definition
 `abc_rational_probes_coord (l:num) (x:num) (j:num) =
    ixsome(ixpair (Ixn l) (ixpair (Ixn x) (Ixn j)))`;;

let abc_rational_probes_digit_form = new_definition
 `abc_rational_probes_digit_form (P:real#num#num) (c:num->num->num) =
    abc_rational_form_mk
      (\l x. abc_rational_probes_digits_poly (abc_rational_probes_len c l x)
               ixnone (abc_rational_probes_coord l x))
      (abc_rational_probes_len c)
      (MAX (nsum {x | x < abc_rational_param_e P}
                 (\x. abc_rational_pow_idx x * abc_rational_probes_len c 0 x))
           (MAX (nsum {x | x < abc_rational_param_e P}
                      (\x. abc_rational_pow_idx x *
                           abc_rational_probes_len c 1 x))
                (nsum {x | x < abc_rational_param_e P}
                      (\x. abc_rational_pow_idx x *
                           abc_rational_probes_len c 2 x))))`;;

let ABC_RATIONAL_PROBES_DIGITS_POLY_IN = prove
 (`!(s:V->bool) n b d.
        b IN s /\ (!j. j < n ==> d j IN s)
        ==> abc_rational_probes_digits_poly n b d IN
            ring_carrier(poly_ring integer_ring s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_rational_probes_digits_poly] THEN
  MATCH_MP_TAC(REWRITE_RULE[] (ISPECL
   [`poly_ring integer_ring (:V)`;
    `\p:(V->num)->int. p IN ring_carrier(poly_ring integer_ring s)`]
   RING_SUM_CLOSED)) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPEC `poly_ring integer_ring (s:V->bool)` RING_0) THEN
    REWRITE_TAC[POLY_RING_CLAUSES];
    ASM_SMT_TAC[POLY_RING_CLAUSES; RING_ADD];
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    ONCE_REWRITE_TAC[ISPECL [`(:V)`; `s:V->bool`]
      ABC_RATIONAL_PROBES_CODES_POLY_POW] THEN
    SUBGOAL_THEN `poly_mul integer_ring = ring_mul (poly_ring integer_ring (s:V->bool))`
    SUBST1_TAC THENL [REWRITE_TAC[POLY_RING_CLAUSES]; ALL_TAC] THEN
    MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[RING_POW; POLY_VAR]]);;

let ABC_RATIONAL_PROBES_IXN_IN_IXNUMS = prove
 (`!n i. Ixn i IN ixnums n <=> i < n`,
  MATCH_ACCEPT_TAC TR_BASIC_IXN_IN_IXNUMS);;

let ABC_RATIONAL_PROBES_COORD_IN_AXIS = prove
 (`!P l x j. l < 3 /\ x < abc_rational_param_e P /\
             j < abc_rational_param_k P + 1
             ==> abc_rational_probes_coord l x j IN abc_rational_param_axis P`,
  REWRITE_TAC[abc_rational_probes_coord; abc_rational_param_axis; ixoption; IN_INSERT;
    IN_IMAGE; TR_BASIC_IXOPTION_INJ; UNWIND_THM1; TR_BASIC_IXPAIR_IN_IXPROD;
    ABC_RATIONAL_PROBES_IXN_IN_IXNUMS]);;

let ABC_RATIONAL_PROBES_NONE_IN_AXIS = prove
 (`!P. ixnone IN abc_rational_param_axis P`,
  REWRITE_TAC[abc_rational_param_axis; ixoption; IN_INSERT]);;

let ABC_RATIONAL_PROBES_DIGIT_FORM = prove
 (`!P c. abc_rational_param P /\ c IN abc_rational_param_code P
         ==> abc_rational_form (abc_rational_param_axis P)
               (abc_rational_param_e P) (abc_rational_probes_digit_form P c)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[abc_rational_form; abc_rational_probes_digit_form;
              abc_rational_form_g; abc_rational_form_n;
              abc_rational_form_big_k] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_RATIONAL_PROBES_DIGITS_POLY_IN THEN
    ASM_SMT_TAC[ABC_RATIONAL_PROBES_NONE_IN_AXIS; ABC_RATIONAL_PROBES_COORD_IN_AXIS;
      ABC_RATIONAL_PROBES_LEN_LE];
    REWRITE_TAC[ABC_RATIONAL_PROBES_DIGITS_DEGREE];
    REWRITE_TAC[ARITH_RULE `l < 3 <=> l = 0 \/ l = 1 \/ l = 2`] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC]);;

let ABC_RATIONAL_PROBES_NORM_G = prove
 (`!P c l x.
        abc_rational_probes_norm
          (abc_rational_form_g (abc_rational_probes_digit_form P c) l x) <=
        exp(&(abc_rational_form_n (abc_rational_probes_digit_form P c) l x))`,
  REWRITE_TAC[abc_rational_probes_digit_form; abc_rational_form_g;
              abc_rational_form_n] THEN
  ASM_SMT_TAC[ABC_RATIONAL_PROBES_DIGITS_NORM_LE; REAL_EXP_LE_X]);;

let ABC_RATIONAL_PROBES_K_EQ = prove
 (`!P c. ?l. l < 3 /\
             abc_rational_form_big_k (abc_rational_probes_digit_form P c) =
             abc_rational_form_k (abc_rational_param_e P)
               (abc_rational_probes_digit_form P c) l`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[abc_rational_probes_digit_form; abc_rational_form_big_k;
              abc_rational_form_k; abc_rational_form_n] THEN
  ASM_SMT_TAC[]);;

let ABC_RATIONAL_PROBES_K_ROUGH = prove
 (`!P c. abc_rational_param P /\ c IN abc_rational_param_code P
         ==> abc_rational_form_big_k (abc_rational_probes_digit_form P c) + 3 <=
             abc_rational_param_k P EXP 2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!l. l < 3
        ==> nsum {x | x < abc_rational_param_e P}
              (\x. abc_rational_pow_idx x * abc_rational_probes_len c l x) <=
            abc_rational_param_s P EXP 2 * (abc_rational_param_k P + 1)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC LE_TRANS
     `nsum {x | x < abc_rational_param_e P}
        (\x. abc_rational_pow_idx x * (abc_rational_param_k P + 1))` THEN
    ASM_SIMP_TAC[NSUM_LE; FINITE_NUMSEG_LT; IN_ELIM_THM; ABC_RATIONAL_PROBES_LEN_LE;
      NSUM_RMUL; LE_MULT2; LE_REFL;
      ABC_RATIONAL_PROBES_SUM_POW_IDX];
    ALL_TAC] THEN
  ASM_SMT_TAC[abc_rational_probes_digit_form; abc_rational_form_big_k;
    ABC_RATIONAL_PROBES_ROUGH_PRODUCT]);;
