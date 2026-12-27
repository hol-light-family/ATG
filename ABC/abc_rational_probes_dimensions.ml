(* ========================================================================= *)
(* Probe dimensions: comparison of the numbers of monomials of two degrees   *)
(* by a ratio of degree + 1, and the bounds abc_rational_param_fits (rows    *)
(* and columns at most T^(k^5), aspect bound independent of T) for the digit *)
(* form of every code at every T >= k^2.                                     *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The monomials of degree at most d in the variables vs are the set       *)
(*   tr_poly_action_mon vs d (with FINITE vs; the number of variables is     *)
(*   CARD vs); codes, digit forms and abc_rational_param_fits as in          *)
(*   ABC/abc_rational_probe.ml and ABC/abc_rational_probes_codes.ml.         *)
(* - The two main statements are ABC_RATIONAL_PROBES_COMPARE_CARD and        *)
(*   ABC_RATIONAL_PROBES_FITS; the other theorems of the file are lemmas     *)
(*   for them.                                                               *)
(* - T is the variable Td (T is a HOL constant).                             *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_rational_probes_bounds.ml";;
needs "ABC/abc_rational_probes_codes.ml";;
needs "Tensor/tr_poly_action_coords.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ABC_RATIONAL_PROBES_COMPARE_BINOM = prove
 (`!n a b k. 0 < k /\ a + 1 <= k * (b + 1)
             ==> binom(a + n,n) <= k EXP n * binom(b + n,n)`,
  INDUCT_TAC THENL
   [REWRITE_TAC[binom; EXP; MULT_CLAUSES; LE_REFL]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`a:num`; `b:num`; `k:num`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(n:num) <= k * n` ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `n = 1 * n`] THEN
    REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(a + n) + 1 <= k * ((b + n) + 1)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ADD1; ADD_ASSOC; EXP_ADD; EXP_1] THEN
  SUBGOAL_THEN
   `(n + 1) * binom((a + n) + 1,n + 1) <=
    (n + 1) * ((k EXP n * k) * binom((b + n) + 1,n + 1))`
  MP_TAC THENL
   [REWRITE_TAC[BINOM_BOTH_STEP] THEN
    TRANS_TAC LE_TRANS `((a + n) + 1) * (k EXP n * binom(b + n,n))` THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[LE_MULT_LCANCEL]; ALL_TAC] THEN
    TRANS_TAC LE_TRANS `(k * ((b + n) + 1)) * (k EXP n * binom(b + n,n))` THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[LE_MULT_RCANCEL]; ALL_TAC] THEN
    ONCE_REWRITE_TAC[ARITH_RULE `(n + 1) * x * y = x * (n + 1) * y`] THEN
    ASM_SMT_TAC[BINOM_BOTH_STEP];
    REWRITE_TAC[LE_MULT_LCANCEL] THEN ARITH_TAC]);;

let ABC_RATIONAL_PROBES_COMPARE_CARD = prove
 (`!(vs:V->bool) a b k.
        FINITE vs /\ 0 < k /\ a + 1 <= k * (b + 1)
        ==> CARD (tr_poly_action_mon vs a) <=
            k EXP CARD vs * CARD (tr_poly_action_mon vs b)`,
  ASM_SMT_TAC[TR_POLY_ACTION_MON_CARD; ABC_RATIONAL_PROBES_COMPARE_BINOM]);;

let ABC_RATIONAL_PROBES_J_LO = prove
 (`!P Td. abc_rational_param P
          ==> Td <= abc_rational_param_k P * (abc_rational_param_j P Td + 1)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_ADD] THEN
  MP_TAC(SPEC `abc_rational_param_rho P * &Td` ABC_NAT_FLOOR_LT) THEN
  REWRITE_TAC[GSYM abc_rational_param_j; abc_rational_param_rho] THEN
  MP_TAC(SPEC_ALL ABC_RATIONAL_PROBES_S_CUBE_LE) THEN
  MP_TAC(SPEC_ALL ABC_RATIONAL_PARAM_S_POS) THEN
  MP_TAC(SPEC `abc_rational_param_j P Td` REAL_POS) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`&(abc_rational_param_j P Td):real`,`j:real`) THEN
  SPEC_TAC(`&(abc_rational_param_k P):real`,`k:real`) THEN
  SPEC_TAC(`&(abc_rational_param_s P):real`,`s:real`) THEN
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `&1 / s pow 3 * &Td < j + &1` THEN
  REWRITE_TAC[REAL_ARITH `!x y:real. &1 / x * y = y / x`] THEN
  ASM_SMT_TAC[REAL_LT_LDIV_EQ; REAL_LT_IMP_LE; REAL_POW_LT]);;

let ABC_RATIONAL_PROBES_J_HI = prove
 (`!P Td. abc_rational_param P ==> abc_rational_param_j P Td <= Td`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[abc_rational_param_j; ABC_RATIONAL_PROBES_FLOOR_LE] THEN
  MP_TAC(SPEC_ALL ABC_RATIONAL_PARAM_RHO_LE) THEN
  MP_TAC(SPEC_ALL ABC_RATIONAL_PARAM_RHO_POS) THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[abc_rational_param]) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `(x:real) <= y ==> x < y + &1`) THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
  ASM_SMT_TAC[REAL_LE_RMUL]);;

let ABC_RATIONAL_PROBES_FINITE_AXIS = prove
 (`!P. FINITE (abc_rational_param_axis P)`,
  ASM_SMT_TAC[abc_rational_param_axis; TR_BASIC_FINITE_IXOPTION;
    TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXNUMS]);;

let ABC_RATIONAL_PROBES_K_GE_10 = prove
 (`!P. abc_rational_param P ==> 10 <= abc_rational_param_k P`,
  ASM_SMT_TAC[ABC_RATIONAL_PROBES_TEN_LE_K]);;

let ABC_RATIONAL_PROBES_AXIS_MARGIN = prove
 (`!P. abc_rational_param P
       ==> 1 + 3 * CARD (abc_rational_param_axis P) +
           2 * CARD (abc_rational_param_axis P) <= abc_rational_param_k P EXP 3`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL ABC_RATIONAL_PROBES_AXIS_LE) THEN
  MP_TAC(SPEC_ALL ABC_RATIONAL_PROBES_K_GE_10) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`CARD (abc_rational_param_axis P)`,`n:num`) THEN
  SPEC_TAC(`abc_rational_param_k P`,`k:num`) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `10 * k EXP 2 <= k EXP 3` MP_TAC THENL
   [ASM_REWRITE_TAC[ARITH_RULE `k EXP 3 = k * k EXP 2`; LE_MULT_RCANCEL];
    ALL_TAC] THEN
  ASM_SMT_TAC[EXP_EQ_0]);;

let ABC_RATIONAL_PROBES_L_HI = prove
 (`!P c Td l.
        abc_rational_param P /\ c IN abc_rational_param_code P /\
        abc_rational_param_k P EXP 2 <= Td /\ l < 3
        ==> abc_rational_form_l (abc_rational_param_e P)
              (abc_rational_probes_digit_form P c) (abc_rational_param_eps P) Td
              (abc_rational_param_j P Td) l + 1 <=
            abc_rational_param_k P EXP 2 * Td`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`abc_rational_param_axis P`; `abc_rational_param_e P`;
                 `abc_rational_probes_digit_form P c`; `abc_rational_param_eps P`;
                 `Td:num`; `abc_rational_param_j P Td`; `l:num`]
    ABC_RATIONAL_PROBES_BUDGET) THEN
  MP_TAC(ISPECL [`abc_rational_param_axis P`; `abc_rational_param_e P`;
                 `abc_rational_probes_digit_form P c`; `abc_rational_param_eps P`;
                 `l:num`] ABC_RATIONAL_PROBES_MU_LE) THEN
  MP_TAC(SPEC_ALL ABC_RATIONAL_PROBES_K_ROUGH) THEN
  ASM_SIMP_TAC[ABC_RATIONAL_PROBES_EPS_LE_HALF; ABC_RATIONAL_PROBES_DIGIT_FORM;
    GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM REAL_OF_NUM_LT]) THEN
  SPEC_TAC(`abc_rational_form_mu (abc_rational_param_e P)
              (abc_rational_probes_digit_form P c) (abc_rational_param_eps P) l`,
           `mu:real`) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(mu + &3) * &Td <= &(abc_rational_param_k P EXP 2) * &Td`
  MP_TAC THENL
   [ASM_SMT_TAC[REAL_LE_RMUL];
    ALL_TAC] THEN
  ASM_SMT_TAC[abc_rational_param]);;

let ABC_RATIONAL_PROBES_COL = prove
 (`!P Td. abc_rational_param P /\ abc_rational_param_k P EXP 2 <= Td
          ==> CARD (tr_poly_action_mon (abc_rational_param_axis P)
                      (abc_rational_param_j P Td)) <=
              Td EXP (2 * CARD (abc_rational_param_axis P))`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC LE_TRANS
   `(abc_rational_param_j P Td + 1) EXP CARD (abc_rational_param_axis P)` THEN
  SIMP_TAC[TR_POLY_ACTION_MON_CARD_LE; ABC_RATIONAL_PROBES_FINITE_AXIS; EXP_MULT;
    EXP_MONO_LE] THEN DISJ1_TAC THEN
  MP_TAC(SPEC_ALL ABC_RATIONAL_PROBES_J_HI) THEN
  MP_TAC(SPEC_ALL ABC_RATIONAL_PROBES_K_GE_10) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `2 <= Td` ASSUME_TAC THENL
   [ASM_SMT_TAC[LE_SQUARE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `2 * Td <= Td EXP 2` MP_TAC THENL
   [ASM_REWRITE_TAC[EXP_2; LE_MULT_RCANCEL]; ALL_TAC] THEN
  ASM_ARITH_TAC);;

let ABC_RATIONAL_PROBES_MON_CARD_POS = prove
 (`!(vs:V->bool) d. FINITE vs ==> 0 < CARD (tr_poly_action_mon vs d)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ARITH_RULE `0 < n <=> ~(n = 0)`; CARD_EQ_0; TR_POLY_ACTION_MON_FINITE;
    GSYM MEMBER_NOT_EMPTY] THEN EXISTS_TAC `monomial_1:V->num` THEN
  REWRITE_TAC[tr_poly_action_mon; IN_ELIM_THM; MONOMIAL_1; MONOMIAL_DEG_1;
              LE_0]);;

let ABC_RATIONAL_PROBES_EXP_MONO = prove
 (`!x m n. 1 <= x /\ m <= n ==> x EXP m <= x EXP n`,
  ASM_SMT_TAC[LE_EXP]);;

let ABC_RATIONAL_PROBES_ROW_FINITE = prove
 (`!(vs:V->bool) E Fm eps Td J.
        FINITE vs
        ==> FINITE (abc_rational_form_row vs E Fm eps Td J) /\
            ~(abc_rational_form_row vs E Fm eps Td J = {})`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `abc_rational_form_row vs E Fm eps Td J =
      {(l,m) | l IN {l:num | l < 3} /\
               m IN tr_poly_action_mon (vs:V->bool)
                      (abc_rational_form_l E Fm eps Td J l)}`
    SUBST1_TAC THENL [REWRITE_TAC[abc_rational_form_row; IN_ELIM_THM]; ALL_TAC] THEN
    MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; TR_POLY_ACTION_MON_FINITE];
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    EXISTS_TAC `(0,monomial_1:V->num)` THEN
    REWRITE_TAC[abc_rational_form_row; IN_ELIM_PAIR_THM; ARITH;
                tr_poly_action_mon; IN_ELIM_THM; MONOMIAL_1; MONOMIAL_DEG_1;
                LE_0]]);;

let ABC_RATIONAL_PROBES_RATIO = prove
 (`!P c Td.
        abc_rational_param P /\ c IN abc_rational_param_code P /\
        abc_rational_param_k P EXP 2 <= Td
        ==> CARD (abc_rational_form_row (abc_rational_param_axis P)
                    (abc_rational_param_e P) (abc_rational_probes_digit_form P c)
                    (abc_rational_param_eps P) Td (abc_rational_param_j P Td)) <=
            abc_rational_param_k P EXP (1 + 3 * CARD (abc_rational_param_axis P)) *
            CARD (tr_poly_action_mon (abc_rational_param_axis P)
                    (abc_rational_param_j P Td))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_rational_form_row] THEN
  ABBREV_TAC `Lf = abc_rational_form_l (abc_rational_param_e P)
                     (abc_rational_probes_digit_form P c)
                     (abc_rational_param_eps P) Td (abc_rational_param_j P Td)` THEN
  SUBGOAL_THEN
   `{(l,m) | l < 3 /\ m IN tr_poly_action_mon (abc_rational_param_axis P) (Lf l)} =
    UNIONS {IMAGE (\m. (l,m))
                  (tr_poly_action_mon (abc_rational_param_axis P) (Lf l)) |
            l IN {l | l < 3}}`
  SUBST1_TAC THENL
   [REWRITE_TAC[UNIONS_GSPEC; EXTENSION; FORALL_PAIR_THM; IN_ELIM_PAIR_THM;
                IN_ELIM_THM; IN_IMAGE; PAIR_EQ] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  TRANS_TAC LE_TRANS
   `3 * (abc_rational_param_k P EXP 3) EXP CARD (abc_rational_param_axis P) *
    CARD (tr_poly_action_mon (abc_rational_param_axis P)
            (abc_rational_param_j P Td))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CARD_UNIONS_LE THEN REWRITE_TAC[HAS_SIZE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    SIMP_TAC[FINITE_IMAGE; TR_POLY_ACTION_MON_FINITE;
             ABC_RATIONAL_PROBES_FINITE_AXIS] THEN
    TRANS_TAC LE_TRANS
     `CARD (tr_poly_action_mon (abc_rational_param_axis P) ((Lf:num->num) l))` THEN
    SIMP_TAC[CARD_IMAGE_LE; TR_POLY_ACTION_MON_FINITE;
             ABC_RATIONAL_PROBES_FINITE_AXIS] THEN
    MATCH_MP_TAC ABC_RATIONAL_PROBES_COMPARE_CARD THEN
    REWRITE_TAC[ABC_RATIONAL_PROBES_FINITE_AXIS] THEN
    MP_TAC(SPEC_ALL ABC_RATIONAL_PROBES_K_GE_10) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[ARITH_RULE `0 < n <=> ~(n = 0)`; EXP_EQ_0] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    TRANS_TAC LE_TRANS `abc_rational_param_k P EXP 2 * Td` THEN CONJ_TAC THENL
     [EXPAND_TAC "Lf" THEN ASM_SIMP_TAC[ABC_RATIONAL_PROBES_L_HI];
      REWRITE_TAC[ARITH_RULE `k EXP 3 = k EXP 2 * k`; GSYM MULT_ASSOC;
                  LE_MULT_LCANCEL] THEN
      ASM_SMT_TAC[ABC_RATIONAL_PROBES_J_LO]];
    ASM_SMT_TAC[EXP_ADD; EXP_MULT; MULT_ASSOC; LE_MULT_RCANCEL;
      ABC_RATIONAL_PROBES_K_GE_10]]);;

let ABC_RATIONAL_PROBES_FITS = prove
 (`!P c Td.
        abc_rational_param P /\ c IN abc_rational_param_code P /\
        abc_rational_param_k P EXP 2 <= Td
        ==> abc_rational_param_fits P (abc_rational_probes_digit_form P c) Td`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_rational_param_fits] THEN
  MP_TAC(SPEC_ALL ABC_RATIONAL_PROBES_RATIO) THEN
  MP_TAC(SPEC_ALL ABC_RATIONAL_PROBES_COL) THEN
  MP_TAC(SPEC_ALL ABC_RATIONAL_PROBES_AXIS_MARGIN) THEN
  MP_TAC(SPEC_ALL ABC_RATIONAL_PROBES_K_GE_10) THEN
  MP_TAC(SPEC_ALL ABC_RATIONAL_PROBES_K_LE_T) THEN
  MP_TAC(ISPECL [`abc_rational_param_axis P`; `abc_rational_param_j P Td`]
    ABC_RATIONAL_PROBES_MON_CARD_POS) THEN
  MP_TAC(ISPECL [`abc_rational_param_axis P`; `abc_rational_param_e P`;
                 `abc_rational_probes_digit_form P c`; `abc_rational_param_eps P`;
                 `Td:num`; `abc_rational_param_j P Td`]
    ABC_RATIONAL_PROBES_ROW_FINITE) THEN
  ASM_REWRITE_TAC[ABC_RATIONAL_PROBES_FINITE_AXIS] THEN
  SPEC_TAC(`abc_rational_form_row (abc_rational_param_axis P)
              (abc_rational_param_e P) (abc_rational_probes_digit_form P c)
              (abc_rational_param_eps P) Td (abc_rational_param_j P Td)`,
           `rset:num#(idx->num)->bool`) THEN
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[GSYM CARD_EQ_0] THEN
  SPEC_TAC(`CARD (rset:num#(idx->num)->bool)`,`R:num`) THEN
  SPEC_TAC(`CARD (tr_poly_action_mon (abc_rational_param_axis P)
                    (abc_rational_param_j P Td))`,`C:num`) THEN
  SPEC_TAC(`CARD (abc_rational_param_axis P)`,`N:num`) THEN
  SPEC_TAC(`abc_rational_param_k P`,`k:num`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `k EXP 3 <= k EXP 5` ASSUME_TAC THENL
   [MATCH_MP_TAC ABC_RATIONAL_PROBES_EXP_MONO THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [TRANS_TAC LE_TRANS `k EXP (1 + 3 * N) * C` THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC LE_TRANS `Td EXP (1 + 3 * N) * Td EXP (2 * N)` THEN
    ASM_SMT_TAC[LE_MULT2; EXP_MONO_LE_IMP; EXP_ADD; ABC_RATIONAL_PROBES_EXP_MONO];
    ASM_SMT_TAC[LE_TRANS; ABC_RATIONAL_PROBES_EXP_MONO];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &k` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `log(&(k EXP (1 + 3 * N) * C))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC LOG_MONO_LE_IMP THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LT; REAL_OF_NUM_LE] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW; LOG_MUL; LOG_POW;
    REAL_POW_LT; REAL_LE_RADD; REAL_OF_NUM_LT] THEN
  TRANS_TAC REAL_LE_TRANS `&(1 + 3 * N) * &k` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LMUL; REAL_EXP_LE_X; EXP_LOG];
    REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_POW; REAL_OF_NUM_LE] THEN
    TRANS_TAC LE_TRANS `k EXP 4 * k` THEN CONJ_TAC THENL
     [REWRITE_TAC[LE_MULT_RCANCEL] THEN DISJ1_TAC THEN
      TRANS_TAC LE_TRANS `k EXP 3` THEN ASM_SMT_TAC[ABC_RATIONAL_PROBES_EXP_MONO];
      REWRITE_TAC[ARITH_RULE `k EXP 5 = k EXP 4 * k`; LE_REFL]]]);;
