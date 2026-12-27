(* ========================================================================= *)
(* Saving and proof of the probe lemma (sections 4.2 and 4.3): for an        *)
(* encoded bad triple the integral probes of the digit form are good (the    *)
(* archimedean bound, the divisibility savings of the three blocks at        *)
(* disjoint primes outweighing the cost of the first block, and the          *)
(* disjoint row blocks), which gives the probe lemma.                        *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - As in ABC/abc_rational_probe.ml, ABC/abc_rational_probes_record.ml.     *)
(*   ABC_RATIONAL_PROBES_RECORD_GOOD: the integral probes of a record are    *)
(*   good (the matrix family l r c -> abc_rational_form_s of the digit       *)
(*   form at J = abc_rational_param_j P Td, rows and columns as in           *)
(*   ABC/abc_rational_probe.ml). ABC_RATIONAL_PROBE_LEMMA is the probe       *)
(*   lemma (no constant names its statement): the forms are                  *)
(*   Fs:(num->num->num)->(idx)abc_rational_form with abc_rational_form       *)
(*   (abc_rational_param_axis P) (abc_rational_param_e P) (Fs c) for c in    *)
(*   the code set abc_rational_param_code P. The theorem is cited directly   *)
(*   where it is used (ABC/abc_rational_assembly.ml).                        *)
(* - Lemmas: ABC_RATIONAL_PROBES_MAIN_ENTRIES_PAIRWISE, _SUM_LOG_RAD,        *)
(*   _SECOND_LARGE, _GAIN, _PER_ENTRY, _SUM_LT3.                             *)
(* - Variables: the degree T is Td (T is a HOL constant).                    *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_rational_probe.ml";;
needs "ABC/abc_rational_probes_record.ml";;
needs "ABC/abc_rational_probes_arch.ml";;
needs "ABC/abc_rational_probes_divisor.ml";;
needs "ABC/abc_rational_probes_dimensions.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ABC_RATIONAL_PROBES_MAIN_SUM_LT3 = prove
 (`!f. sum {l | l < 3} f = f 0 + f 1 + f 2`,
  GEN_TAC THEN
  SUBGOAL_THEN `{l | l < 3} = {0,1,2}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN ARITH_TAC;
    SIMP_TAC[SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; ARITH_EQ] THEN REAL_ARITH_TAC]);;

let ABC_RATIONAL_PROBES_MAIN_ENTRIES_PAIRWISE = prove
 (`!t i j. abc_rational_triple t /\ i < 3 /\ j < 3 /\ ~(i = j)
           ==> coprime(abc_rational_triple_val t i,abc_rational_triple_val t j)`,
  REWRITE_TAC[abc_rational_triple; abc_rational_triple_val] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `coprime(abc_rational_triple_a t,abc_rational_triple_c t) /\
    coprime(abc_rational_triple_b t,abc_rational_triple_c t)`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(NUMBER_RULE
     `!a b:num. coprime(a,b) ==> coprime(a,a + b) /\ coprime(b,a + b)`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[COPRIME_SYM]);;

let ABC_RATIONAL_PROBES_MAIN_SUM_LOG_RAD = prove
 (`!t. abc_rational_triple t
       ==> sum {l | l < 3}
             (\l. log(&(abc_radical(abc_rational_triple_val t l)))) =
           abc_rational_triple_r t`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ABC_RATIONAL_PROBES_MAIN_SUM_LT3; abc_rational_triple_r] THEN
  MP_TAC(SPECL [`t:num#num#num`; `0`; `1`]
    ABC_RATIONAL_PROBES_MAIN_ENTRIES_PAIRWISE) THEN
  MP_TAC(SPECL [`t:num#num#num`; `0`; `2`]
    ABC_RATIONAL_PROBES_MAIN_ENTRIES_PAIRWISE) THEN
  MP_TAC(SPECL [`t:num#num#num`; `1`; `2`]
    ABC_RATIONAL_PROBES_MAIN_ENTRIES_PAIRWISE) THEN
  ASM_REWRITE_TAC[abc_rational_triple_val; ARITH] THEN
  ASM_SMT_TAC[ABC_RATIONAL_PROBES_LOG_RADICAL_MUL; COPRIME_RMUL]);;

let ABC_RATIONAL_PROBES_MAIN_SECOND_LARGE = prove
 (`!P t. abc_rational_param P /\ abc_rational_triple t /\
         abc_rational_param_bad P t
         ==> abc_rational_triple_h t <=
             log(&(abc_rational_triple_b t)) +
             abc_rational_param_eps P * abc_rational_triple_h t`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&100 <= abc_rational_param_eps P * abc_rational_triple_h t`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_TRANS; ABC_RATIONAL_PROBES_EPS_STEP; REAL_LE_LMUL;
     ABC_RATIONAL_PROBES_STEP_LE; abc_rational_param];
    ALL_TAC] THEN
  SUBGOAL_THEN `0 < abc_rational_triple_b t /\
                abc_rational_triple_c t <= abc_rational_triple_b t * 2 /\
                0 < abc_rational_triple_c t`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[abc_rational_triple];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abc_rational_triple_h t <= log(&(abc_rational_triple_b t) * &2)`
  MP_TAC THENL
   [REWRITE_TAC[abc_rational_triple_h] THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_LT; REAL_OF_NUM_LE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LOG_MUL; REAL_OF_NUM_LT; REAL_ARITH `&0 < &2`] THEN
  ASM_SMT_TAC[REAL_EXP_LE_X; EXP_LOG]);;

let ABC_RATIONAL_PROBES_MAIN_GAIN = prove
 (`!P t. abc_rational_param P /\ abc_rational_triple t /\
         abc_rational_param_bad P t
         ==> (abc_rational_triple_h t + log(&(abc_rational_triple_a t))) / &2 +
             &5 * abc_rational_param_eps P * abc_rational_triple_h t +
             &1 / &(abc_rational_param_s P) * abc_rational_triple_h t <=
             (sum {l | l < 3} (\l. log(&(abc_rational_triple_val t l))) -
              abc_rational_triple_r t) / &2 -
             &12 * abc_rational_param_eps P * abc_rational_triple_h t`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ABC_RATIONAL_PROBES_MAIN_SUM_LT3; abc_rational_triple_val; ARITH;
    GSYM abc_rational_triple_h] THEN
  MP_TAC(SPEC_ALL ABC_RATIONAL_PROBES_MAIN_SECOND_LARGE) THEN
  MP_TAC(ASSUME `abc_rational_param_bad P t`) THEN
  REWRITE_TAC[abc_rational_param_bad] THEN
  MP_TAC(SPEC_ALL ABC_RATIONAL_PARAM_S_MUL) THEN
  MP_TAC(SPEC_ALL ABC_RATIONAL_PARAM_S_POS) THEN
  MP_TAC(SPEC_ALL ABC_RATIONAL_TRIPLE_H_POS) THEN
  MP_TAC(ASSUME `abc_rational_param P`) THEN REWRITE_TAC[abc_rational_param] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  SPEC_TAC(`log(&(abc_rational_triple_a t))`,`la:real`) THEN
  SPEC_TAC(`log(&(abc_rational_triple_b t))`,`lb:real`) THEN
  SPEC_TAC(`abc_rational_triple_r t`,`R:real`) THEN
  SPEC_TAC(`abc_rational_triple_h t`,`H:real`) THEN
  SPEC_TAC(`abc_rational_param_eps P`,`e:real`) THEN
  SPEC_TAC(`&(abc_rational_param_s P):real`,`s:real`) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&1 / s <= e` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `H * (&1 / s) <= H * e` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_MUL]);;

let ABC_RATIONAL_PROBES_MAIN_PER_ENTRY = prove
 (`!P t c z factor Td l.
        abc_rational_param P /\ abc_rational_triple t /\
        abc_rational_probes_record P t c z factor /\
        abc_rational_param_k P EXP 2 <= Td /\ l < 3
        ==> &Td * ((log(&(abc_rational_triple_val t l)) -
                    log(&(abc_radical(abc_rational_triple_val t l)))) / &2 -
                   &4 * abc_rational_param_eps P * abc_rational_triple_h t) <=
            log(&(abc_rational_probes_factors_divisor (abc_rational_param_e P)
                    (factor l) (abc_rational_param_eps P) Td
                    (abc_rational_param_j P Td)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < abc_rational_param_eps P` ASSUME_TAC THENL
   [ASM_SMT_TAC[abc_rational_param];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&3 * &(abc_rational_param_j P Td) + &1 <= abc_rational_param_eps P * &Td`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `&100 <= abc_rational_param_eps P * &Td` MP_TAC THENL
     [ASM_SMT_TAC[REAL_LE_TRANS; ABC_RATIONAL_PROBES_HUNDRED_LE_EPS_MUL_K;
       REAL_LE_LMUL; ABC_RATIONAL_PROBES_K_LE_T];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `&(abc_rational_param_j P Td) <= abc_rational_param_rho P * &Td`
    MP_TAC THENL
     [ASM_SMT_TAC[abc_rational_param_j; ABC_NAT_FLOOR_LE; REAL_LE_MUL;
       ABC_RATIONAL_PARAM_RHO_POS];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `abc_rational_param_rho P * &Td <= (abc_rational_param_eps P / &1000) * &Td`
    MP_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_RMUL; REAL_POS; ABC_RATIONAL_PARAM_RHO_LE];
      ALL_TAC] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ABC_RATIONAL_PROBES_RECORD_CODE) THEN
  TRANS_TAC REAL_LE_TRANS
   `&Td * ((log(&(abc_rational_triple_val t l)) -
            log(&(abc_radical(abc_rational_triple_val t l)))) / &2 -
           &4 * abc_rational_param_eps P * log(&(abc_rational_triple_val t l)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
    SUBGOAL_THEN
     `abc_rational_param_eps P * log(&(abc_rational_triple_val t l)) <=
      abc_rational_param_eps P * abc_rational_triple_h t`
    MP_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_LMUL; REAL_LT_IMP_LE; ABC_RATIONAL_PROBES_ENTRY_LE];
      REAL_ARITH_TAC];
    ASM_SMT_TAC[ABC_RATIONAL_PROBES_FACTORS_LOG_DIVISOR_LB;
      ABC_RATIONAL_PROBES_ENTRY_POS; abc_rational_probes_record;
        ABC_RATIONAL_PROBES_E_POS; REAL_LE_LDIV_EQ; ABC_NAT_LE_CEIL;
        abc_rational_param_e]]);;

let ABC_RATIONAL_PROBES_RECORD_GOOD = prove
 (`!P t c z factor Td.
        abc_rational_param P /\ abc_rational_triple t /\
        abc_rational_param_bad P t /\
        abc_rational_probes_record P t c z factor /\
        abc_rational_param_k P EXP 2 <= Td
        ==> abc_rational_good_probe
              (abc_rational_form_row (abc_rational_param_axis P)
                 (abc_rational_param_e P) (abc_rational_probes_digit_form P c)
                 (abc_rational_param_eps P) Td (abc_rational_param_j P Td))
              (tr_poly_action_mon (abc_rational_param_axis P)
                 (abc_rational_param_j P Td))
              (&1 / &(abc_rational_param_s P) *
               (&Td * abc_rational_triple_h t))
              (&Td * abc_rational_triple_h t)
              (\l r c'. abc_rational_form_s (abc_rational_param_e P)
                          (abc_rational_probes_digit_form P c)
                          (abc_rational_param_eps P) Td
                          (abc_rational_param_j P Td) z l r c')`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ABC_RATIONAL_PROBES_RECORD_CODE) THEN
  SUBGOAL_THEN `0 < Td` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABC_RATIONAL_PROBES_T_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= abc_rational_param_eps P` ASSUME_TAC THENL
   [ASM_SMT_TAC[abc_rational_param];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. l < 3 ==> abc_rational_probes_factors (abc_rational_param_e P)
                    (abc_rational_triple_val t l) ((factor:num->num->num) l)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `abc_rational_probes_record P t c z factor` THEN
    SIMP_TAC[abc_rational_probes_record];
    ALL_TAC] THEN
  REWRITE_TAC[abc_rational_good_probe; abc_rational_saving] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ABC_RATIONAL_PROBES_RECORD_ARCH_ALL];
    ALL_TAC;
    ASM_SMT_TAC[abc_rational_form_s]] THEN
  EXISTS_TAC `\l. abc_rational_probes_factors_divisor (abc_rational_param_e P)
                     ((factor:num->num->num) l) (abc_rational_param_eps P) Td
                     (abc_rational_param_j P Td)` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[ABC_RATIONAL_PROBES_FACTORS_DIVISOR_POS];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC COPRIME_DIVISORS THEN
    MAP_EVERY EXISTS_TAC [`abc_rational_triple_val t i EXP Td`;
                          `abc_rational_triple_val t j EXP Td`] THEN
    ASM_SIMP_TAC[ABC_RATIONAL_PROBES_FACTORS_DIVISOR_DVD_POW; COPRIME_EXP2;
                 ABC_RATIONAL_PROBES_MAIN_ENTRIES_PAIRWISE];
    ASM_SMT_TAC[ABC_RATIONAL_PROBES_FACTORS_DIVISOR_DVD_PROBE;
      ABC_RATIONAL_PROBES_DIGIT_FORM; abc_rational_probes_record];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`r:num#(idx->num)`; `cc:idx->num`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`P:real#num#num`; `t:num#num#num`; `c:num->num->num`;
                `z:idx->int`; `factor:num->num->num`; `Td:num`;
                `abc_rational_param_j P Td`; `r:num#(idx->num)`; `cc:idx->num`]
    ABC_RATIONAL_PROBES_RECORD_ARCH_FIRST) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `(b:real) <= c ==> a <= b ==> a <= c`) THEN
  REWRITE_TAC[REAL_EXP_MONO_LE] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum {l | l < 3}
      (\l. &Td * ((log(&(abc_rational_triple_val t l)) -
                   log(&(abc_radical(abc_rational_triple_val t l)))) / &2 -
                  &4 * abc_rational_param_eps P * abc_rational_triple_h t)) -
    &1 / &(abc_rational_param_s P) * &Td * abc_rational_triple_h t` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC(REAL_ARITH `(a:real) <= b ==> a - x <= b - x`) THEN
    MATCH_MP_TAC SUM_LE THEN REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    ASM_SMT_TAC[ABC_RATIONAL_PROBES_MAIN_PER_ENTRY]] THEN
  MP_TAC(SPEC_ALL ABC_RATIONAL_PROBES_MAIN_GAIN) THEN
  ASM_SIMP_TAC[GSYM ABC_RATIONAL_PROBES_MAIN_SUM_LOG_RAD;
    ABC_RATIONAL_PROBES_MAIN_SUM_LT3] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP REAL_LE_LMUL o CONJ (SPEC `Td:num` REAL_POS)) THEN
  REAL_ARITH_TAC);;

let ABC_RATIONAL_PROBE_LEMMA = prove
 (`!P. abc_rational_param P
        ==> CARD (abc_rational_param_axis P) <= abc_rational_param_k P EXP 2 /\
            ?Fs:(num->num->num)->(idx)abc_rational_form.
              (!c. c IN abc_rational_param_code P
                   ==> abc_rational_form (abc_rational_param_axis P)
                         (abc_rational_param_e P) (Fs c)) /\
              (!c Td. c IN abc_rational_param_code P /\
                      abc_rational_param_k P EXP 2 <= Td
                      ==> abc_rational_param_fits P (Fs c) Td) /\
              (!t. abc_rational_triple t /\ abc_rational_param_bad P t
                   ==> ?c z. c IN abc_rational_param_code P /\
                             abc_rational_param_encodes P (Fs c) z t)`,
  X_GEN_TAC `P:real#num#num` THEN
  DISCH_TAC THEN ASM_SIMP_TAC[ABC_RATIONAL_PROBES_AXIS_LE] THEN
  EXISTS_TAC `abc_rational_probes_digit_form P` THEN
  ASM_SIMP_TAC[ABC_RATIONAL_PROBES_DIGIT_FORM; ABC_RATIONAL_PROBES_FITS] THEN
  ASM_SMT_TAC[ABC_RATIONAL_PROBES_EXISTS_RECORD; ABC_RATIONAL_PROBES_RECORD_CODE;
    abc_rational_param_encodes; ABC_RATIONAL_PROBES_RECORD_SMALL;
    ABC_RATIONAL_PROBES_RECORD_EVAL_ENTRY; ABC_RATIONAL_PROBES_RECORD_GOOD]);;
